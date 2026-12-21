"""Local independent MLPs on delayed commands. Uses the exact population
operator via its six-phase eigenspaces, not Monte Carlo pairs.
"""
from train import fit,STEPS,WIDTH,LR,N,ROOT,harmonics
from triangle import route
from rotation import EDGES,register
from pathlib import Path
import time,sys,argparse,json,csv,numpy as np,torch
if not __debug__:raise RuntimeError('Use Python without -O')

SCHEDULES={
 'retained':('v',2,False),
 'parity':('parity',3,False),
 'published':('parity',3,True),
 'nineteen':('blended',2,False),
 'late':('last',2,False),
 'opened':('extra',2,False)}
H=harmonics(1)
PICK=[[1,2],[0,2],[0,1]]
SEED=140031

class PhaseOperator:
    def __init__(self,X):
        B=X.sum(0)
        self.n=B.shape[1]
        self.X=X
        T=108*np.eye(36,dtype=np.int64)+1
        pairs=B.T@T@B
        agree=sum(x.T@T@x for x in X)
        assert np.ptp(pairs.sum(1))==0
        self.P=pairs/pairs.sum(1,keepdims=True)
        self.S=(3/8)*agree/pairs.sum(1,keepdims=True)
        l=np.linalg.eigvalsh(self.P-1/self.n)
        y=np.linalg.eigvalsh(self.S)
        lead=np.sort(np.r_[l,y,y])[::-1]
        self.opt=2.-float(lead[:2].sum())
        self.leading=lead[:6].tolist()
        self.log=torch.tensor(self.P)
        self.signal=torch.tensor(self.S)
        self.h=torch.tensor(H/np.sqrt(6))
        # Contrast with direct multiplication at a small, deterministic input.
        gen=np.random.default_rng(51061)
        V=gen.normal(size=(6*self.n,2))
        proj=H@H.T/6
        u=np.ones((6,6))/6
        full=np.kron(u,self.P)+np.kron(proj,self.S)
        np.testing.assert_allclose(self@torch.tensor(V),full@V,atol=1.e-12)

    def __matmul__(self,Q):
        v=Q.view(6,self.n,2)
        mean=self.log@v.mean(0)
        y=(self.h.T@v.reshape(6,-1)).reshape(2,self.n,2)
        main=self.h@(self.signal@y).reshape(2,-1)
        return (mean[None]+main.view(6,self.n,2)).reshape(-1,2)

    def projection(self,F,i,extra=False):
        # E[F | W1,W2,W3] as three zero-mean contributions.
        G=np.zeros((3,6,2))
        for k,p in enumerate(self.X.sum(1)/self.X.sum()):
            v=F.reshape(6,self.n,2)
            u=(v*p[None,:,None]).sum(1)
            G[0 if extra else PICK[i][k]]+=u-u.mean(0)
        return G

def summary(rows):
    d={}
    for k in ['max_excess','individual_worst','calibrated','payload_energy','slack']:
        a=[x[k] for x in rows]
        d[k]=list(map(float,[min(a),np.median(a),max(a)]))
    return d

def assess(P,F,extra,loss):
    G=np.stack([P.projection(f,i,extra) for i,f in enumerate(F)]).reshape(3,18,2)
    C=np.stack([G[i].T@G[j]/6 for i,j in EDGES])
    v,Q=register(C)
    v.update(payload_energy=float((G**2).sum()/(3*12)),slack=v['calibrated']-v['individual_worst'],
             max_excess=loss)
    if not extra:assert v['calibrated']>=1.5-1e-10
    return v,C,Q

def reference(P,arrays):
    rng=np.random.default_rng(242007)
    # The two labels give separate copies of the 2D harmonic. They are
    # individually white after the sqrt(2) scaling on half the population.
    mask=(P.X.sum(1)>0).astype(float)
    assert (mask.sum(0)==1).all() and np.all(mask.sum(1)==P.n//2)
    mats=np.stack([np.sqrt(2)*H[:,None,k]*z[None,:] for z in mask for k in [0,1]],-1)
    A=mats.reshape(6*P.n,4)
    np.testing.assert_allclose(A.T@A/len(A),np.eye(4),atol=1e-12)
    np.testing.assert_allclose(P@torch.as_tensor(A[:,:2]),.1875*A[:,:2],atol=1.e-12)
    np.testing.assert_allclose(P@torch.as_tensor(A[:,2:]),.1875*A[:,2:],atol=1.e-12)
    rows=[]
    for rep in range(512):
        coeff=[]
        for _ in range(3):
            q,r=np.linalg.qr(rng.normal(size=(4,2)))
            coeff.append(q*np.sign(np.diag(r)))
        F=np.stack([A@x for x in coeff])
        stats,C,Q=assess(P,F,False,0.)
        rows.append(stats)
        arrays['haar_'+str(rep)]=np.stack(coeff)
    return dict(summary=summary(rows),rows=rows)

def main(pilot):
    start=time.monotonic()
    rows=[];arms=[];stats={};arrays={}
    seed=SEED+(0 if pilot else 1000)
    reps=1 if pilot else N
    for name,(how,b,pub) in SCHEDULES.items():
        X,meta=route(how,b,pub);P=PhaseOperator(X)
        trials=[]
        for rep in range(reps):
            F=[];gaps=[]
            for i in range(3):
                f,u=fit(P,P.n,'identity',seed+rep*3+i,STEPS)
                # For a hidden label, common_power from the ordinary training
                # helper is phase power, not a three-way shared variance.
                u['phase_power']=u.pop('common_power')
                u.update(arm=i,rep=rep,scheme=name,excess=u['last']-P.opt)
                assert u['excess']>-1e-10
                arms.append(u);gaps.append(u['excess']);F.append(f)
            w,C,Q=assess(P,F,how=='extra',max(gaps))
            key=name+'_'+str(rep)
            arrays[key]=np.stack(F);arrays[key+'_Q']=Q;arrays[key+'_C']=C
            row=dict(scheme=name,rep=rep,**w)
            trials.append(row);rows.append(row)
        sub=summary(trials)
        print(name,round(time.monotonic()-start,2),'gap, D (min/med/max)',sub['max_excess'],
            sub['calibrated'],flush=True)
        stats[name]=dict(summary=sub,optimal=P.opt,leading=P.leading,records=P.n,**meta)
        if name=='published' and not pilot:
            haar=reference(P,arrays)
            print('uniform-optimal',haar['summary']['calibrated'],flush=True)
    dest=ROOT/('work' if pilot else 'results')
    doc=dict(pilot=pilot,seed=seed,reps=reps,rate=LR,steps=STEPS,width=WIDTH,reference_seed=242007,
        torch=torch.__version__,python=sys.version.split()[0],numpy=np.__version__,
        convention='min, median, max over independent triples',
        experiments=stats,uniform_reference=None if pilot else haar,runs=arms)
    (dest/'tri_training.json').write_text(json.dumps(doc,allow_nan=False,indent=2)+'\n',encoding='utf8')
    with (dest/'tri_training.csv').open('w',newline='',encoding='utf8') as fh:
        fw=csv.DictWriter(fh,list(rows[0]));fw.writeheader();fw.writerows(rows)
    np.savez_compressed(dest/'tri_frames.npz',**arrays)

if __name__=='__main__':
    ap=argparse.ArgumentParser()
    ap.add_argument('--pilot',action='store_true')
    main(ap.parse_args().pilot)
