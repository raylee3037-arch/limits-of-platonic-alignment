"""Check stored terminal fits without a neural network runtime.

Consider final population tables, recorded losses, orthogonality, calibration
and held-out deployment. Does not infer an optimization path from a frame.
Recreate paths with reproduce.py --train.
"""
import os
for key in ('OMP_NUM_THREADS','OPENBLAS_NUM_THREADS','MKL_NUM_THREADS'):
    os.environ[key]='1'
import csv,json,sys
from pathlib import Path
import numpy as np
from population import law,KINDS,conditional,harmonics,value,error
from triangle import route
from rotation import EDGES,cost,register
from sign_model import law as sense,metrics,CONDS
from triad import labels,groups
import replay
if not __debug__:raise RuntimeError('Run without -O')
ROOT=Path(__file__).resolve().parents[1]
OUT=ROOT/'results'
H=harmonics(1)
PAIRS=replay.PAIRS

def close(a,b):
    np.testing.assert_allclose(a,b,rtol=2e-10,atol=2e-10)

def report(stem):
    return json.loads((OUT/(stem+'.json')).read_text(encoding='utf8'))

def table(stem):
    with (OUT/(stem+'.csv')).open(encoding='utf8') as file:
        return list(csv.DictReader(file))

def frames(stem):
    return np.load(OUT/(stem+'.npz'),allow_pickle=False)

def white(F,Q):
    assert F.ndim==3 and F.shape[0]==3 and F.shape[2]==2
    assert Q.shape==(3,2,2) and np.isfinite(F).all() and np.isfinite(Q).all()
    close(F.mean(1),0.)
    for f,q in zip(F,Q):
        close(f.T@f/len(f),np.eye(2))
        close(q.T@q,np.eye(2))

def logs(stem,seed,reps,how):
    data=report(stem)
    assert not data['pilot'] and data['reps']==reps and data['seed']==seed
    assert data['steps']==360 and data.get('lr',data.get('rate'))==.018
    runs=data['runs']
    out={}
    for k in runs:
        a=k.get('arm',k.get('i'))
        j=k['rep'] if 'rep' in k else int(k['key'].split('_')[-1])
        assert k['trajectory'][-1][0]==data['steps'] and k['q_min']>0.
        assert seed+3*j+a==k['seed']
        assert how(k) not in out
        out[how(k)]=k
    return data,out

def shared():
    data,log=logs('training',131031,12,lambda k:(k['interface'],k['head'],k['rep'],k['arm']))
    assert len(log)==288
    rows=table('training')
    assert len(rows)==96
    runs={(k['interface'],k['head'],int(k['rep'])):k for k in rows}
    with frames('frames') as ar:
        assert len(ar.files)==2*len(rows)
        for case in KINDS:
            T,n,_,_=law(case)
            q=np.linalg.eigvalsh(T-1/len(T))[-2:]
            for head in ('identity','linear'):
                opt=2.-sum(q) if head=='identity' else 1.-sum(q*q)/2
                key=case+'_'+head
                group=[]
                for j in range(12):
                    row=runs[case,head,j];group.append(row)
                    F=ar[key+'_'+str(j)];Q=ar[key+'_cal_'+str(j)]
                    white(F,Q)
                    assert F.shape[1]==6*n
                    last=[value(T,f,head=='linear') for f in F]
                    Z=[conditional(f) for f in F]
                    for arm,z in enumerate(Z):
                        k=log[case,head,j,arm]
                        close([k['last'],k['trajectory'][-1][1],k['excess']],
                              [last[arm],last[arm],last[arm]-opt])
                        close(k['common_power'],np.mean(z*z))
                        close(k['first_harmonic'],np.sum((H.T@z/6)**2)/2)
                    close(float(row['optimal_loss']),opt)
                    close(float(row['max_excess']),max(last)-opt)
                    close(float(row['first_mean']),np.mean([np.sum((H.T@z/6)**2)/2 for z in Z]))
                    close(float(row['common_mean']),np.mean(np.square(Z)))
                    low=max(error(Z[i],Z[k]) for i,k in PAIRS)
                    upper=cost([Z[i].T@Z[k]/6 for i,k in EDGES],Q)
                    assert upper>=low-1e-11
                    close([float(row['worst_pair_lower']),float(row['anchor_upper'])],[low,upper])
                for name,v in data['summary'][key].items():
                    a=[float(k[name]) for k in group]
                    close(v,[min(a),np.median(a),max(a)])
    print('Six-phase experiment: both heads, 288 stored fits',flush=True)

def triangle():
    data,log=logs('tri_training',141031,12,lambda k:(k['scheme'],k['rep'],k['arm']))
    rows=table('tri_training')
    assert len(log)==216 and len(rows)==72
    runs={(k['scheme'],int(k['rep'])):k for k in rows}
    sched={'retained':('v',2,False),'parity':('parity',3,False),'published':('parity',3,True),
           'nineteen':('blended',2,False),'late':('last',2,False),'opened':('extra',2,False)}
    with frames('tri_frames') as ar:
        assert len(ar.files)==3*len(rows)+512
        for name,rule in sched.items():
            X,_=route(*rule)
            B=X.sum(0);n=B.shape[1]
            T=np.eye(36)*108+1
            R=B.T@T@B
            A=sum(u.T@T@u for u in X)
            z=np.arange(6)
            # Reassemble the native transitions directly. The two choices give
            # a correlated phase only if the branch is repeated.
            Y=1+.75*np.cos((z[:,None]-z[None,:])*np.pi/3)
            P=(np.kron(Y,A)+np.kron(np.ones((6,6)),R-A))/(6*R[0].sum())
            close(P.sum(1),1.)
            opt=data['experiments'][name]['optimal']
            w=np.linalg.eigvalsh(R/R[0].sum()-1/n)
            h=np.linalg.eigvalsh((3/8)*A/R[0].sum())
            close(opt,2.-np.sort(np.r_[w,h,h])[-2:].sum())
            choices=[[1,2],[0,2],[0,1]] if name!='opened' else [[0,0]]*3
            def project(F):
                v=np.zeros((3,3,6,2))
                for i,f in enumerate(F):
                    for k,key in enumerate(choices[i]):
                        a=np.einsum('x,yxj->yj',X[k].sum(0)/X.sum(),f.reshape(6,n,2))
                        v[i,key]+=a-a.mean(0)
                V=v.reshape(3,18,2)
                return [V[i].T@V[j]/6 for i,j in EDGES],float(np.sum(v*v)/36)
            for j in range(12):
                k=name+'_'+str(j)
                row=runs[name,j]
                F,Q=ar[k],ar[k+'_Q']
                white(F,Q)
                losses=[value(P,f,False) for f in F]
                for i,val in enumerate(losses):
                    r=log[name,j,i]
                    close([r['last'],r['trajectory'][-1][1],r['excess']],[val,val,val-opt])
                C,power=project(F)
                close(C,ar[k+'_C'])
                M,_=register(C)
                close(float(row['payload_energy']),power)
                close(float(row['max_excess']),max(losses)-opt)
                close([float(row[key]) for key in M],list(M.values()))
                close(float(row['calibrated']),cost(C,Q))
            if name=='published':
                mask=(X.sum(1)>0)
                basis=np.stack([np.sqrt(2)*H[:,None,k]*u for u in mask for k in (0,1)],-1).reshape(6*n,4)
                close(P@basis,.1875*basis)
                close(basis.T@basis/(6*n),np.eye(4))
                vals=[]
                for j in range(512):
                    coeff=ar['haar_'+str(j)]
                    for q in coeff:close(q.T@q,np.eye(2))
                    C,_=project(basis@coeff)
                    M,_=register(C)
                    close(M['calibrated'],data['uniform_reference']['rows'][j]['calibrated'])
                    vals.append(M['calibrated'])
                close([min(vals),np.median(vals),max(vals)],data['uniform_reference']['summary']['calibrated'])
    print('Cycle: 216 stored fits, 512 triples of exact optima',flush=True)

def instruments():
    data,log=logs('instrument',154031,12,lambda k:(k['key'],k['i']))
    rows=table('instrument')
    assert len(log)==360 and len(rows)==120
    runs={(k['case'],k['head'],int(k['rep'])):k for k in rows}
    with frames('instrument_frames') as ar:
        assert len(ar.files)==2*len(rows)
        for name in CONDS:
            X,A,target=sense(name,True)
            for metric,val in target.items():close(data['laws'][name][metric],val)
            for head in ('identity','linear'):
                for j in range(12):
                    row=runs[name,head,j]
                    k=f'{name}_{head}_{j}'
                    F,Q=ar[k],ar[k+'_cal']
                    white(F,Q)
                    M,_,L=metrics(F,X,A)
                    for i,val in enumerate(L[head]):
                        info=log[k,i]
                        close([info['trajectory'][-1][1],info['excess'],info['private']],
                           [val,val-target[head],L['private'][i]])
                    close(float(row['max_excess']),max(L[head])-target[head])
                    close(float(row['s2']),target['s2'])
                    close(float(row['star']),target['D'])
                    close(float(row['diff']),M['calibrated']-target['D'])
                    close(float(row['fitted']),L['private'].mean())
                    Z=F.reshape(3,6,-1,2).mean(2)
                    close(cost([Z[i].T@Z[k]/6 for i,k in EDGES],Q),M['calibrated'])
                    close([float(row[u]) for u in M],list(M.values()))
    print('Sign instruments: 360 stored fits with full pair-law checks',flush=True)

def walking():
    doc=report('replay')
    d=replay.load()
    fit=d['fit']
    perms=list(replay.permutations(d))
    assert len(perms)==199
    rows={r['case']:r for r in table('replay')}
    assert len(rows)==8 and set(rows)==set(doc['cases'])
    with frames('replay_frames') as ar:
        assert set(ar.files)==set(rows)
        for k,trial in doc['cases'].items():
            y=labels(d,trial['local_tables'])
            F=ar[k]
            assert F.shape==(3,len(fit),6)
            for i,(Y,local) in enumerate(zip(y,trial['local_tables'])):
                n=len(local['values'])
                z,law0=replay.fit_symbols(Y,fit,n)
                for name in ('counts','values','gap','lead','missing'):close(law0[name],local[name])
                close(z*trial['signs'][i],F[i])
                assert trial['unseen'][i]['blocks']==np.isin(Y[~fit],local['missing']).sum()
            for take,col,part in ((fit,'fit','calibrated_fit'),(~fit,'held','held')):
                fixed=replay.stats(F[:,take])
                for item,v in fixed.items():close(v,trial[part][item])
                close(fixed['worst'],float(rows[k][col]))
            H0=F[:,~fit]
            for i,p in enumerate(perms):
                null=H0[np.arange(3)[:,None],p]
                close(max(np.mean((null[a]-null[b])**2,0)@replay.WT for a,b in PAIRS),trial['null'][i])
            close(np.median(trial['null']),float(rows[k]['null_median']))
    # Projection on the held participant, perturbation, within-event block.
    # Compute canonical correlations of each pair and the two frozen scores
    # independently of the floating-point dual and the integer gap checks.
    one=doc['cases']['one_bit']
    ref=report('triad')['results']['one_bit_fit_difference']
    held=report('triad')['results']['one_bit_held_difference']
    checks=report('triad_null')
    keep=~fit
    gs,weights=groups(d,keep,True)
    Y=labels(d,one['local_tables'])
    fit_ct=[];bases=[]
    for i in range(3):
        v=np.eye(18)[Y[i][keep].reshape(-1)]
        for g in gs:v[g]-=v[g].mean(0)
        v*=np.sqrt(weights[:,None])
        A=np.zeros(18)
        A[ref['metadata']['rows'][i]]=ref['three'][i]
        B=np.array(one['local_tables'][i]['values'])*one['signs'][i]
        z=v@np.c_[A,B]
        fit_ct.append((z/np.linalg.norm(z,axis=0)).reshape(-1,6,2))
        Q,R=np.linalg.qr(v[:,held['metadata']['rows'][i]])
        assert np.min(abs(np.diag(R)))>1e-11
        bases.append(Q.reshape(-1,6,len(R)))
    identity=np.tile(np.arange(keep.sum()),(3,1))
    for k,perm in enumerate([identity]+perms):
        u=[z[p].reshape(-1,z.shape[2]) for z,p in zip(bases,perm)]
        fit0=[z[p].reshape(-1,2) for z,p in zip(fit_ct,perm)]
        b=min(np.linalg.svd(u[i].T@u[j],compute_uv=False)[0] for i,j in PAIRS)
        fixed=np.min([(fit0[i]*fit0[j]).sum(0) for i,j in PAIRS],axis=0)
        line=checks['results'][k]
        close([line['pair'],line['fit_free'],line['fit_jepa']],[b,*fixed])
        close(line['difference'],b-line['upper'])
    print('Walking: 8 schedules, held readings, 199 matched controls and frozen transfers',flush=True)

if __name__=='__main__':
    shared()
    triangle()
    walking()
    instruments()
