"""A synthetic clock chooses between two real measurements in each block.
Default creates the archived values. --verify recomputes the clocks from
the frozen archive, validates integer witnesses and checks numerical rows.
"""
from pathlib import Path
import sys,json,csv,math,argparse
import replay
import numpy as np
ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/'checks'))
from triad import minors
if not __debug__:raise RuntimeError("Use Python without -O")
DEST=ROOT/'results'/'clock_replay.json'
GRID=[0.,.25,.5,.75,.9,.95,.99,.9999]
SCALE=10**7


def observe(d,laws,tags):
    tables=[]
    for sl,law in zip(replay.SL,laws):
        u,z,_=replay.coding(d,sl)
        time=np.array(law['times'])[u]
        j=np.stack([time,(time+3)%6],axis=2)
        assert (abs(j[:,:,0]-j[:,:,1])==3).all()
        v=np.take_along_axis(z,j,axis=2)
        if tags:v+=6*np.array(law['tag'])[u][...,None]
        tables.append(v)
    return tables


def joint(v,fit,n,public):
    # At k=0 all four transitions have weight one. At k=1 each diagonal
    # transition has weight two. The common factor 1/4 cancels throughout.
    r=v+(n*np.arange(2) if public else 0)
    m=n*(1+int(public))
    S=np.zeros((2,m,m),dtype=np.int64)
    for a in range(2):
        for b in range(2):
            idx=m*r[fit,:-1,a]+r[fit,1:,b]
            J=np.bincount(idx.ravel(),minlength=m*m).reshape(m,m)
            S[0]+=J+J.T
            if a==b:S[1]+=2*(J+J.T)
    p=S[0].sum(axis=1)
    assert np.array_equal(p,S[1].sum(axis=1))
    assert p.sum()==4*10*fit.sum()
    active=p>0
    missing=np.flatnonzero(~active)
    unseen=np.isin(r[~fit],missing)
    meta=dict(missing=missing.tolist(),unseen=int(unseen.sum()),
        unseen_mass=float(unseen.mean((0,2))@replay.WT),minimum=int(p[active].min()))
    return r,S,p,meta


def criterion(S,p):
    m=len(p)//2
    w=np.repeat([1,-1],m)
    assert p@w==0 and np.all(S[0]@w==0) and np.array_equal(S[1]@w,p*w)
    cols=[]
    for b in range(2):
        support=b*m+np.flatnonzero(p[b*m:(b+1)*m])
        ref=support[np.argmax(p[support])]
        for j in support:
            if j==ref:continue
            a=np.zeros(2*m,dtype=object)
            a[ref]=-int(p[j]);a[j]=int(p[ref])
            cols.append(a)
    V=np.stack(cols,axis=1)
    assert np.all((V.T@p)==0) and np.all((V.T@(p*w))==0)
    A=V.T@S[0].astype(object)@V
    B=V.T@(np.diag(p)-S[1]).astype(object)@V
    return A,B


def certify(S,p,entry=None):
    A,B=criterion(S,p)
    bits=minors(B)
    if entry is None:
        from scipy.linalg import eigh
        t,U=eigh(A.astype(float),B.astype(float))
        assert t[-1]>0
        lo=math.floor(SCALE*t[-1]/(1+t[-1]))
        y=[int(round(a*1.e10/max(abs(U[:,-1])))) for a in U[:,-1]]
    else:
        lo=entry['lower'];y=entry['vector']
    assert type(lo) is int and 0<=lo<SCALE
    assert len(y)==len(A) and all(type(a) is int for a in y)
    Q=lo*B-(SCALE-lo)*A
    z=np.array(y,dtype=object)
    score=int(z@Q@z)
    assert score<0
    hi=minors(Q+A+B)
    return dict(lower=lo,upper=lo+1,denominator=SCALE,vector=y,negative=score,
                B_bits=bits,upper_bits=hi)


def optimize(r,S,p,k,fit):
    nu=p[p>0].astype(float)
    C=(1-k)*S[0]+k*S[1]
    T=C[p>0][:,p>0]/np.sqrt(np.outer(nu,nu))
    nu/=nu.sum()
    V=np.linalg.qr(np.sqrt(nu)[:,None],mode='complete')[0][:,1:]
    d,B=np.linalg.eigh(V.T@T@V)
    gap=float(d[-1]-d[-2])
    assert gap>1.e-9,(k,gap)
    f=np.zeros(len(p));f[p>0]=(V@B[:,-1])/np.sqrt(nu)
    # Canonicalize ties between entries of a pure clock.
    pivot=np.flatnonzero(abs(f)>=max(abs(f))-1.e-10)[0]
    f*=np.sign(f[pivot])
    np.testing.assert_allclose(C@f,d[-1]*p*f,atol=1e-8,rtol=1e-10)
    z=f[r]
    np.testing.assert_allclose([z[fit].mean((0,2))@replay.WT,(z[fit]**2).mean((0,2))@replay.WT],
                               [0,1],atol=1e-12)
    return z,dict(lead=float(d[-1]),gap=gap,values=f.tolist())


def mse(dif):
    return float((dif**2).mean(axis=tuple(j for j in range(dif.ndim) if j!=1))@replay.WT)


def score(F):
    mu=F.mean(3)
    h=[mse(f-g[...,None]) for f,g in zip(F,mu)]
    vv=[mse(x) for x in F]
    shared=[mse(F[i]-F[j]) for i,j in replay.PAIRS]
    separate=[h[i]+h[j]+mse(mu[i]-mu[j]) for i,j in replay.PAIRS]
    brute=[mse(F[i][:,:,:,None]-F[j][:,:,None,:]) for i,j in replay.PAIRS]
    np.testing.assert_allclose(brute,separate,rtol=0,atol=1e-12)
    one=[mse(F[i][:,:,:,None]-F[i][:,:,None,:]) for i in range(3)]
    np.testing.assert_allclose(one,2*np.array(h),rtol=0,atol=1.e-12)
    return dict(variance=h,energy=vv,fraction=[v/t for v,t in zip(h,vv)],
        shared=shared,independent=separate,shared_max=max(shared),independent_max=max(separate))


def equal(a,b):
    if isinstance(a,dict):
        assert a.keys()==b.keys()
        for key in a:equal(a[key],b[key])
    elif isinstance(a,list):
        assert len(a)==len(b)
        for x,y in zip(a,b):equal(x,y)
    elif isinstance(a,float):assert abs(a-b)<2.e-8,(a,b)
    else:assert a==b,(a,b)


def rows_of(results):
    rows=[]
    for key,res in results.items():
        for record in res['grid']:
            r=dict(interface=key,kappa=record['k'],top_gap=min(t['gap'] for t in record['local']))
            for kind in ['fit','held']:
                s=record[kind]
                r.update({kind+'_shared':s['shared_max'],kind+'_independent':s['independent_max']})
                for w,v in zip(replay.VIEWS,s['variance']):r[kind+'_v'+w]=v
            r['all_sup']=record['held_all_sup']
            rows.append(r)
    return rows


def main(verify=False):
    d=replay.load()
    fit=d['fit']
    laws=json.loads((ROOT/'results'/'replay.json').read_text(encoding='utf8'))['cases']['one_bit']['local_tables']
    old=json.loads(DEST.read_text(encoding='utf8')) if verify else {}
    results={}
    for tagged in (False,True):
        tables=observe(d,laws,tagged)
        for public in (False,True):
            key=('tagged' if tagged else 'late')+('_public' if public else '_hidden')
            entries=[joint(v,fit,18 if tagged else 6,public) for v in tables]
            meta=[e[-1] for e in entries]
            print(key,[a['missing'] for a in meta],[a['unseen'] for a in meta])
            bad=any(a['unseen'] for a in meta)
            cuts=[]
            if public:
                for i,(_,S,p,_) in enumerate(entries):
                    c=certify(S,p,old[key]['thresholds'][i] if verify else None)
                    cuts.append(c)
                print('threshold lower', [c['lower']/SCALE for c in cuts])
            records=[]
            for k in GRID:
                obs,params=zip(*(optimize(r,S,p,k,fit) for r,S,p,_ in entries))
                if public:
                    for z,par,c in zip(obs,params,cuts):
                        if k*SCALE>=c['upper']:
                            np.testing.assert_allclose(z[fit],np.broadcast_to([1.,-1.],z[fit].shape),atol=1e-8)
                        if k*SCALE<=c['lower']:assert par['lead']>k
                F=np.stack(obs)
                alts=[]
                for s in replay.SIGNS:
                    P=F*np.array(s)[:,None,None,None]
                    alts.append(max(mse(P[i,fit]-P[j,fit]) for i,j in replay.PAIRS))
                # Ties to tolerance use the first sign tuple in the fixed order.
                signs=next(s for s,err in zip(replay.SIGNS,alts) if err<=min(alts)+1.e-12)
                F*=np.array(signs)[:,None,None,None]
                a,b=score(F[:,fit]),score(F[:,~fit])
                people={str(j):score(F[:,d['person']==j]) for j in np.unique(d['person'][~fit])}
                assert abs(a['shared_max']-min(alts))<2.e-12
                if public and not bad and k*SCALE>=max(c['upper'] for c in cuts):
                    assert b['shared_max']<1.e-20 and abs(b['independent_max']-2)<1.e-10
                records.append(dict(k=k,local=list(params),signs=list(signs),fit=a,held=b,people=people,
                    held_all_sup='unbounded' if bad else b['shared_max']))
                print('%.4f'%k,'%.6f %.6f'%(b['shared_max'],b['independent_max']),
                      'v',*(round(v,5) for v in b['variance']))
            results[key]=dict(support=meta,thresholds=cuts,grid=records)
    rows=rows_of(results)
    dest=DEST.with_suffix('.csv')
    if verify:
        equal(results,old)
        with dest.open('r',encoding='utf8',newline='') as f:tab=list(csv.DictReader(f))
        assert len(tab)==len(rows)
        for a,b in zip(rows,tab):
            assert a.keys()==b.keys()
            for key,val in a.items():equal(val,b[key] if isinstance(val,str) else float(b[key]))
        print('Six rational brackets, 32 fits of three tables, 160 participant rows verified.')
        return
    DEST.write_text(json.dumps(results,indent=2,allow_nan=False)+'\n',encoding='utf8')
    with dest.open('w',encoding='utf8',newline='') as f:
        w=csv.DictWriter(f,list(rows[0]))
        w.writeheader();w.writerows(rows)

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--verify',action='store_true')
    main(p.parse_args().verify)
