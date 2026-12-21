"""Offline query/retention test. No test-person selection.
Run from project root with python -B experiments/replay.py.
"""
import os
for k in ('OMP_NUM_THREADS','OPENBLAS_NUM_THREADS','MKL_NUM_THREADS'):os.environ[k]='1'
from pathlib import Path
import numpy as np
from itertools import product
import json,csv,sys
if not __debug__:raise RuntimeError('Run without -O')
ROOT=Path(__file__).resolve().parents[1]
SL=(slice(0,4),slice(4,6),slice(6,14))
VIEWS='KFE'
PAIRS=((0,1),(0,2),(1,2))
SIGNS=list(product([1],(1,-1),(1,-1)))
WT=np.array([1,2,2,2,2,1],dtype=float)/10


def partitions(a):
    if not a:yield [];return
    for k in range(1,len(a)):
        for p in partitions(a[1:k]+a[k+1:]):yield [(a[0],a[k])]+p


def matching(m):
    v=np.zeros(6,dtype=int)
    for j,(a,b) in enumerate(m):v[a]=v[b]=j
    return v


MATCH=[matching(m) for m in partitions(list(range(6)))]
assert len(MATCH)==15
NOMS=('open_loop','sealed','visible','one_bit')


def load():
    d=dict(np.load(ROOT/'data'/'gait.npz',allow_pickle=False))
    x=d['raw'].astype('float64')
    g=d['fit']
    assert x.shape==(2026,48,14) and g.sum()==971
    assert set(d['person'][g])=={2,15,51,76,99}
    assert set(d['person'][~g])=={3,4,66,87,90}
    assert np.isfinite(x).all()
    for j in range(1,9):
        take=d['kind']==j
        x[take]-=x[take&g].mean(0)
    x/=np.sqrt((x[g]**2).mean((0,1)))
    d['signal']=x.reshape(2026,6,8,14)
    return d


def coding(d,sl):
    fit=d['fit']
    x=d['signal'][:,:,:,sl]
    z=x[fit].reshape(-1,x.shape[-1])
    assert abs(z.mean(0)).max()<1e-10
    l,v=np.linalg.eigh(z.T@z)
    axis=v[:,-1]
    assert l[-1]-l[-2]>1e-9
    axis*=np.sign(axis[np.argmax(abs(axis))])
    y=x@axis
    first=y[:,:,:2].mean(2)
    tail=y[:,:,2:]
    q=np.arange(1,6)/6
    a=np.quantile(first[fit],q)
    b=np.quantile(tail[fit],q)
    assert np.min(np.diff(a))>0 and np.min(np.diff(b))>0
    return np.digitize(first,a),np.digitize(tail,b),dict(axis=axis.tolist(),early=a.tolist(),late=b.tolist())


def menu(name):
    for k in range(6 if name=='open_loop' else 12):
        ks=np.full(6,k,dtype=int) if name=='open_loop' else ((1 if k<6 else -1)*np.arange(6)+k)%6
        tags={'open_loop':[np.zeros(6,dtype=int)],'sealed':[np.zeros(6,dtype=int)],
              'visible':[np.arange(6)],'one_bit':MATCH}[name]
        for j,tag in enumerate(tags):
            yield (k,j,ks,tag)


def fit_symbols(labels,fit,n):
    a=labels[fit]
    W=np.bincount((n*a[:,:-1]+a[:,1:]).ravel(),minlength=n*n).reshape(n,n)
    S=W+W.T
    r=S.sum(1)
    missing=np.flatnonzero(r==0)
    # Training is exactly on its positive support. Values elsewhere are
    # unrestricted. The stored zero extension is a separate diagnostic.
    active=r>0
    k=r[active]
    nu=k/k.sum()
    T=S[active][:,active]/np.sqrt(np.outer(k,k))
    U=np.linalg.qr(np.sqrt(nu)[:,None],mode='complete')[0][:,1:]
    d,B=np.linalg.eigh(U.T@T@U)
    gap=float(d[-1]-d[-2])
    if gap<1e-8:raise ValueError(('leading tie',gap))
    f=np.zeros(n)
    f[active]=U@B[:,-1]/np.sqrt(nu)
    f*=np.sign(f[np.argmax(abs(f))])
    z=f[labels]
    np.testing.assert_allclose(S@f,d[-1]*r*f,rtol=1e-9,atol=1e-9)
    np.testing.assert_allclose([z[fit].mean(0)@WT,(z[fit]**2).mean(0)@WT],[0.,1.],atol=1e-11)
    return z,dict(min_count=int(k.min()),missing=missing.tolist(),gap=gap,lead=float(d[-1]),values=f.tolist(),counts=W.tolist())


def local(d,codes,name):
    obs=[];tables=[]
    for letter,(u,z,_) in zip(VIEWS,codes):
        fs=[];laws=[]
        for k,j,s,tg in menu(name):
            a=np.take_along_axis(z,s[u][...,None],2)[...,0]
            symbols=a+6*tg[u]
            f,tab=fit_symbols(symbols,d['fit'],6*(1+int(tg.max())))
            fs.append(f)
            laws.append(dict(action=k,pairing=j,times=s.tolist(),tag=tg.tolist(),**tab))
        obs.append(np.stack(fs))
        tables.append(laws)
        print(name,letter,len(laws),'min count',min(t['min_count'] for t in laws),
              'min gap %.6g'%min(t['gap'] for t in laws),flush=True)
    return obs,tables


def cross(obs,fit):
    X=[(v[:,fit]*np.sqrt(WT)[None,None,:]).reshape(len(v),-1) for v in obs]
    return tuple(X[i]@X[j].T/fit.sum() for i,j in PAIRS)


def solve(tables,idx,reverse=False):
    # min over signs first; then min (or diagnostic max) over policies.
    k=np.array(idx[0]);f=np.array(idx[1]);e=np.array(idx[2])
    A,B,C=[x[np.ix_(idx[i],idx[j])] for (i,j),x in zip(PAIRS,tables)]
    opt=None
    for j in range(len(k)):
        val=np.full((len(f),len(e)),np.inf)
        sign=np.zeros(val.shape,dtype=int)
        for u,(_,a,b) in enumerate(SIGNS):
            v=2-2*np.minimum(np.minimum(a*A[j,:,None],b*B[j,None,:]),a*b*C)
            sign[v<val]=u;val=np.minimum(val,v)
        r,s=np.unravel_index((np.argmax(val) if reverse else np.argmin(val)),val.shape)
        x=(float(val[r,s]),[int(k[j]),int(f[r]),int(e[s])],int(sign[r,s]))
        if opt is None or (x[0]>opt[0] if reverse else x[0]<opt[0]):opt=x
    return opt


def stats(F):
    a=np.array([x.mean(0)@WT for x in F])
    var=np.array([((x-m)**2).mean(0)@WT for x,m in zip(F,a)])
    err=[float(((F[i]-F[j])**2).mean(0)@WT) for i,j in PAIRS]
    cor=[float((((F[i]-a[i])*(F[j]-a[j])).mean(0)@WT)/np.sqrt(var[i]*var[j])) for i,j in PAIRS]
    return dict(mean=a.tolist(),variance=var.tolist(),mse=err,correlation=cor,worst=max(err))


def permutations(d):
    rng=np.random.default_rng(130987)
    i=np.flatnonzero(~d['fit'])
    cells=[np.flatnonzero((d['person'][i]==k)&(d['kind'][i]==r))
           for k in np.unique(d['person'][i]) for r in range(1,9)]
    for t in range(199):
        p=np.tile(np.arange(len(i)),(3,1))
        for k in [1,2]:
            for c in cells:p[k,c]=rng.permutation(c)
        yield p


def evaluate(opt,O,T,d,perms):
    target,idx,s=opt
    fit=d['fit']
    F=np.stack([v[j]*b for v,j,b in zip(O,idx,SIGNS[s])])
    a=stats(F[:,fit]);b=stats(F[:,~fit])
    np.testing.assert_allclose(target,a['worst'],atol=2e-10)
    people={str(j):stats(F[:,d['person']==j]) for j in np.unique(d['person'][~fit])}
    H=F[:,~fit]
    unseen=[]
    for j,(k,sl) in enumerate(zip(idx,SL)):
        law=T[j][k]
        u,z,_=coding(d,sl)
        delayed=np.take_along_axis(z,np.array(law["times"])[u][...,None],2)[...,0]
        symbols=delayed+6*np.array(law['tag'])[u]
        missing=np.isin(symbols[~fit],law['missing'])
        unseen.append(dict(blocks=int(missing.sum()),mass=float(missing.mean(0)@WT)))
    null=[]
    for p in perms:
        f=H[np.arange(3)[:,None],p]
        null.append(float(max(((f[i]-f[j])**2).mean(0)@WT for i,j in PAIRS)))
    return dict(indices=idx,signs=SIGNS[s],calibrated_fit=a,held=b,people=people,
        unseen=unseen,held_all_sup='unbounded' if any(q['blocks'] for q in unseen) else b['worst'],
        local_tables=[t[j] for t,j in zip(T,idx)],
        null_median=float(np.median(null)),null_le_observed=int(np.sum(np.array(null)<=b['worst'])),
        null=null),F


def main():
    d=load()
    codes=[coding(d,sl) for sl in SL]
    perms=list(permutations(d))
    report=dict(seed=130987,software=(sys.version.split()[0],np.__version__),
        n=(971,1055),encodings=[c[-1] for c in codes],cases={})
    trace={};frames={}
    for name in NOMS:
        O,T=local(d,codes,name)
        tables=cross(O,d['fit'])
        all_idx=[range(len(o)) for o in O]
        winner=solve(tables,all_idx)
        trace[name]=O,T,tables
        result,F=evaluate(winner,O,T,d,perms)
        result.update(candidate_triples=len(O[0])**3,
            min_count=min(row['min_count'] for v in T for row in v),
            min_gap=min(row['gap'] for v in T for row in v))
        result['complete_counts']=[sum(not r['missing'] for r in t) for t in T]
        report['cases'][name]=result;frames[name]=F
        if name=='one_bit':
            sub=[[i for i,row in enumerate(t) if not row['missing']] for t in T]
            alt=solve(tables,sub)
            report['cases']['fit_complete'],frames['fit_complete']=evaluate(alt,O,T,d,perms)
    k=[z//15 for z in report['cases']['one_bit']['indices']]
    for name in ('sealed','visible','one_bit'):
        O,T,tables=trace[name]
        idx=[range(15*j,15*j+15) if name=='one_bit' else [j] for j in k]
        opt=solve(tables,idx,reverse=(name=='one_bit'))
        lab='fixed_'+(name if name!='one_bit' else 'worst_partition')
        report['cases'][lab],frames[lab]=evaluate(opt,O,T,d,perms)
    rows=[]
    for name,a in report['cases'].items():
        r=dict(case=name,fit=a['calibrated_fit']['worst'],held=a['held']['worst'],
            held_all_sup=a['held_all_sup'],unseen_blocks=sum(t['blocks'] for t in a['unseen']),
            null_median=a['null_median'],null_le=a['null_le_observed'],
            **{f'held_{k}':v['worst'] for k,v in a['people'].items()})
        rows.append(r)
        print(name,*(round(r[z],5) for z in ['fit','held','null_median']),r['null_le'],'held_unseen',r['unseen_blocks'],flush=True)
    out=ROOT/'results'
    (out/'replay.json').write_text(json.dumps(report,allow_nan=False,indent=2)+'\n',encoding='utf8')
    with (out/'replay.csv').open('w',encoding='utf8',newline='') as f:
        w=csv.DictWriter(f,list(rows[0]))
        w.writeheader();w.writerows(rows)
    np.savez_compressed(out/'replay_frames.npz',**frames)


if __name__=='__main__':main()
