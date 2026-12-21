"""Exploratory whole-trial permutations. Fixed participants, perturbation
strata, action laws and within-event clock. The unpermuted document is
audited separately in integer arithmetic by checks/triad.py.
"""
import os
for k in ('OMP_NUM_THREADS','OPENBLAS_NUM_THREADS','MKL_NUM_THREADS'):os.environ[k]='1'
from pathlib import Path
import sys,json,time
import numpy as np
import replay
ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/'checks'))
from triad import labels,groups,dual,EDGES
if not __debug__:raise RuntimeError('Do not disable assertions')

def main():
    start=time.monotonic()
    d=replay.load()
    base=json.loads((ROOT/'results'/'replay.json').read_text(encoding='utf8'))
    exact=json.loads((ROOT/'results'/'triad.json').read_text(encoding='utf8'))
    case=base['cases']['one_bit']
    train=exact['results']['one_bit_fit_difference']
    held=exact['results']['one_bit_held_difference']
    y=labels(d,case['local_tables'])
    g=~d['fit']
    gs,wt=groups(d,g,True)
    X=[];fixed=[];L=[]
    for i in range(3):
        full=np.eye(18)[y[i][g].reshape(-1)]
        u=full.copy()
        for c in gs:
            assert np.ptp(wt[c])==0 and len(c)>=2
            u[c]-=full[c].mean(0)
        u*=np.sqrt(wt[:,None]/wt.sum())
        a=np.zeros(18)
        a[train['metadata']['rows'][i]]=np.array(train['three'][i])/10**9
        b=np.array(case['local_tables'][i]['values'])*case['signs'][i]
        concrete=u@np.column_stack([a,b])
        fixed.append((concrete/np.linalg.norm(concrete,axis=0)).reshape(-1,6,2))
        u=u[:,held['metadata']['rows'][i]]
        A=np.linalg.inv(np.linalg.cholesky(u.T@u))
        X.append((u@A.T).reshape(-1,6,len(A)));L.append(A)
    ident=np.tile(np.arange(int(g.sum())),(3,1))
    records=[]
    for j,sched in enumerate([ident]+list(replay.permutations(d))):
        V=[B[p].reshape(-1,B.shape[-1]) for p,B in zip(sched,X)]
        F=[B[p].reshape(-1,2) for p,B in zip(sched,fixed)]
        T=[V[j].T@V[k] for j,k in EDGES]
        h=min(float(np.linalg.svd(M,compute_uv=False)[0]) for M in T)
        w,diag,_,_=dual(T,L)
        high=sum(diag)/exact['scale']
        low=np.min(np.stack([(F[i]*F[k]).sum(0) for i,k in EDGES]),axis=0)
        records.append(dict(trial=j,pair=h,upper=high,difference=h-high,fit_free=float(low[0]),
            fit_jepa=float(low[1]),weights=w))
        if j%40==0:print(j,round(time.monotonic()-start,2),flush=True)
    assert len(records)==200
    assert abs(records[0]['upper']-held['witness']['upper']/exact['scale'])<=1e-6
    assert abs(records[0]['pair']-min(held['witness']['pair_lower'])/exact['scale'])<=1e-6
    out={}
    for key in ('pair','upper','difference','fit_free','fit_jepa'):
        v=records[0][key];null=np.array([r[key] for r in records[1:]])
        out[key]=dict(observed=v,quantiles=np.quantile(null,[.05,.5,.95]).tolist(),
                      at_least_observed=int((null>=v).sum()))
        print(key,out[key])
    doc=dict(seed=base['seed'],subset='one_bit held; repeat contrasts',
             note='difference = weakest separately optimized pair minus joint spectral upper',
             summary=out,results=records)
    (ROOT/'results'/'triad_null.json').write_text(json.dumps(doc,allow_nan=False,indent=2)+'\n',encoding='utf8')

if __name__=='__main__':main()
