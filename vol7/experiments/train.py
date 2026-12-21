"""Independent population training under four disclosure rules.
Usage: python -B experiments/train.py [--pilot]
"""
import os
for k in ('OMP_NUM_THREADS','OPENBLAS_NUM_THREADS','MKL_NUM_THREADS'):os.environ[k]='1'
import argparse,csv,sys,time,json
from pathlib import Path
from itertools import combinations
import numpy as np
import torch
from torch import nn
if not __debug__:raise RuntimeError('Do not disable assertions')
torch.set_num_threads(1)
torch.set_num_interop_threads(1)
torch.set_default_dtype(torch.float64)
torch.use_deterministic_algorithms(True)
ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/'checks'))
from population import law,harmonics,conditional,error,KINDS
PAIRS=list(combinations(range(3),2))
LR=.018
STEPS=360
SEED=130031
N=12
WIDTH=32


def fit(T,n,head,seed,steps):
    # Independent naming of both observable fields. Input rows index the
    # Cartesian product W x R and have equal positive endpoint probabilities.
    torch.manual_seed(seed)
    X=torch.cat((torch.eye(6)[torch.randperm(6)].repeat_interleave(n,0),
                 torch.eye(n)[torch.randperm(n)].repeat(6,1)),dim=1)
    net=nn.Sequential(nn.Linear(n+6,WIDTH),nn.GELU(),nn.Linear(WIDTH,2))
    optim=torch.optim.Adam(net.parameters(),lr=LR)
    scale=1/len(X)
    curve=[]
    low=1e9
    for step in range(steps+1):
        Z=net(X)
        Q,R=torch.linalg.qr(Z-Z.mean(0))
        low=min(low,float(R.detach().diagonal().abs().min())*(scale**.5))
        C=Q.T@(T@Q)
        objective=1.-C.square().sum()/2 if head=='linear' else 2.-C.trace()
        if step in (0,1,10,50,100,200,steps):curve.append((step,float(objective.detach())))
        if step==steps:break
        optim.zero_grad(set_to_none=True)
        objective.backward()
        optim.step()
    F=Q.detach().numpy()/scale**.5
    assert low>1e-10 and np.isfinite(F).all()
    np.testing.assert_allclose(F.mean(0),0.,atol=1e-10)
    np.testing.assert_allclose(F.T@F/len(X),np.eye(2),atol=1e-11)
    mean=conditional(F)
    power=float((mean**2).mean())
    h=float(np.linalg.norm(harmonics(1).T@mean/6,'fro')**2/2)
    assert -1e-11<=h<=power+1e-11 and power<=1+1e-11
    return F,dict(seed=seed,last=curve[-1][1],trajectory=curve,q_min=low,
                  common_power=power,first_harmonic=h)


def registration(A):
    out={}
    lower=[]
    for i,j in PAIRS:
        e=float(error(A[i],A[j]))
        out['pair_'+str(i)+str(j)]=e
        lower.append(e)
    Q=[np.eye(2)]
    for j in [1,2]:
        u,_,vt=np.linalg.svd(A[j].T@A[0]/6)
        Q.append(u@vt)
    upper=max(2.-np.trace(Q[i].T@A[i].T@A[j]@Q[j])/6 for i,j in PAIRS)
    assert upper>=max(lower)-1e-10 and upper<=4+1e-12
    out['worst_pair_lower']=max(lower)
    out['anchor_upper']=float(upper)
    return out,Q


def main(pilot):
    reps=1 if pilot else N
    allrows=[];summary={};log=[];arrays={};start=time.monotonic()
    for name in KINDS:
        P,n,_,_=law(name)
        T=torch.as_tensor(P)
        leading=np.linalg.eigvalsh(P-1/len(P))[-2:]
        for head in ('identity','linear'):
            prefix=name+'_'+head
            star=float(1.-np.mean(leading**2) if head=='linear' else 2.-leading.sum())
            records=[]
            for rep in range(reps):
                F=[];runs=[]
                for arm in range(3):
                    # same seed index across interfaces and across objectives
                    seed=SEED+(0 if pilot else 1000)+3*rep+arm
                    X,z=fit(T,n,head,seed,STEPS)
                    z.update(arm=arm,rep=rep,head=head,interface=name,excess=z['last']-star)
                    assert z['excess']>=-1e-10
                    F.append(X);runs.append(z);log.append(z)
                metrics,Q=registration([conditional(x) for x in F])
                arrays[prefix+'_'+str(rep)]=np.stack(F)
                arrays[prefix+'_cal_'+str(rep)]=np.stack(Q)
                r=dict(interface=name,head=head,rep=rep,optimal_loss=star,
                     max_excess=max(x['excess'] for x in runs),
                     common_mean=sum(x['common_power'] for x in runs)/3,
                     first_mean=sum(x['first_harmonic'] for x in runs)/3,
                     **metrics)
                records.append(r);allrows.append(r)
            sub={}
            for k in ('max_excess','common_mean','first_mean','worst_pair_lower','anchor_upper'):
                v=np.array([r[k] for r in records])
                sub[k]=[float(x) for x in (v.min(),np.median(v),v.max())]
            summary[prefix]=sub
            print(round(time.monotonic()-start,2),prefix,'max gap %.4g'%sub['max_excess'][-1],
                  'median worst %.6g'%sub['anchor_upper'][1],flush=True)
    dest=ROOT/('work' if pilot else 'results')
    config=dict(pilot=pilot,seed=SEED+(0 if pilot else 1000),reps=reps,lr=LR,steps=STEPS,hidden=WIDTH,
        python=sys.version.split()[0],torch=torch.__version__,numpy=np.__version__,
        scheme='min, median, max among triples',summary=summary,runs=log)
    (dest/'training.json').write_text(json.dumps(config,indent=2,allow_nan=False)+'\n',encoding='utf8')
    np.savez_compressed(dest/'frames.npz',**arrays)
    with (dest/'training.csv').open('w',encoding='utf8',newline='') as f:
        w=csv.DictWriter(f,list(allrows[0]))
        w.writeheader();w.writerows(allrows)


if __name__=='__main__':
    ap=argparse.ArgumentParser()
    ap.add_argument('--pilot',action='store_true')
    main(ap.parse_args().pilot)
