"""Paired independent training of the active sign instrument. No fitting
of an operator, latent labels or cross-device information in the loss.
"""
import os
for key in ('OMP_NUM_THREADS','OPENBLAS_NUM_THREADS','MKL_NUM_THREADS'):
    os.environ[key]='1'
import time,sys,json,csv,argparse
from pathlib import Path
import numpy as np
import torch
from torch import nn
ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/'checks'))
from sign_model import make,law,metrics,CONDS,N
if not __debug__:raise RuntimeError('Run without -O')
torch.set_num_threads(1)
torch.set_num_interop_threads(1)
torch.set_default_dtype(torch.float64)
torch.use_deterministic_algorithms(True)
LR=.018
WIDTH=32
STEPS=360

def fit(X,A,head,seed,steps):
    torch.manual_seed(seed)
    iw=torch.randperm(6)
    il=torch.randperm(N)
    first=nn.Linear(N+6,WIDTH)
    last=nn.Linear(WIDTH,2)
    opt=torch.optim.Adam(list(first.parameters())+list(last.parameters()),lr=LR)
    low=1e25
    trace=[]
    for t in range(steps+1):
        B=first.weight.T
        h=(B[iw,None,:]+B[6+il][None,:,:]+first.bias).reshape(-1,WIDTH)
        if t==0:
            # check the one-hot implementation in the old experiments
            with torch.no_grad():
                I=torch.cat((torch.eye(6)[iw].repeat_interleave(N,0),
                          torch.eye(N)[il].repeat(6,1)),1)
                assert torch.max(abs(first(I)-h))<1e-14
        Z=last(nn.functional.gelu(h))
        Q,R=torch.linalg.qr(Z-Z.mean(0))
        low=min(low,float(R.diag().detach().abs().min())/(len(X)**.5))
        Y=X.T@Q
        C=(Y.T@A@Y)/len(X)
        val=(2.-C.trace()) if head=='identity' else 1.-C.square().sum()/2
        if t in (0,1,10,50,100,200,360,steps):
            trace.append((t,float(val.detach())))
        if t==steps:break
        opt.zero_grad(set_to_none=True)
        val.backward()
        opt.step()
    assert low>1e-10
    return Q.detach().numpy()*np.sqrt(len(X)),dict(seed=seed,q_min=low,trajectory=trace)

def main(pilot):
    out=ROOT/('work' if pilot else 'results')
    seed=153031 if pilot else 154031
    start=time.monotonic()
    reps=1 if pilot else 12
    steps=360 if pilot else STEPS
    records=[];examples={};rows=[];saved={}
    for name in CONDS:
        X,A,target=law(name,dense=True)
        T,B=torch.from_numpy(X),torch.from_numpy(A)
        examples[name]=target
        for head in ('identity','linear'):
            batch=[]
            for j in range(reps):
                series=[fit(T,B,head,seed+3*j+i,steps) for i in range(3)]
                F=np.stack([k[0] for k in series])
                M,Q,z=metrics(F,X,A)
                key=f'{name}_{head}_{j}'
                saved[key]=F
                saved[key+'_cal']=Q
                err=z[head]-target[head]
                for i,(_,k) in enumerate(series):
                    assert abs(z[head][i]-k['trajectory'][-1][1])<1e-12 and err[i]>=-1.e-12
                    records.append(dict(key=key,i=i,**k,excess=float(err[i]),
                                        private=float(z['private'][i])))
                r=dict(case=name,head=head,rep=j,s2=target['s2'],star=target['D'],
                       max_excess=float(max(err)),q_min=min(t['q_min'] for _,t in series),
                       fitted=float(z['private'].mean()),**M,diff=M['calibrated']-target['D'])
                rows.append(r);batch.append(r)
            print(round(time.monotonic()-start,2),name,head,
                   'excess %.4g'%max(k['max_excess'] for k in batch),
                   'theory %.7f'%target['D'],'median %.7f'%np.median([k['calibrated'] for k in batch]),
                   'maxDiff %.4g'%max(abs(k['diff']) for k in batch),flush=True)
    result=dict(pilot=pilot,lr=LR,hidden=WIDTH,steps=steps,seed=seed,reps=reps,torch=torch.__version__,
          python=sys.version.split()[0],numpy=np.__version__,laws=examples,runs=records)
    (out/'instrument.json').write_text(json.dumps(result,indent=2,allow_nan=False)+'\n',encoding='utf8')
    np.savez_compressed(out/'instrument_frames.npz',**saved)
    with (out/'instrument.csv').open('w',encoding='utf8',newline='') as f:
        w=csv.DictWriter(f,list(rows[0]))
        w.writeheader();w.writerows(rows)
if __name__=='__main__':
    ap=argparse.ArgumentParser()
    ap.add_argument('--pilot',action='store_true')
    main(ap.parse_args().pilot)
