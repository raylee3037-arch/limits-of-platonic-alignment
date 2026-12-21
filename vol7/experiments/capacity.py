"""Can the same width-32 MLP actually realize the whole published optimum?
Write weights analytically. The comparisons run the original input naming,
GELU, QR whitening, loss and backward pass. There is no retraining here.
"""
from triangle_train import ROOT, WIDTH, PhaseOperator, route, H, assess
import json
from pathlib import Path
import numpy as np
import torch
from torch import nn
if not __debug__: raise RuntimeError('Use Python without -O')


def prepare(P,seed):
    n=P.n
    torch.manual_seed(seed)
    U=torch.eye(6)[torch.randperm(6)]
    V=torch.eye(n)[torch.randperm(n)]
    X=torch.cat((U.repeat_interleave(n,0),V.repeat(6,1)),dim=1)
    layer=nn.Sequential(nn.Linear(n+6,WIDTH),nn.GELU(),nn.Linear(WIDTH,2))
    mask=torch.tensor(P.X.sum(1)>0,dtype=torch.float64)
    assert torch.all(mask.sum(0)==1)
    with torch.no_grad():
        for param in layer.parameters():param.zero_()
        # g(I_y + I_b), b in {0,1}, y in {0..5}, and six g(I_y).
        layer[0].weight[:18,:6]=U.repeat(3,1)
        layer[0].weight[:12,6:]=(mask@V).repeat_interleave(6,0)
    return X,layer,mask


def apply(P,prepared,values):
    X,net,mask=prepared
    Y=torch.as_tensor(values)
    assert torch.max(Y.sum(1).abs())<1e-12
    a,b=net[1](torch.tensor([1.,2.]))
    with torch.no_grad():
        m=Y/(b-2*a)
        net[2].weight[:,:12]=m.reshape(-1,2).T
        net[2].weight[:,12:18]=-m.sum(0).T
    net.zero_grad(set_to_none=True)
    Z=net(X)
    target=torch.einsum('byo,br->yro',Y,mask).reshape(-1,2)
    err=float((Z.detach()-target).abs().max())
    assert err<1e-12
    Q,R=torch.linalg.qr(Z-Z.mean(0))
    loss=2.-(Q.T@(P@Q)).trace()
    gap=abs(float(loss.detach())-P.opt)
    loss.backward()
    grad=max(float(q.grad.abs().max()) for q in net.parameters())
    assert gap<1e-12 and grad<1e-10
    return Q.detach().numpy()*np.sqrt(len(X)), [err,gap,grad]


def main():
    X,_=route('parity',3,True)
    P=PhaseOperator(X)
    seed=141031
    data=[prepare(P,seed+i) for i in range(3)]
    reference=json.loads((ROOT/'results'/'tri_training.json').read_text(encoding='utf8'))['uniform_reference']['rows']
    assert len(reference)==512
    residuals=[]
    out=dict(width=WIDTH,units=18,seed=seed,records=P.n,loss=P.opt,random_triples=len(reference))
    with np.load(ROOT/'results'/'tri_frames.npz',allow_pickle=False) as saved:
        for k in range(-2,len(reference)):
            if k<0:
                z=np.tile(H,(3,2,1,1))
                if k==-1:z[0,0,:,1]*=-1
                expected=2. if k==-1 else 1.5
            else:
                z=np.sqrt(2)*H@saved['haar_'+str(k)].reshape(3,2,2,2)
                expected=reference[k]['calibrated']
            frames=[]
            for arg,val in zip(data,z):
                f,r=apply(P,arg,val);residuals.append(r);frames.append(f)
            metrics,_,_=assess(P,frames,False,0.)
            deviation=abs(metrics['calibrated']-expected)
            assert deviation<1e-10
            if k<0:out['reflected' if k==-1 else 'coherent']=metrics
            for entry in residuals[-3:]:entry.append(deviation)
    out['max_abs']=dict(zip(['output','optimum','gradient','edge_error'],np.max(residuals,0).tolist()))
    print(out)
    (ROOT/'results'/'capacity.json').write_text(json.dumps(out,indent=2,allow_nan=False)+'\n',encoding='utf8')
if __name__=='__main__':main()
