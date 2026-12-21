"""Post hoc continuation of the two unusual fits. The original tables and
the random-start comparison are never replaced by these trajectories.
"""
from instrument import torch,nn,ROOT,np,LR,WIDTH,N,law,metrics,json,time
import copy
SEED=154056
ARM=1
RUN=8
REPORT=[0,1,10,50,100,200,360,380,400,500,720,1080,1440,2000,3000,5000,8000,12000]
def one(name,store):
    npX,npA,optimum=law(name)
    X,A=torch.from_numpy(npX),torch.from_numpy(npA)
    key=f'{name}_linear_{RUN}'
    ref=store[key]
    torch.manual_seed(SEED)
    iw=torch.randperm(6)
    il=torch.randperm(N)
    first=nn.Linear(N+6,WIDTH)
    last=nn.Linear(WIDTH,2)
    optim=torch.optim.Adam(list(first.parameters())+list(last.parameters()),lr=LR)
    low=1e9
    def step(t,identity,collect):
        nonlocal low
        B=first.weight.T
        h=(B[iw,None,:]+B[6+il][None,:,:]+first.bias).reshape(-1,WIDTH)
        Z=last(nn.functional.gelu(h))
        Q,R=torch.linalg.qr(Z-Z.mean(0))
        low=min(low,float(R.diag().detach().abs().min())/(len(X)**.5))
        Y=X.T@Q
        C=Y.T@A@Y/len(X)
        obj=2.-C.trace() if identity else 1.-C.square().sum()/2
        optim.zero_grad(set_to_none=True)
        obj.backward()
        if collect:
            grad=sum(float(p.grad.square().sum()) for p in list(first.parameters())+list(last.parameters()))**.5
            F=ref.copy()
            F[ARM]=Q.detach().numpy()*np.sqrt(len(X))
            if t==360:np.testing.assert_allclose(F,ref,rtol=0,atol=5e-13)
            M,_,local=metrics(F,npX,npA)
            rate=np.linalg.svd(npX[:,:2].T@F[ARM]/len(X),compute_uv=False)
            return dict(step=t,next_identity=identity,grad=grad,score=np.linalg.eigvalsh(
                C.detach().numpy())[::-1].tolist(),projection=rate.tolist(),smallest_qr=low,
                triple=M['calibrated'],linear_excess=float(local['linear'][ARM]-optimum['linear']))
    records=[]
    for t in range(361):
        data=step(t,False,t in REPORT)
        if data:records.append(data)
        if t!=360:optim.step()
    base=copy.deepcopy([first.state_dict(),last.state_dict(),optim.state_dict(),low])
    result=dict(prefix=records)
    for change,steps in ((False,12000),(True,1440)):
        a,b,c,low=copy.deepcopy(base)
        first.load_state_dict(a)
        last.load_state_dict(b)
        optim.load_state_dict(c)
        trail=[]
        for t in range(360,steps+1):
            data=step(t,change and t<380,t in REPORT)
            if data:trail.append(data)
            if t!=steps:optim.step()
            if data and t%3000==0:print(name,t,'s2',data['projection'][1],data['linear_excess'],flush=True)
        tag='switch' if change else 'continued'
        assert low>1.e-10
        result[tag]=trail
        print(name,tag,'final',trail[-1],flush=True)
    return result

def main():
    start=time.monotonic()
    doc=dict(seed=SEED,arm=ARM,run=RUN,lr=LR,hidden=WIDTH,steps=[12000,1440],switch=[360,380],control={},cases={})
    with np.load(ROOT/'results'/'instrument_frames.npz',allow_pickle=False) as store:
        for name in ('directed','unused','reversed'):
            x,A,z=law(name)
            f=store[f'{name}_linear_{RUN}'][ARM]
            doc['control'][name]=np.linalg.svd(x[:,:2].T@f/len(f),compute_uv=False).tolist()
        for name in ('covered','decoupled'):
            doc['cases'][name]=one(name,store)
    (ROOT/'results'/'instrument_diagnostic.json').write_text(json.dumps(doc,allow_nan=False,indent=2)+'\n',encoding='utf8')
    print('two post hoc continuations',round(time.monotonic()-start,2),flush=True)
if __name__=='__main__':main()
