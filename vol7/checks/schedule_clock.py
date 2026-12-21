"""A public three-state clock can force a perfect, phase-free optimum.
The raw inputs are three oscillators and the clock. Each device can
sample exactly one of two oscillators before each loss endpoint.
"""
from pathlib import Path
import numpy as np
from math import sqrt
from itertools import product
from rotation import EDGES,register,rot
from coordinated import P6,W,H
import json
ROOT=Path(__file__).resolve().parents[1]
if not __debug__:raise RuntimeError('Use without -O')
THR=[2/7,18/83,(sqrt(27121)-121)/208,3/16]
rho=3/8

def rules(m,k):
    if m==0:return [1.,0.,1.]
    if m==1:return [1.,0.,.5]
    if m==3:return [.5]*3
    # Symmetric optimum for the threshold. For values below the
    # obstruction u, use x=0, which still cannot pass.
    y=8*k/3;u=(1+2*k)/3;b=(1-k)/3;c=(2+k)/6
    x=c*max(y-u,0)/(2*c*max(y-u,0)+b*b)
    return [1.,x,x]

def native(k,p,reveal):
    K=k*np.eye(3)+(1-k)/3
    v=np.column_stack([p,1-np.array(p)])
    keys=sorted({(s,i if reveal else -1) for s,i in product(range(3),range(2)) if v[s,i]})
    n=len(keys)
    index=np.array([[keys.index((s,i if reveal else -1)) if v[s,i] else -1
                  for i in range(2)] for s in range(3)])
    # Directed pair enumerated over each actual setting and both actions.
    joint=np.zeros((6*n,6*n))
    for a,b,i,j in product(range(3),range(3),range(2),range(2)):
        x,y=index[a,i],index[b,j]
        if x<0 or y<0:continue
        A=P6 if i==j else np.full_like(P6,1/6)
        joint[6*x:6*x+6,6*y:6*y+6]+=A*(v[a,i]*K[a,b]*v[b,j]/18)
    w=joint.sum(1);r=np.sqrt(w)
    assert abs(w.sum()-1)<1e-12 and min(w)>0
    eig,Q=np.linalg.eigh(joint/np.outer(r,r)-np.outer(r,r))
    assert eig[0]>-1e-12
    signal=K*(v@v.T)
    peak=np.linalg.eigvalsh(signal)[-1]
    if reveal:
        peak=max(np.linalg.eigvalsh(K*np.sqrt(np.outer(col,col)))[-1] for col in v.T)
    np.testing.assert_allclose(eig[-2:],max(peak*rho,k),atol=2e-12)
    s=np.array([a for a,b in keys]).repeat(6)
    C=H[2*s]
    np.testing.assert_allclose(C.T@(C*w[:,None]),np.eye(2),atol=1e-12)
    np.testing.assert_allclose(joint@C,k*w[:,None]*C,atol=1e-13)
    # Restricted phase sector gives an optimum or an alternative at a tie.
    A=np.zeros((n,n))
    for a,b,i,j in product(range(3),range(3),range(2),range(2)):
        x,y=index[a,i],index[b,j]
        if i!=j or -1 in (x,y):continue
        A[x,y]+=v[a,i]*K[a,b]*v[b,j]/3
    u=w.reshape(-1,6).sum(1)
    val,M=np.linalg.eigh(A/np.sqrt(np.outer(u,u)))
    np.testing.assert_allclose(val[-1],peak,atol=1e-12)
    f=np.repeat(M[:,-1]/np.sqrt(u),6)[:,None]*np.tile(H,(n,1))
    np.testing.assert_allclose(joint@f,peak*rho*w[:,None]*f,atol=1e-13)
    np.testing.assert_allclose(f.T@(w[:,None]*f),np.eye(2),atol=1e-11)
    # On three devices, independently rename cyclic clock states and
    # oscillator coordinates. Compare the actual same-state rows.
    def deploy(F,site):
        z=np.zeros((3,len(W),2))
        for s,j in product(range(3),range(2)):
            t=(s-site)%3
            if v[t,j]:
                z[s]+=v[t,j]*F[6*index[t,j]+W[:,(site-j)%3]]
        return z
    def cost(F,shared):
        tables=[deploy(F,i) for i in range(3)]
        Z=[a.reshape(-1,2) if shared else a.mean(0) for a in tables]
        Z=[a@rot(.27*i)@np.diag([1,(-1)**i]) for i,a in enumerate(Z)]
        return register([Z[i].T@Z[j]/len(Z[i]) for i,j in EDGES])[0]['calibrated']
    c=cost(C,True)
    fresh=cost(C,False)
    fail=cost(f,True)
    assert abs(c)<1.e-11 and abs(fresh-2)<1e-11 and fail>.2
    if k>peak*rho+1.e-9:
        actual=Q[:,-2:]/r[:,None]
        assert abs(cost(actual,True))<1e-10 and abs(cost(actual,False)-2)<1e-10
    return dict(hidden_action=not reveal,score=k,signal=rho*peak,
        margin=k-rho*peak,values=eig[-5:][::-1].tolist(),clock_shared=c,clock_independent=fresh,phase_error=fail)

def main():
    rows=[]
    for m,t in enumerate(THR):
        for k in [0.,.1,t-1e-5,t,t+1e-5,.225,.28,.3,.5,.95]:
            p=rules(m,k)
            assert sum(0<a<1 for a in p)<=m
            for reveal in [False,True]:
                z=native(k,p,reveal)
                assert (k>t)==(z['margin']>1.e-10)
                assert (k<t)==(z['margin']< -1.e-10)
                rows.append(dict(m=m,bound=t,p=p,**z))
        print(m,t,'tie checked with both logs')
    # Outside the analytic comparison a finite grid checks all bias patterns
    # in the symmetrization step. Hiding the action gives a necessary test.
    l=np.arange(21,dtype=float)/20
    P=np.stack(np.meshgrid(l,l,l),axis=-1).reshape(-1,3)
    count=((P>0)&(P<1)).sum(1)
    for m,t in enumerate(THR):
        K=t*np.eye(3)+(1-t)/3
        v=2*P[count<=m]-1
        z=K[None,:,:]*(1.+v[:,:,None]*v[:,None,:])/2
        assert np.linalg.eigvalsh(z)[:,-1].min()>=t/rho-1e-12
    out=dict(thresholds=THR,rho=rho,grid=[int(sum(count<=m)) for m in range(4)],rows=rows)
    (ROOT/'results'/'schedule_clock.json').write_text(json.dumps(out,indent=2)+'\n',encoding='utf8')
    print(out['grid'],len(rows),'training laws and exact tie alternatives')
if __name__=='__main__':main()
