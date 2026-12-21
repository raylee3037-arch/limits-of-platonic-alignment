"""The three-device, two-coordinate minimax registration problem.
Weighted mean inner products are represented by the three cross matrices
in cyclic order. All deployments are centered and white. No fitted targets.
"""
from itertools import product
import numpy as np
from math import pi,sin,cos

EDGES=((0,1),(1,2),(2,0))

def rot(t):
    return np.array([[cos(t),-sin(t)],[sin(t),cos(t)]])

def cost(C,Q):
    return max(float(2-np.trace(Q[i].T@M@Q[j])) for M,(i,j) in zip(C,EDGES))

def one_orientation(C,d):
    X=np.stack([d[i]@M@d[j] for M,(i,j) in zip(C,EDGES)])
    a=np.trace(X,axis1=1,axis2=2)
    b=X[:,0,1]-X[:,1,0]
    r=np.hypot(a,b);phi=np.arctan2(b,a)
    rem=float((phi.sum()+pi)%(2*pi)-pi)
    lo=0.;hi=float(r.min())
    if hi<=1.e-13:
        ph=phi.copy();ph[int(np.argmin(r))]-=rem
    else:
        for _ in range(60):
            mid=(lo+hi)*.5
            widths=np.arccos(np.clip(mid/r,0,1))
            if widths.sum()>=abs(rem):lo=mid
            else:hi=mid
        widths=np.arccos(np.clip(lo/r,0,1))
        if widths.sum()==0:ph=phi
        else:ph=phi-rem*widths/widths.sum()
    Q=np.stack([d[0],d[1]@rot(ph[0]),d[2]@rot(ph[0]+ph[1])])
    e=cost(C,Q)
    assert abs(e-(2-lo))<1e-10,(e,lo,rem,r,ph)
    return 2-hi,e,Q

def register(C):
    assert np.shape(C)==(3,2,2)
    sols=[]
    for a,b in product([1,-1],repeat=2):
        sols.append(one_orientation(C,[np.eye(2),np.diag([1.,a]),np.diag([1.,b])]))
    _,best,Q=min(sols,key=lambda t:t[1])
    lower=min(t[0] for t in sols)
    floor=max(float(2.-np.linalg.svd(m,compute_uv=False).sum()) for m in C)
    assert floor<=best+1.e-10 and lower<=best+1.e-10 and best-lower<1.e-10 and best<2+1.e-10
    for q in Q:np.testing.assert_allclose(q.T@q,np.eye(2),atol=1e-12)
    return dict(individual_worst=floor,calibrated=best,bracket=max(best-lower,0.)),Q

def selfcheck():
    eye=np.eye(2)
    reflection=np.diag([1.,-1.])
    for C,val in [
        ([eye]*3,0),([eye/4]*3,1.5),([eye/4,eye/4,reflection/4],2),
        ([eye/4,eye/4,-eye/4],1.75),
        ([eye/4,eye/4,rot(.9)/4],2-.5*cos(.3)),([eye/8,eye/3,eye/4],1.75)]:
        d,Q=register(C);assert abs(val-d['calibrated'])<1e-10
    # Invariance under independent changes of frame, including reflections.
    rng=np.random.default_rng(30017)
    for _ in range(200):
        f=[np.linalg.qr(rng.normal(size=(20,2)))[0] for _ in range(3)]
        g=[a@rot(rng.normal())@np.diag([1,rng.choice([-1,1])]) for a in f]
        def v(x):
            C=[x[i].T@x[j] for i,j in EDGES]
            return register(C)[0]['calibrated']
        assert abs(v(f)-v(g))<1e-10
    print('Joint O(2): exact triangle cases and 200 independent invariance checks passed.')

if __name__=='__main__':selfcheck()
