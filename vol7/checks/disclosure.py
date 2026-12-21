"""Exact extremal constructions checked against the actual phase table.
The additional randomized norm checks are stress tests, not optimality proofs.
"""
from pathlib import Path
from math import sqrt,log2
import json,numpy as np
from population import harmonics
from rotation import register
if not __debug__:raise RuntimeError('Use Python without -O')
ROOT=Path(__file__).resolve().parents[1]
lam=3/16
HEADS=('identity','linear','arbitrary')
H=harmonics(1)
SIG=np.array([-1.,1.])

def hb(p):
    return -p*log2(p)-(1-p)*log2(1-p) if 0<p<1 else 0.

def setup(how,h):
    if how=='erase':
        W=np.array([[1-h,h,0],[0,h,1-h]])
    else:
        lo=0.;hi=.5
        for _ in range(74):
            e=(lo+hi)/2
            if hb(e)<h:lo=e
            else:hi=e
        W=np.array([[1-e,e],[e,1-e]])
    P=W.mean(0)
    V=(W[1]-W[0])/(2*P)
    alpha=float(P@V**2)
    assert abs(sum(p*hb((1+v)/2) for p,v in zip(P,V))-h)<1.e-12
    assert alpha>=1-h-1.e-13
    # For same labels use the original 6-state harmonic law;
    # otherwise take independent stationary samples.
    states=len(P)*6
    G=(1+H@H.T*(2*lam))/6
    mask=W.T@W/4
    joint=np.kron(mask,G/6)+np.kron(np.outer(P,P)-mask,np.ones((6,6))/36)
    p=joint.sum(1);T=joint/p[:,None]
    np.testing.assert_allclose(p,np.repeat(P/6,6),atol=1.e-14)
    B=joint/np.sqrt(np.outer(p,p))-np.outer(np.sqrt(p),np.sqrt(p))
    np.testing.assert_allclose(np.linalg.eigvalsh(B)[-4:],[lam*alpha]*2+[lam]*2,atol=1.e-14)
    return W,p,V/sqrt(alpha),alpha,T

def extra(head,a,u):
    if head=='identity':return 2*lam*(1-a)*u
    if head=='linear':return lam**2*(2*(1-a)*u-(1-a)**2*u*u)
    return lam**2*(1-a*a)*u

def root(head,a,eta):
    if head=='identity':return eta/(2*lam*(1-a))
    if head=='linear':return (eta/lam**2)/((1-a)*(1+sqrt(1-eta/lam**2)))
    return eta/(lam**2*(1-a*a))

def formula(a,u):
    return 2-.5*(sqrt(1-u)-sqrt(a*u))**2

def gaps(F,T,p):
    E=T@F;G=F.T@(p[:,None]*E)
    # For an unrestricted predictor check sufficiency on each equal-input
    # fibre and hence equality to the full conditional expectation.
    for i in range(len(F)):
        same=np.linalg.norm(F-F[i],axis=1)<1.e-11
        assert np.max(abs(E[same]-E[i]))<1.e-11
    return [2*lam-np.trace(G),lam**2-(G**2).sum()/2,
            lam**2-np.sum(p[:,None]*E**2)/2]

def witness(head,h,u,how):
    W,p,z,a,T=setup(how,h)
    eta=extra(head,1-h,u)
    q=root(head,a,eta)
    # The first two devices weaken their common source (local choice -).
    F=np.vstack([H*(sqrt(1-q)+sqrt(q)*v) for v in z])
    assert np.min(sqrt(1-q)+sqrt(q)*z)>0
    np.testing.assert_allclose(F.T@(p[:,None]*F),np.eye(2),atol=1.e-13)
    np.testing.assert_allclose(F.T@p,0.,atol=1.e-13)
    actual=gaps(F,T,p)
    for n,t in enumerate(HEADS):assert abs(actual[n]-extra(t,a,q))<2.e-13
    M=[np.sum(F.reshape(len(z),6,2)*w[:,None,None],axis=0) for w in W]
    C=[M[0].T@M[0]/24,M[1].T@H/24,H.T@M[1]/24]
    stats,Q=register(C)
    assert abs(stats['calibrated']-formula(a,q))<1.e-11
    if how=='erase':
        assert abs(q-u)<1.e-12
        if head=='identity':
            r=eta/(2*lam)
            d=stats['calibrated']-1.5
            inv=2*r/(1+r-sqrt((1-r)**2-4*(d-r/2)**2))
            assert abs(inv-h)<1.e-9
    else:assert stats['calibrated']>formula(1-h,u)
    return dict(how=how,head=head,h=h,alpha=a,eta=eta,u_erasure=u,u_actual=q,
       error=stats['calibrated'],optimum_at_budget=formula(1-h,u),loss_residual=actual[HEADS.index(head)]-eta)

def stress(total=4096):
    # Spectral charge tested on arbitrary off-plane mixtures. This does
    # not presume an unrestricted predictor attains its input bound.
    rng=np.random.default_rng(271904)
    out={}
    for head in HEADS:
        worst=-1.e9;max_tangent=-1.e9
        for _ in range(total):
            h=rng.uniform(.001,.75);a=1-h;u=rng.uniform(1.e-7,1/64)
            g=sqrt(1-u)-sqrt(a*u)
            d=1-a if head=='linear' else 0.
            budget=2*(2*u-d*u**2)
            s=rng.uniform()
            vals=budget*np.array([s,1-s])
            x=vals/(1+np.sqrt(1-d*vals))
            b=rng.uniform(size=2)*np.sqrt(x)
            if rng.random()<.5:b=np.sqrt(x)
            phi=(2*g-np.sqrt(1-x)+sqrt(a)*np.sqrt(x))**2
            max_tangent=max(max_tangent,float(phi.sum()-2*g*g))
            # In H directions put length b into the label-odd copy,
            # in higher harmonics split the rest in a 1:sqrt(a) ratio.
            y=(2*g-np.sqrt(1-x)+sqrt(a)*b)**2+(1+a)*(x-b*b)
            worst=max(worst,float(y.sum()-2*g*g))
            assert min(x)>=0 and max(x)<=1/16+1e-12
            assert y.sum()<=2*g*g+1e-13 and phi.sum()<=2*g*g+1e-13
        out[head]=dict(count=total,max_ball_residual=worst,max_tangent_sum=max_tangent)
    return out

def main():
    tests=[witness(head,h,u,how) for head in HEADS
        for h in [.01,.05,.1,.2,1/3,.5,.75] for u in [1/4096,1/512,.01,1/64]
        for how in ['erase','flip']]
    x=stress()
    print('tables',len(tests),'stress',x)
    for t in tests:
        if t['h']==.1 and t['u_erasure']==.01:print(t['head'],t['how'],t['eta'],t['alpha'],t['error'])
    (ROOT/'results'/'disclosure.json').write_text(
        json.dumps(dict(examples=tests,stress=x),indent=2,allow_nan=False)+'\n',encoding='utf8')
if __name__=='__main__':main()
