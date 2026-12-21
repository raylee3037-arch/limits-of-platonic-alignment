"""The instrument of section 'When probing selects the bits'. This file
builds actual active tags and computes metrics on deployed white frames.
"""
from itertools import product
from math import sqrt
import numpy as np
from rotation import register,EDGES

CONDS=('directed','reversed','unused','covered','decoupled')
S2=(3,11,7,0,11)
LAMB=1/8
XI=1/64
N=240
if not __debug__:raise RuntimeError('Run without -O')

def make(case):
    """The tag is the high bit and a deletion in the four-bit reading.
    Index it canonically by (setting,high,three remaining bits).
    The question and answer can be read straight from the setting.
    """
    tab=np.full((N,2),np.nan)
    for m in range(1,16):
        ans=bool(m&1)
        b={'directed':0 if ans else 1,
           'reversed':1 if ans else 0,
           'unused':0,'decoupled':1 if ans else 0,
           'covered':(m&-m).bit_length()-1}[case]
        for i,x in product(range(2),range(16)):
            u=x&((1<<b)-1);v=x>>(b+1)
            key=u+(v<<b)
            y=8*i+key
            private=(x>>b)&1
            xhat=(key&((1<<b)-1))+(private<<b)+((key>>b)<<(b+1))
            assert xhat==x and y//8==i
            for j,l in product(range(2),range(16)):
                A=(i+j+(x+l)//16)%2
                assert A==(y//8+j+(xhat+l)//16)%2
            ch=(-1)**((m&x).bit_count())
            tab[(m-1)*16+y,private]=ch
    assert np.isfinite(tab).all()
    d=tab.mean(1)
    assert abs(np.mean(d*d)-S2[CONDS.index(case)]/15)<1e-15
    return d,tab

def law(case,dense=False):
    d,tab=make(case)
    rho=0. if case=='decoupled' else 1/48
    w=np.arange(6)[:,None]*np.pi/3
    H=np.sqrt(2)*np.column_stack((np.cos(w),np.sin(w)))
    X=np.column_stack((np.repeat(H,N,axis=0),np.tile(d,6)))
    A=np.array([[LAMB,0.,rho],[0.,LAMB,0.],[rho,0.,XI]])
    # centered bilinear form (X^T Q)^T A (X^T Q)/n
    s2=float(d@d/N)
    q=(LAMB-XI*s2)
    g=sqrt(q*q+4*rho*rho*s2)
    top=(LAMB+XI*s2+g)/2
    details=dict(s2=s2,D=(1-q/g)*.5,top=top,
                 identity=2.-top-LAMB,linear=1.-(top*top+LAMB**2)/2)
    if dense:
        # Average both unobserved private bits explicitly.
        P=np.zeros((len(X),len(X)))
        for u,v in product(range(2),repeat=2):
            a=np.tile(tab[:,u],6);b=np.tile(tab[:,v],6)
            P+=(1+LAMB*(X[:,:2]@X[:,:2].T)+XI*np.outer(a,b)+
                rho*(np.outer(X[:,0],b)+np.outer(a,X[:,0])))/(4*len(X))
        assert P.min()>0 and np.max(abs(P.sum(1)-1))<1e-13
        test=np.random.default_rng(5432).normal(size=(len(X),2))
        test-=test.mean(0)
        np.testing.assert_allclose(P@test,X@(A@(X.T@test))/len(X),atol=4e-15,rtol=0)
        details['max_diff_dense']=float(abs(P-(1.+X@A@X.T)/len(X)).max())
        assert details['max_diff_dense']<1e-17
    return X,A,details

def metrics(F,X,A):
    n=len(X)
    assert F.shape==(3,n,2) and np.isfinite(F).all()
    np.testing.assert_allclose(F.mean(1),0.,atol=2e-12)
    m=F.transpose(0,2,1)@F/n
    np.testing.assert_allclose(m,np.stack([np.eye(2)]*3),atol=1e-11,rtol=0)
    Z=F.reshape(3,6,-1,2).mean(2)
    pair=[Z[i].T@Z[j]/6 for i,j in EDGES]
    M,Q=register(pair)
    z0=X.T@F/n
    local=z0.transpose(0,2,1)@A@z0
    l0=2.-local.trace(axis1=1,axis2=2)
    l1=1.-np.sum(local**2,axis=(1,2))/2
    d2=X[:,2]@X[:,2]/n
    gained=(z0[:,2,:]**2).sum(1)/d2 if d2 else np.zeros(3)
    return M,Q,dict(identity=l0,linear=l1,private=gained)
