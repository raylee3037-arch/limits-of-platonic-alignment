"""Build and whiten finite paired-event laws for the 3-object and graph experiments."""
import json
from pathlib import Path
import numpy as np
from scipy.linalg import null_space
if not __debug__:raise RuntimeError("run without -O")
ROOT=Path(__file__).resolve().parents[1]
H=np.array([[2,-1,-1],[1,-2,1]],dtype=float)/np.sqrt(2)

def dump(name,o):
    (ROOT/'results'/name).write_text(json.dumps(o,indent=1,allow_nan=False,
        default=lambda v:v.tolist()if isinstance(v,np.ndarray)else v.item())+'\n',encoding='utf8')

def eq(a,b,tol=2e-11):
    np.testing.assert_allclose(a,b,rtol=tol,atol=tol)

def components(P):
    eq(P,P.T);eq(P.sum(),1)
    p=P.sum(1)
    assert min(p)>0 and P.min()>=-1e-14
    T=P/p[:,None]
    A=P/np.sqrt(np.outer(p,p))
    eq(T.sum(1),1);eq(A,A.T);eq(p@T,p)
    return p,T,A

def six(beta):
    # cue by object. Each row represents one physical law before writing.
    W=np.zeros((6,6))
    for c in range(2):
        for i in range(3):
            a=3*c+i
            W[a,3*(1-c)+i]=beta/6
            same=np.flatnonzero(H[c]==H[c,i])
            W[a,3*c+same]=(1-beta)/(6*len(same))
    eq(W.sum(0),1/6);eq(W,W.T)
    return W

def lift_channel(beta,Y):
    eq(Y.sum(1),1)
    assert Y.min()>=0
    return components(Y.T@six(beta)@Y)

def centered(A,p,groups=None):
    if groups is None:groups=np.zeros(len(p),dtype=int)
    Z=[]
    for g in sorted(set(groups)):
        idx=np.where(groups==g)[0]
        z=null_space(np.sqrt(p[idx])[None,:])
        assert z.shape[1]==len(idx)-1
        Q=np.zeros((len(p),z.shape[1]))
        Q[idx]=z
        Z.append(Q)
    B=np.hstack(Z)
    eq(B.T@B,np.eye(B.shape[1]))
    return B,B.T@A@B

def centered_spectrum(P):
    p,T,A=components(P)
    B,R=centered(A,p)
    ev,U=np.linalg.eigh(R)
    return ev,B@U/np.sqrt(p[:,None])

def per_label(W,targets):
    # counts only positive-probability class supports
    k=int(np.max(targets))+1
    M=W@np.eye(k)[np.asarray(targets)]
    return M.sum(1)-M.max(1)
