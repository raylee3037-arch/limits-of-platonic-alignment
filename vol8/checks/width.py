"""One joint law on 2 requests x 3 objects x 2 private marks per modality.
Compute observed operators and paired deployment Grams from the complete table.
"""
from itertools import product
import sys
from pathlib import Path
import numpy as np
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'experiments'))
from population import dump,eq,components
if not __debug__:raise RuntimeError("run without -O")
X=list(product(range(2),range(3),[-1,1],[-1,1]))
H=np.array([[2,-1,-1],[1,-2,1]],float)/np.sqrt(2)
def pairs(b):
    p=np.zeros((24,24))
    for u,(i,x,r,s) in enumerate(X):
        for v,(j,y,r1,s1) in enumerate(X):
            if i!=j:
                p[u,v]=b*((x,r,s)==(y,r1,s1))
            elif (x==i)==(y==i):
                p[u,v]=(1-b)*(3 if r==r1 else 1)*(3 if s==s1 else 1)/(16*(1 if x==i else 2))
    eq(p,p.T);eq(p.sum(0),1)
    return p/24
def solve(P,d,mode):
    def view(i,x,l,r):
        t=(l,r)[d]
        if mode=='static':return x,t
        if mode=='current':return i,x==i
        return i,x,t
    y=[view(*w)for w in X]
    u=sorted(set(y))
    M=np.eye(len(u))[[u.index(w)for w in y]]
    p,T,A=components(M.T@P@M)
    V=np.stack([np.sqrt(p)*np.array([w[0]==i for w in u]) for i in [0,1]]) if mode!='static' else np.sqrt(p)[None,:]
    B=np.linalg.qr(V.T,mode='complete')[0][:,len(V):]
    eq(V@A@B,0)
    e,F=np.linalg.eigh(B.T@A@B)
    return e[::-1],M@(B@F[:,::-1]/np.sqrt(p)[:,None])
def check(beta):
    P=pairs(beta)
    a=1-beta
    out=dict(beta=beta)
    tasks=np.array([w[0]for w in X])
    truth=np.array([H[i,x] for i,x,l,r in X])
    for mode in ('static','marked','current'):
        (e,U),(g,V)=[solve(P,d,mode)for d in (0,1)]
        eq(e,g)
        if mode=='static':
            eq(e,beta+a*np.array([.75,.5,.375,.25,.125]))
            r=[2-2*np.linalg.svd(U[:,:k].T@V[:,:k]/24,compute_uv=False).sum()/k for k in range(1,6)]
            eq(r,[0,1,4/3,1,6/5])
            out['static']=dict(spectrum=e.tolist(),cross_error=r)
        else:
            assert e[0]>max(abs(e[1:]))
            u,v=U[:,0],V[:,0]
            eq(np.abs(u@v/24),1)
            for i in [0,1]:
                f=u[tasks==i]
                eq(f.mean(),0);eq(f@f/12,1)
            x=abs(truth@u)/24
            if mode=='marked':
                eq(e[0],a/2+np.sqrt(a*a/4+beta*beta+a*beta/2))
                eq(x,np.cos(.5*np.arctan(np.sqrt(3)*beta)))
                assert x<1
            else:
                eq(x,1);eq(e[0],a+beta/2)
            out[mode]=dict(top=e[0],runner_up=max(abs(e[1:])),fidelity_loss=2-2*x)
    return out
if __name__=='__main__':
    Q=[check(b) for b in [.05,.2,.5,.8,.95]]
    print(Q[2])
    dump('width.json',Q)
