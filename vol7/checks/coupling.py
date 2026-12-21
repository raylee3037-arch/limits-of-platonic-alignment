"""Build the endogenous sensor process, combine it with causal
release tables, then optimize the actual observable pair matrices.
Only the acceptance comparisons use the analytic angle. Single CPU.
"""
from pathlib import Path
from itertools import combinations,product
from math import sqrt,log2,ceil
from collections import Counter
import numpy as np,json
from rotation import register,EDGES,rot
ROOT=Path(__file__).resolve().parents[1]
if not __debug__:raise RuntimeError("Run without -O")
cos2=np.array([2,1,-1,-2,-1,1])
lam=1/8
def states(L,arms):
    return np.array(list(product(range(6),*([range(L-1),range(L)]*arms))),dtype=np.int64)
def exact(L,arms=1):
    # Unnormalized density relative to independent uniform draws.
    raw=states(L,arms)
    w=raw[:,0];g=cos2[w]
    scale=96*(L-1)**2
    B=L*(raw[:,1::2]==raw[:,2::2])-1
    base=scale+(scale//8)*cos2[(w[:,None]-w)%6]+3*(B@B.T)
    z=B.sum(axis=1)
    cross=2*(L-1)*(np.outer(g,z)+np.outer(z,g))
    assert np.array_equal(cross,cross.T)
    for T in (base,base+cross):
        assert (T.sum(1)==scale*len(w)).all() and T.min()*32>=13*scale
    return raw,scale,base,cross
def full():
    L=3
    raw,D,B,C=exact(L,3)
    x,d,b,c=exact(L,1)
    assert D==d
    def projector(ids,dim):
        Z=np.zeros((dim,len(ids)),np.int64)
        Z[ids,np.arange(len(ids))]=1
        return Z
    for i in range(3):
        ids=raw[:,0]*6+3*raw[:,2*i+1]+raw[:,2*i+2]
        assert (x[ids]==raw[:,[0,2*i+1,2*i+2]]).all()
        Z=projector(ids,36)
        assert (Z@B@Z.T==36**2*b).all()
        assert (Z@C@Z.T==36**2*c).all()
        F=projector(ids%6,6)
        assert (F@C@F.T==0).all()
    F=projector(raw[:,0],6)
    assert (F@C@F.T==0).all()
    return dict(states=len(raw),entries=B.size,denominator=D,
        uncoupled_min=int(B.min()),coupled_min=int((B+C).min()),
        all_three_marginals_exact=True,device_and_clock_controls_exact=True)

def partitions(n,m=1):
    if n==0:yield ();return
    for i in range(m,n+1):
        for t in partitions(n-i,i):yield (i,)+t
def balanced(n,e):
    e=min(e,n);u,v=divmod(n,e)
    return (u,)*(e-v)+(u+1,)*v
def chunks(ns):
    f=0
    for n in ns:yield tuple(range(f,f+n));f+=n

def ent(w):
    return -sum(float(z)*log2(float(z)) for z in w if z>0)
def entropy_leaf(L,k,e):
    return log2(L)-(L-k)/L*ent([v/(L-k) for v in balanced(L-k,e)])
def binary_cost(ns):
    # Expected questions for fixed leaves with no depth restriction, by Huffman.
    q=list(ns);u=0
    while len(q)>1:
        q.sort();v=q[0]+q[1];u+=v;q=[v]+q[2:]
    return u/sum(ns)
def strategies(L,p,b,e=None):
    for ns in partitions(L-1):
        if len(ns)>2**p:continue
        if e and any(k+ceil((L-k)/e)>b for k in ns):continue
        yield ns

def leaf(L,G,b,e=None):
    """Yield (probability, posterior) pairs, later turned into a real encoder."""
    k=len(G);out=sorted(set(range(L))-set(G))
    if e is not None or b>k:
        for idx in chunks(balanced(L-k,e or L)):
            q=np.zeros(L)
            q[list(G)]=1/L
            q[[out[j] for j in idx]]=(L-k)/(L*len(idx))
            yield len(idx)/(L-k),q
        return
    if b==1:
        for row in np.eye(L):yield 1/L,row
        return
    t=1-1/sqrt(b);mu=k/L;r=min(t,mu);rate=(mu-r)/(1-r)
    sets=list(combinations(G,b-1))
    for inside,i in product(sets,out):
        q=np.zeros(L);q[list(inside)]=r/(b-1);q[i]=1-r
        yield (1-rate)/(len(sets)*(L-k)),q
    if rate>0:
        sets=list(combinations(G,b))
        for inside in sets:
            q=np.zeros(L);q[list(inside)]=1/b
            yield rate/len(sets),q

def encoder(L,ns,b,e=None):
    # In a leaf the tag is generated before seeing the actual setting m.
    # The slot is a function of the input and tag only.
    laws=[];weighted=0.;peak=0
    for G in chunks(ns):
        ps,qs=zip(*leaf(L,G,b,e))
        p=np.array(ps);q=np.stack(qs)
        W=L*(p[:,None]*q).T
        np.testing.assert_allclose(W.sum(axis=1),1,atol=4e-15,rtol=0)
        np.testing.assert_allclose(q.sum(axis=1),1,atol=4e-15,rtol=0)
        assert np.all(W>=0) and (not e or W.shape[1]<=e)
        peak=max(peak,len(p));dec={};slot={}
        for y,Q in enumerate(q):
            for j,x in enumerate(np.where(Q>0)[0]):
                assert j<b
                dec[y,j]=int(x);slot[x,y]=j
        for m in G:
            for x,y in zip(*np.where(W>0)):
                assert dec[y,slot[x,y]]==x
            laws.append(W)
        h=sum(a*ent(z) for a,z in zip(p,q))
        if e:assert abs(h-entropy_leaf(L,len(G),e))<1e-12
        weighted+=h*len(G)/(L-1)
    dim=sum(W.shape[1] for W in laws)
    A=np.zeros((L*(L-1),dim))
    start=0
    for m,W in enumerate(laws):
        A[m*L:(m+1)*L,start:start+W.shape[1]]=W
        start+=W.shape[1]
    return A,weighted,peak

def envelope(L,k,b):
    if k<b:return 0.
    if b==1:return float(k)
    t=1-1/sqrt(b);mu=k/L
    v=mu**2/(b-1) if mu<=t else 1/b-2*t*(1-mu)/(b-1)
    return max(0.,(L*L*v-k)/(L-1))

def s_target(L,ns,b):return sum(envelope(L,k,b) for k in ns)/(L-1)
def dx(L,s):
    t=lam-s/(32*(L-1))
    return (1-t/sqrt(t*t+8*s/(48**2*(L-1))))/2

def evaluate(L,raw,scale,B,C,ns,b,how=None,e=None):
    if how=='open':
        release=np.eye((L-1)*L);h=0.;peak=L
    else:release,h,peak=encoder(L,ns,b,e)
    D=(L*(raw[:L*(L-1),1]==raw[:L*(L-1),2])-1)/sqrt(L-1)
    d=(D@release)/release.sum(0)
    pr=release.mean(axis=0);s=float(pr@(d*d))
    assert abs(s-(1. if how=='open' else s_target(L,ns,b)))<1e-12
    A=np.kron(np.eye(6),release)
    prob=A.mean(0);root=np.sqrt(prob);J=A.T@(B+(C if how!='open' else 0))@A/(scale*len(raw)**2)
    np.testing.assert_allclose(prob,J.sum(0),atol=2e-15,rtol=0)
    T=J/prob[:,None]
    eig,X=np.linalg.eigh(J/np.outer(root,root)-np.outer(root,root))
    assert eig[0]>-1.e-12 and eig[-2]-eig[-3]>.09
    F=X[:,-2:]/root[:,None]
    assert np.max(abs(prob@F))<2e-12
    np.testing.assert_allclose(F.T@(prob[:,None]*F),np.eye(2),atol=2e-12,rtol=0)
    target=eig[-2:]
    # Identity gain, fitted linear gain, conditional-mean gain.
    K=F.T@J@F
    loss=np.array([np.trace(K),np.sum(K*K),np.sum(prob[:,None]*(T@F)**2)])
    best=[target.sum(),target@target,target@target]
    np.testing.assert_allclose(loss,best,atol=1.e-12,rtol=0)
    # Independent panel records within one deployment. Change both
    # bases and handedness before solving the joint O(2) problem.
    avg=(A@F).reshape(6,L*(L-1),2).mean(1)
    Z=[avg,avg@rot(.8)@np.diag([1.,-1.]),avg@rot(-.51)]
    Cx=[Z[i].T@Z[j]/6 for i,j in EDGES]
    obs=register(Cx)[0]['calibrated']
    ans=0. if how=='open' else dx(L,s)
    assert abs(obs-ans)<5.e-12
    return dict(L=L,partition=list(ns),slots=b,tags=peak,hidden=h,s2=s,observations=len(prob),
        three_eigenvalues=eig[-3:][::-1].tolist(),gains=loss.tolist(),D=ans,registered=obs)

def main():
    full_report=full()
    control=[];runs=[];limited=[]
    for L in range(3,7):
        raw=exact(L)
        control.append(evaluate(L,*raw,(L-1,),1,'open'))
        stats={}
        for p in range(1+(L-2).bit_length()):
            ns=balanced(L-1,2**p)
            for b in range(1,L+1):
                all_ns=list(strategies(L,p,b))
                for N in all_ns:
                    if (b,N) not in stats:stats[b,N]=evaluate(L,*raw,N,b)
                z=stats[b,ns]
                assert abs(z['D']-min(stats[b,N]['registered'] for N in all_ns))<5e-12
                assert abs(z['s2']-min(stats[b,N]['s2'] for N in all_ns))<1e-12
                runs.append(dict(p=p,partitions=len(all_ns),**z))
            for e in range(1,L+1):
                k=max(ns);bl=k+ceil((L-k)/e)
                assert all(not list(strategies(L,p,t,e)) for t in range(1,bl))
                allowed=list(strategies(L,p,bl,e))
                assert ns in allowed
                # Check the claimed conditional increment by enumerating all
                # leaf-size partitions and all (sorted) bucket occupancies.
                def opt(k):
                    return log2(L)-(L-k)/L*max(ent([r/(L-k) for r in size]) for size in
                        partitions(L-k) if len(size)<=e and max(size)<=bl-k)
                right,chosen=min((sum(k*opt(k) for k in sizes)/(L-1),sizes) for sizes in allowed)
                z=evaluate(L,*raw,chosen,bl,e=e)
                assert z['D']<1e-14 and abs(z['hidden']-right)<1e-12
                limited.append(dict(p=p,public_budget=e,**z))
    for z in limited:
        if z['L']==6 and z['public_budget']==5:print(z['p'],z['partition'],z['slots'],z['hidden'])
    print(full_report)
    print('Exact thresholds',len(limited),'unlimited-tag budgets',len(runs),'control',len(control))
    print('Largest registration error',max(abs(z['registered']-z['D']) for z in runs+limited+control))
    report=dict(full=full_report,control=control,unlimited=runs,exact=limited)
    (ROOT/'results'/'coupling.json').write_text(json.dumps(report,indent=2)+'\n',encoding='utf8')
if __name__=='__main__':main()
