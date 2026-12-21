"""Deterministic one-bit transfer. Exact integer word counts at n=1 and 2.
Independently solve the reduced secular equation to high precision and apply
the complete training law to the proposed eigenfunctions on every record.
All alphabets are mathematical finite state spaces. No training by sampling.
"""
from decimal import Decimal as D, localcontext
from itertools import product, permutations
from pathlib import Path
import sys,json
import numpy as np
from onebit import words,tag,sign
if not __debug__:raise RuntimeError('Do not use -O')
root=Path(__file__).resolve().parents[1]
def rule(z):
    return sign(z if tag(z)==0 else z[2:]+z[:2])

def trig(z):
    a,b,c,d=z
    if tag(z): a,b,c,d=c,d,a,b
    return (0,1,0,-1)[(b-a)%4]+(1,0,-1,0)[(d-c)%4]
assert all(trig(z)==rule(z) for z in words)

def scalar(n,control):
    # Real computations with the two conjugate roots evaluated together.
    with localcontext() as ctx:
        ctx.prec=216
        q=D(4)**n;N=D(2)**n;k=D(3)**(-n)
        p=D(1)/64 if control else D(1)/(16*q)
        mu=1-p
        d=p/q
        g=16*p*p
        # mass, match term, real and absolute imaginary parts of r, active
        cat=[(1-k,d,D(0),D(0),False)]
        for s in (1,-1):
            cat.append((k/N/2,d*(1+s),s/N,D(0),True))
            cat.append((k*(D('0.5')-1/N)/2,d,s/N,D(0),True))
        cat.append((k/2,d,D(0),1/N,True))
        def secular(t):
            if control:
                return (mu-g)*((1-k)/(t-g)+k*t/(t*t-g*t-p*p/q))-1
            return sum(w*(mu-e)**2*(t+e+p*r)/(t*t-(e+p*r)**2-p*p*j*j)
                       for w,e,r,j,_ in cat)-(mu-d)
        lo=mu;hi=D(1)
        assert secular(lo)>0 and secular(hi)<0
        for index in range(678):
            mid=(lo+hi)/2
            if secular(mid)>0:lo=mid
            else:hi=mid
        t=(lo+hi)/2
        assert abs(secular(t))<D('1e-196')
        A=B=0
        for w,e,r,j,active in cat:
            if control:
                if active:
                    x=(mu-g)*(t+p*r)/(t*t-g*t-p*p/q)
                    y=(mu-g)*p*j/(t*t-g*t-p*p/q)
                else:x=(mu-g)/(t-g);y=0
            else:
                den=t*t-(e+p*r)**2-p*p*j*j
                x=(mu-e)*(t+e+p*r)/den
                y=(mu-e)*p*j/den
            A+=w*x;B+=w*(x*x+y*y)
        corr=A/B.sqrt()
        m=q-1
        R=(N*(1-corr*corr)/m).sqrt()
        assert D(0)<R and corr<1
        E=(2*N*(1-corr)/m).sqrt()
        first=p/(m*D(6)**n).sqrt()
        if n>=12:assert abs(R/first-1/mu)<D(2)*p/q
        return dict(n=n,fixed=control,C=float(D(6)**(-n)),r=float(R),
                E_total=float(E*m.sqrt()),norm=float(B.sqrt()),cos=float(corr),
                theta=float(t),rise=float(t-mu),first=float(first),ratio=float(R/first))

def eq(x,y=0,tol=3e-12):
    np.testing.assert_allclose(x,y,atol=tol,rtol=tol)
def enumerate_cells(n):
    X=np.array(list(product(words,repeat=n)))
    K=q=4**n; deg=3**n
    rad=4**np.arange(n-1,-1,-1)
    index1=range(n)
    prompts=list(product(range(4),repeat=n))
    tags=lambda z:tuple(tag(a) for a in z)
    def cell(z):
        s=tuple(rule(a) for a in z)
        return sum(t*2**(n-i) for i,t in enumerate(tags(z)))+int(s.count(-1)%2)
    B=np.array([cell(z) for z in product(words,repeat=n)])
    b=2**(n+1)
    msize=32**n//2
    assert np.array_equal(np.bincount(B),np.full(b,msize))
    A=[X[:,index1,i]@rad for i in prompts]
    edges=[(i,j) for i in range(K) for j in range(K) if all(a!=c for a,c in zip(prompts[i],prompts[j]))]
    assert [i for i,j in edges]==[i for i in range(K) for _ in range(deg)]
    flip=np.array([edges.index((j,i)) for i,j in edges])
    rows=np.array([np.bincount((B*q+A[i])*q+A[j],minlength=b*q*q).reshape(b,q,q)
                   for i,j in edges])
    assert np.array_equal(rows,rows[flip].swapaxes(2,3))
    assert rows.min()>=0 and np.all(rows.sum(-1)==msize//q)
    # Integer check of all 12^n * 2^(n+1) joint histograms. Scalar sign rule
    # below uses direct trigonometric entries, not a Gram approximation.
    symbols=np.array(prompts)
    diff=symbols[None,:,:]-symbols[:,None,:]
    verify=0
    for l,(i,j) in enumerate(edges):
        for u in range(b):
            delta=np.full((q,q),(-1)**(u%2),dtype=int)
            for k,(ia,ib) in enumerate(zip(prompts[i],prompts[j])):
                if ia//2!=ib//2:delta*=0;break
                s=(u>>(n-k))%2
                T=np.array([0,1,0,-1] if (ia//2)==s else [1,0,-1,0])
                delta*=T[(diff[:,:,k]*(ib-ia))%4]
            assert np.array_equal(q*q*rows[l,u],msize*(1+delta))
            verify+=delta.ravel()@delta.ravel()
    assert verify*6**n==rows.size
    return rows/(msize//q),flip,symbols,dict(n=n,worlds=len(X),edges=len(edges),messages=b,
                 peak=msize,cells=len(edges)*b,joint_entries=int(rows.size),C='1/'+str(6**n))

def direct(n,control,P,flip,symbols,formula):
    E,b,q,_=P.shape
    d=3**n
    assert E==q*d
    p=1/64 if control else 1/(16*q)
    mu=1-p;g=16*p*p
    match=p*P.diagonal(axis1=-2,axis2=-1)
    eq(match, np.broadcast_to(match[:,:,:1],match.shape))
    keep=1-p-match
    def by_class(x):
        y=x.reshape(q,d,b,q,-1)
        return np.broadcast_to(y.mean((1,2),keepdims=True),y.shape).reshape(x.shape)
    def T(x):
        intra=p*(P@x[flip])
        if control:
            return intra+g*x[flip].mean(axis=1,keepdims=True)+(mu-g)*by_class(x)
        return intra+match[:,:,:,None]*x[flip]+keep[:,:,:,None]*by_class(keep[:,:,:,None]*x)/(mu-p/q)
    eq(T(np.ones((E,b,q,1))),1)
    # Complex characters stand for real sine/cosine pairs.
    U=(1j)**((symbols@symbols[1:].T)%4)
    H=np.broadcast_to(U,(E,b,q,q-1))
    r=(P@H[flip])*H.conj()
    eq(r,np.broadcast_to(r[:,:,:1],r.shape))
    eq(T(H),mu*H+p*H*r)
    theta=formula['theta']
    odd=(symbols[1:]%2==1).all(1)
    ev=np.where(odd,theta,mu)
    if not control:
        a=match[:,:,:,None]+p*r
        u=keep[:,:,:,None]*(ev+a)/(ev**2-np.abs(a)**2)
    else:
        u=(mu-g)*(ev+p*r)/(ev**2-g*ev-p*p*np.abs(r)**2)
    F=H*u/np.where(odd,formula['norm'],1.)
    trans=T(F)
    err=np.max(np.abs(trans-F*ev))
    eq(trans,F*ev)
    P0=F.reshape(q,-1,q-1)
    eq(P0.mean(axis=1));eq(P0.conj().transpose(0,2,1)@P0/P0.shape[1],np.broadcast_to(np.eye(q-1),(q,q-1,q-1)))
    av=by_class(F)
    r0=np.sqrt(np.mean(abs(F-av)**2))
    E0=np.sqrt(np.mean(abs(F-H)**2)*(q-1))
    eq(r0,formula['r'])
    eq(E0,formula['E_total'])
    return dict(control=control,record_rows=E*b*q,peak_residual=float(err),
                projection=float(r0),total=float(E0))
def main():
    out={'enumeration':[],'scalar':[]}
    for n in [1,2,3,4,6,8,12,16,24,32,48]:
        if n<=2:P,flip,items,t=enumerate_cells(n)
        for c in (False,True):
            s=scalar(n,c)
            out['scalar'].append(s)
            if n<=2:
                record=direct(n,c,P,flip,items,s)
                out['enumeration'].append({**t,**record})
                print(out['enumeration'][-1])
            if n in [4,12,48]: print(n,c,s['ratio'],s['E_total'])
    (root/'results'/'closed.json').write_text(json.dumps(out,indent=2)+'\n',encoding='utf8')
if __name__=='__main__':main()
