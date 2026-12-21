"""Finite checks of the deterministic fixed-rate construction.
No stochastic search. Use the smaller quotient by simultaneous label shifts.
"""
from pathlib import Path
from itertools import product
from fractions import Fraction as Fr
import numpy as np
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'experiments'))
from population import eq,dump
if not __debug__:raise RuntimeError("run without -O")

def section(k):
    # Addition on binary coefficient tuples, polynomial basis with t^d=t+1.
    d=2*k
    q=1<<d
    assert d in (2,4,6)
    def mul(a,b):
        s=0
        for i in range(d):
            if b&1:s^=a
            b>>=1
            a*=2
            if a>=q:a^=q+3
        return s
    for a in range(1,q):assert {mul(a,b) for b in range(q)}==set(range(q))
    root={mul(a,a):a for a in range(q)}
    def mask(x):
        value=0
        for i in range(d):
            for j in range(i+1,d):
                if x>>i&x>>j&1:value^=root[mul(1<<i,1<<j)]
        return value
    def lift(x):return [(x>>i&1)+2*(mask(x)>>i&1)for i in range(d)]
    A=np.array([lift(x)for x in range(q)])
    diff=(A[:,None,:]-A[None,:,:])%4
    freq=np.bincount((diff@4**np.arange(d)).ravel(),minlength=q*q)
    expectation=(((np.arange(q*q)[:,None]//(4**np.arange(d)))%2)!=0).any(axis=1).astype(int)
    expectation[0]=q
    assert np.array_equal(freq,expectation)
    Z=np.array(list(product(range(4),repeat=d)))
    low=(Z%2)@2**np.arange(d)
    high=((Z-A[low])%4//2)@2**np.arange(d)
    assert np.all(np.bincount(high)==q)
    a,b=Z[:,::2],Z[:,1::2]
    # Each quotient point has exactly q legal translations (all choices of Z_4).
    return high,np.stack([a,b,(-a-b)%4,0*a],axis=2)
def tags(k,c):
    # Remove c binary coordinates. The first c/2 sites have all their
    # high bits unreported when c is even. Odd c leaves one partial site.
    return np.arange(4**k)>>c

def all_edges(k):
    V=list(product(range(4),repeat=k))
    return V,[(i,j) for i in V for j in V if all(x!=y for x,y in zip(i,j))]

def profile(k):
    codes,Z=section(k)
    q=4**k
    V,edges=all_edges(k)
    # C = E sum over nonconstant frequencies of |r|^2.
    # Count D_{ij} within each high-bit cell by integer arithmetic.
    digits=4**np.arange(k-1,-1,-1)
    dirs=list(product(range(3),repeat=k))
    # The k independent pair matchings (differ only by pair choice & sign).
    # Check ALL actual ordered pairs for the finest cells on the quotient.
    rep=set()
    finest=[]
    for i,j in edges:
        diff=(Z[:,np.arange(k),j]-Z[:,np.arange(k),i])%4
        w=(diff@digits)
        cells=np.bincount(codes*q+w,minlength=q*q).reshape(q,q)
        # Spectrum of the integer counts at nonzero characters from actual rows.
        # All row energies MUST match even with different bank messages.
        sq=(cells*cells).sum(axis=1)
        assert (sq==sq[0]).all() and sq[0]-q==q-2**k
        rep.add(tuple(a^b for a,b in zip(i,j)))
        finest.append(sq[0])
    assert len(rep)==3**k
    records=[]
    # XOR of position labels indexes the three possible mod-two differences
    # up to a common invertible change of coordinates. Use actual coefficients.
    co=[(1,0),(0,1),(1,1),(0,0)]
    vec=np.array(list(product((0,1),repeat=k)))
    for c in range(2*k+1):
        B=tags(k,c)[codes]
        b=q>>c
        tot=0
        for ab in dirs:
            # Fix position 3 as base. dx,dy are exactly the visible coefficients.
            du=(Z[:,np.arange(k),ab]-Z[:,:,3])%4
            num=np.bincount(B*q+du@digits,minlength=b*q).reshape(b,q)
            A=(vec[:,:,None]*np.array([co[j]for j in ab])[None,:,:]).reshape(len(vec),2*k)
            keep=int((A[:,:c]==0).all(axis=1).sum())-1
            s=(num*num).sum(axis=1)
            assert np.all(s==((1<<(2*c))*(q+(2**k)*keep)))
            tot+=int(keep)
        C=Fr(tot*2**k,(3**k)*q)
        if not c%2:assert C==Fr(1,2**(c//2))-Fr(1,2**k)
        records.append(dict(k=k,c=c,public=b,private=int(q*q*(1<<c)),
                            recovered=b*q*q*(1<<c),C=str(C)))
    return dict(k=k,words=q**3,quotient=q*q,ordered=len(edges),cases=records)

def finite(n,k,c):
    assert 1<=k<=n<=2
    name,early=section(k)
    q=4**n
    bank=tags(k,c)[name]
    if n==k:
        Z=early
    else:
        # Last observation is public in full. In the translation quotient,
        # retaining its differences together with the known current letter
        # already specifies the last observation. Distinct occurrences of a
        # late label are handled at every value of the current letter below.
        _,late=section(1)
        Z=np.concatenate([np.repeat(early,16,axis=0),np.tile(late,(len(early),1,1))],axis=1)
        bank=np.repeat(bank*16,16)+np.tile(np.arange(16),len(bank))
    m=q-1
    V,edges=all_edges(n)
    deg=3**n
    b=int(max(bank))+1
    assert np.array_equal(np.bincount(bank),np.full(b,q*q//b))
    D=4**np.arange(n-1,-1,-1)
    flip=np.array([edges.index((j,i)) for i,j in edges])
    inds=np.array(V)
    F=(1j)**((inds@inds[1:].T)%4)
    rows=[]
    for i,j in edges:
        delta=(Z[:,range(n),j]-Z[:,range(n),i])%4
        rows.append(np.bincount(bank*q+delta@D,minlength=b*q).reshape(b,q))
    hist=np.array(rows)
    r0=hist@F
    # Work with Gaussian integer coefficients and use the full Fourier table.
    mod2=(r0.real**2+r0.imag**2).astype('int64')
    assert np.all(mod2==mod2[:,:1])
    vals=np.sort(mod2[:,0].reshape(q,deg,m),axis=1)
    assert np.all(vals==vals[0])
    r=r0/(q*q//b)
    eq(r.mean(axis=1),0)
    eq(r[flip],r.conj())
    eta=np.abs(r[:,0,:])**2
    eq(np.abs(r)**2,np.broadcast_to(eta[:,None,:],r.shape))
    C=eta.sum()/len(edges)
    if c%2==0:
        eq(C,4**(n-k)*(1+2.**(-c//2)-2.**(-k))-1)
    p=1/64;g=16*p*p;mu=1-p
    def lhs(t):
        return ((mu-g)*t/(t*t-g*t-p*p*eta)).mean(axis=0)
    lower=np.full(m,mu)
    upper=np.ones(m)
    for _ in range(58):
        t=(lower+upper)/2
        mask=lhs(t)>1
        lower=np.where(mask,t,lower);upper=np.where(mask,upper,t)
    ev=(lower+upper)/2
    eq(lhs(ev),1)
    U=(mu-g)*(ev+p*r)/(ev**2-g*ev-p*p*eta[:,None,:])
    norm=np.mean(np.abs(U)**2,axis=(0,1))**.5
    U=U/norm
    eq(np.mean(np.abs(U.reshape(q,-1,m))**2,axis=1),1)
    # Direct application on each label separately, preserving the actual
    # conditional distribution of the next label and reversed-edge record.
    def conditional(lab):
        return (hist@F[lab])/(q*q//b)
    mean=U.reshape(q,-1,m).mean(axis=1)
    match=U[flip].mean(axis=1)
    err=0
    gram=np.zeros((q,m,m),complex)
    first=np.repeat(np.arange(q),deg)
    for a in range(q):
        labels=((inds[a]+inds)%4)@D
        raw=U*F[a]
        G=raw.reshape(q,deg*b,m)
        gram+=G.conj().transpose(0,2,1)@G/(q*b*deg)
        s=(conditional(labels)*U[flip])*p
        stay=((mu-g)*mean[first]+g*match)*F[a]
        err=max(err,float(np.max(abs(stay[:,None,:]+s-raw*ev))))
    eq(gram,np.broadcast_to(np.eye(m),gram.shape))
    eq(err,0)
    align=np.sqrt(np.sum(np.mean(abs(U-1)**2,axis=(0,1))))
    rlocal=np.sqrt(np.mean(abs(U-mean[first,None,:])**2))
    eq(rlocal**2,np.mean(1-1/norm**2))
    return dict(n=n,k=k,unreported_high_bits=c,records=q**2*deg*b,
        C=C,active_directions=int((eta.sum(axis=0)>0).sum()),defect=err,
        total=align,projection=rlocal)
def main():
    P=[profile(k)for k in [1,2,3]]
    print('Checked the difference counts and edge spectra for',[p['ordered'] for p in P])
    R=[finite(n,k,c) for n,k in [(1,1),(2,1),(2,2)]for c in range(2*k+1)]
    print('Peak full-chain residual',max(z['defect'] for z in R))
    print(R[-5:])
    dump('design.json',dict(differences=P,records=R))
if __name__=='__main__':main()
