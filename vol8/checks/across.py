"""Two different positive-pair laws. See math/23 and math/24 for proofs.
Test the determinant-sensitive radius using actual JEPA optimal bases,
not just a pair of abstract calibrations. Enumerate finite bank supports.
"""
from itertools import product
from pathlib import Path
import sys
import numpy as np
from scipy.optimize import brentq
from scipy.linalg import null_space,block_diag
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'experiments'))
from population import H,dump,components,centered
if not __debug__:raise RuntimeError("run without -O")
seed=14041
rng=np.random.default_rng(seed)
errors={}

def eq(tag,a,b,tol=1.e-8):
    e=float(np.max(np.abs(np.asarray(a)-np.asarray(b))))
    if not e<tol:raise ArithmeticError((tag,e,a,b))
    errors[tag]=max(errors.get(tag,0),e)

def random_basis(m):
    return np.linalg.qr(rng.normal(size=(m,m)))[0]

def rot(t):
    return np.array([[np.cos(t),-np.sin(t)],[np.sin(t),np.cos(t)]])

def basis(P,beta=.4,strength=1.):
    # Independent uniform labels, half same-object, half coupled classes.
    m=len(P)
    q=m+1
    h=null_space(np.ones((1,q)))*np.sqrt(q)
    anchor=(1+strength*h@P@h.T/m)/q**2
    assert anchor.min()>=-1e-14
    mix=(anchor+1/q**2)/2
    eq('physical cross',h.T@mix@h,P*strength/(2*m))
    D=np.eye(q)*(1-beta)/q
    joint=np.block([[D,beta*mix],[beta*mix.T,D]])/2
    p,T,A=components(joint)
    B,M=centered(A,p,np.repeat([0,1],q))
    eig,U=np.linalg.eigh(M)
    w=beta*strength/(2*m)
    eq('active spectrum',eig,(1-beta)+w*np.repeat([-1,1],m))
    eq('full spectrum',np.linalg.eigvalsh(A),np.sort(np.r_[eig,1,1-2*beta]))
    assert min(eig[-m:])>max(abs(eig[:-m]))
    F=B@U[:,-m:]/np.sqrt(p[:,None])
    eq('positive pair energy',T@F,F*(1-beta+w))
    a,b=h.T@F[:q]/q,h.T@F[q:]/q
    eq('both whitened',[a.T@a,b.T@b],np.eye(m))
    eq('singular bases',a@b.T,P)
    return F@a.T,np.linalg.eigvalsh(A)

def price(k,d,angles):
    # k axes at -1, d axes at +1, all other axes in conjugate pairs.
    m=k+d+2*len(angles)
    H=random_basis(m)
    A0=block_diag(-np.eye(k),np.eye(d),*(rot(x) for x in angles))
    A=H@A0@H.T
    F,s1=basis(np.eye(m))
    G,s2=basis(A.T)
    eq('matched spectra',s1,s2)
    z=np.sin(np.array(angles)/2)**2
    def vals(u):return np.sqrt(np.maximum(0,1-4*u*(1-u)*z))
    if k==1:
        def prime(u):return 2+4*((2*u-1)*z/vals(u)).sum()
        u=0. if prime(0)>=0 else brentq(prime,0,.5,xtol=1e-14)
        neg=np.eye(1)
    else:
        u=.5
        neg=np.zeros((0,0))
        if k%2:neg=block_diag(np.eye(1),rot(2*np.pi/3))
        neg=block_diag(neg,*(rot(np.pi/2)for _ in range((k-len(neg))//2)))
    R0=block_diag(neg,np.eye(d),*(rot(np.angle(u+(1-u)*np.exp(1j*x)))for x in angles))
    R=H@R0@H.T
    eq('orthogonal midpoint',R.T@R,np.eye(m))
    score=d+2*vals(u).sum()+(2*u-1 if k==1 else 0)
    avg=2-2*(d+2*vals(.5).sum())/m
    val=2-2*score/m
    q=m+1
    dist=np.sum((F@R-G).reshape(2,q,m)**2,axis=(1,2))/(q*m)
    eq('achieving maximum',max(dist),val)
    eq('mean nuclear',avg,2-2*np.linalg.svd(F.T@G/(2*q),compute_uv=False).sum()/m)
    # Independent upper bound from singular values, allowing both determinant signs.
    def upper(u,det):
        W=u*np.eye(m)+(1-u)*A
        s=np.linalg.svd(W,compute_uv=False)
        return sum(s)-(2*s[-1] if np.linalg.det(W)*det<0 else 0)
    eq('rotation upper',upper(u,1),score)
    if k: eq('reflection upper',upper(1-u,-1),score)
    else: assert upper(1-u,-1)<=score+1e-10
    for _ in range(16):
        test=random_basis(m)
        for s in [1,-1]:
            test[:,0]*=s
            assert 2-2*min(np.trace(test),np.trace(test.T@A))/m>=val-1e-9
    return dict(dim=m,negative=k,positive=d,angles=angles,weight=u,
                best_mean=avg,best_worst=val,individual=dist)

def opposite():
    z=[]
    for s in [1,.3,.1,.01,.001,1e-5,1e-7]:
        b=.4
        f,e=basis(np.ones((1,1)),b,s)
        g,es=basis(-np.ones((1,1)),b,s)
        eq('weak labels spectrum',e,es)
        costs=[((f*sign-g)**2).reshape(2,2).mean(1) for sign in [1,-1]]
        eq('weak calibration',costs,[[0,4],[4,0]])
        vals=e[1:3]
        eq('opposite correlation gap',vals[1]-vals[0],b*s)
        eq('opposite energy gap',vals[1]**2-vals[0]**2,2*(1-b)*b*s)
        z.append(dict(anchor=s,spectrum=e,optimal_errors=costs,
                      identity_deficit=vals[1]-vals[0],energy_deficit=vals[1]**2-vals[0]**2))
    return z

def bank():
    groups=[3,3,3]
    pack=[]
    for b in [1,2,3]:
        greedy=9
        overlap=9
        for terms in product(range(1,1<<b),repeat=3):
            peak=max(sum(n for n,t in zip(groups,terms) if t&(1<<j))for j in range(b))
            overlap=min(overlap,peak)
            if all(t.bit_count()==1 for t in terms):greedy=min(greedy,peak)
        assert overlap==greedy==[9,6,3][b-1]
        pack.append(dict(public=b,all_supports=(2**b-1)**3,peak=overlap))
    # Three copies of a three-edge path. Nine equiprobable objects.
    tags=np.array([[(i*2+j) for i in range(3)for j in t]for t in ((0,1,1),(1,0,1))])
    prior=np.ones(9)/9
    cells=[np.eye(6)[t]for t in tags]
    legs=[W.T@prior for W in cells]
    cond=[W.T@np.diag(prior)@V/p[:,None] for W,V,p in zip(cells,cells[::-1],legs)]
    L=sum(np.eye(9)-W@np.diag(1/(W.sum(0)))@W.T for W in cells)
    g=np.linalg.eigvalsh(L)[3]
    eq('component gap',g,.5)
    # Test all two-letter channels with probabilities 0, 1/2 or 1 and peak <=5.
    n=0
    best=np.inf
    for p in product([0,.5,1],repeat=9):
        if p.count(0)<4 or p.count(1)<4:continue
        n+=1
        s=0.
        for v in (prior*p,prior*(1-np.array(p))):
            for W,V,C,q in zip(cells,cells[::-1],cond,legs[::-1]):
                R=W.T@np.diag(v)@V
                mass=R.sum(1)
                sel=mass>0
                s+=np.sum(mass[sel,None]*(R[sel]/mass[sel,None]-C[sel])**2/q)
        best=min(s,best)
        assert s>=g*prior.min()**2-1e-10
    return dict(allocations=pack,channels=n,smallest_D=best,lower=g*prior.min()**2)

def object_law(mu,Z,b,xi,anchor):
    n=len(mu)
    L,R=[np.eye(2)[i] for i in Z]
    P,Q=[mu[:,None]*N/(mu@N) for N in (L,R)]
    cross=xi*np.diag(mu)+(1-xi)*P@anchor@Q.T
    stay=[(N*p)@N.T for N,p in [(P,mu@L),(Q,mu@R)]]
    joint=np.block([[(1-b)*stay[0],b*cross],[b*cross.T,(1-b)*stay[1]]])/2
    p,T,A=components(joint)
    eq('anchor marginals',p,np.tile(mu,2)/2)
    V,D=centered(A,p,np.repeat([0,1],n))
    val,U=np.linalg.eigh(D)
    return p,T,val,V@U/np.sqrt(p[:,None])

def three():
    Z=np.array([[0,1,1],[0,1,0]])
    mu=np.ones(3)/3
    pi=np.eye(2)[Z[0]].T@np.diag(mu)@np.eye(2)[Z[1]]
    t=np.sqrt(.75)
    z=[]
    for b in [.12,.4,.8,.95]:
        a=1-b
        for xi in np.r_[0.,1e-5,1e-4,1e-3,.01,np.linspace(.02,1,50)]:
            p,T,val,V=object_law(mu,Z,b,xi,pi)
            assert val[-1]>max(abs(val[:-1]))
            th=.5*np.arctan2(2*b*xi*t,a+b*(1+xi)/2)
            h=H.ravel()
            g=(H[::-1].ravel()-.5*h)/t
            F=V[:,-1]
            eq('three orientation',abs(p*F@g),np.sin(th))
            eq('three white',(F.reshape(2,3)**2).mean(1),1)
            r=abs(p*F@g)
            x=np.linalg.norm(np.sqrt(p)*(T@h-(a+b/2)*h))
            eq('three leakage',x,b*xi*t)
            assert x*x>=(b*xi)**2/12-1e-12
            const=max((max(0.,a+b/2-b*xi))**2/4,a**8/(9*65536))
            assert 4*x*r+r*r>=const*x*x-1e-10
            z.append(dict(beta=b,same=xi,r=r,x=x,constant=const))
    return z

def cancel():
    c=.75
    t=np.sqrt(1-c*c)
    mu=np.array([1+c,1-c,1-c,1+c])/4
    b,xi=.8,.5
    pi=np.array([[1,3],[3,1]])/8
    Z=np.array([[0,0,1,1],[0,1,0,1]])
    p,T,w,V=object_law(mu,Z,b,xi,pi)
    h=(1.-2*Z).ravel()
    g=((1.-2*Z)[::-1].ravel()-c*h)/t
    J=np.repeat([1,-1],4)
    B=np.array([h,g,h*J,g*J]).T
    K=(B.T*p)@T@B
    eq('cancellation matrix',K,block_diag([[.3,t*.4],[t*.4,-.3]],[[.1,-t*.4],[-t*.4,.3]]))
    eq('zero derivative',T@T@h,.16*h)
    eq('reversed top',w[-1],.2+np.sqrt(.08))
    eq('reversed whitened',(V[:,-1].reshape(2,4)**2)@mu,1.)
    z=[]
    for s in [0.,1e-5,.01,.02]:
        f=h*np.cos(s)+g*np.sin(s)
        vals,idx=np.unique(f,return_inverse=True)
        O=np.eye(len(vals))[idx]
        y=T@f
        expl=np.sum((O.T@(p*y))**2/(p@O))
        eq('lookup attained',expl,.09 if s==0 else .16)
        z.append(dict(angle=s,upper=(p*y)@y,actual=expl))
    assert w[-1]**2>.16+.2*(.4*t)**2/8
    return dict(matrix=K,spectrum=w,energy=w[-1]**2,values=z)

def main():
    cases=[(1,0,[]),(1,1,[]),(1,0,[2.4]),(1,0,[1.2]),
           (3,0,[]),(3,1,[1.3]),(0,0,[.7]),(0,1,[]),(2,1,[])]
    for k in range(5):
        for d in range(2):
            for n in [1,2,3,5]:
                cases.append((k,d,rng.uniform(.1,np.pi-.05,n).tolist()))
    out=dict(seed=seed,polar=[price(*case)for case in cases],weak=opposite(),bank=bank(),
             mix=three(),cancel=cancel(),max_abs=errors)
    dump('across.json',out)
    print('polar',len(cases),'mix',len(out['mix']),'worst',max(errors.values()),'bank',out['bank'])
    print(out['polar'][2],out['cancel'])

if __name__=='__main__':main()
