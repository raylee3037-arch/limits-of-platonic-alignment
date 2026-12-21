"""The two-state write made before the request. See math/26.
Start with six object/request atoms. Construct recorded population pairs.
No simulation of training data or artificial observation noise.
"""
from pathlib import Path
import sys,math
from itertools import product
import numpy as np
from scipy.optimize import brentq
from scipy.linalg import block_diag
from scipy.special import xlogy
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'experiments'))
from population import H, components, centered, dump
if not __debug__:raise RuntimeError("Run without -O")
rt=np.sqrt(.75)
G=(H[::-1]-.5*H)/rt
classes=[np.equal.outer(h,h).astype(float) for h in H]
C=[m/m.sum(1) for m in classes]
diagnostics={}
def eq(tag,a,b,tol=1e-10):
    err=float(np.max(np.abs(np.asarray(a)-np.asarray(b))))
    if not err<tol:raise ArithmeticError((tag,a,b,err))
    diagnostics[tag]=max(err,diagnostics.get(tag,0))

def d(r,b,k):
    return .5*np.arctan2(b*k*np.sqrt(3)*r,1-b+b*.5*(1+k*r*r))
def A(r,b,k):
    return 2*(1-r*r)*np.sin(d(r,b,k))**2
def inv(phi,b,k):
    t=np.tan(2*phi)
    return (2-b)*t/(np.sqrt(3)*b*k+np.sqrt(max(0,3*b*b*k*k-b*k*(2-b)*t*t)))
def h(x):
    return -(xlogy(x,x)+xlogy(1-x,1-x))/np.log(2.)
def ent(M):
    return float(-xlogy(M,M).sum()/np.log(2))
def g(x):
    return h(x)/x if x<=.5 else 4*(1-x)

def symmetric(x):
    """Symmetric strengths using no more than three bank symbols."""
    w=(1-x)/(1+x)
    return np.array([[1,0,0],[0,1,0],[w,w,max(0,1-2*w)]])
def exposure(x,y):
    a,b=(1-y)/(1+y),(1-x)/(1+x)
    assert a+b<=1+1e-13
    return np.array([[1,0,0],[0,1,0],[a,b,max(0,1-a-b)]])
def entropy_design(x):
    p=min(x,.5)
    m=1/(6*x) if x<=.5 else 2*(1-x)/3
    w=3*m
    a=w*(1-p);r=w*p
    return np.array([[a,0,1-a,0,0],[0,a,0,1-a,0],[r,r,0,0,1-2*r]])
def clean(B):
    B=B*(B>1e-14)
    return B[:,B.sum(0)>1e-14]

def records(B):
    """Both records include the (current) binary class and the public symbol."""
    B=clean(B)
    eq("object normalization",B.sum(1),1)
    assert (B>0).sum(0).max()<=2
    Y=[]
    for i in range(2):
        mask=classes[i][i][:,None]
        Y.append(clean(np.hstack([B*mask,B*(1-mask)])))
    q=[m.mean(0) for m in Y]
    a=[Y[i].T@H[i]/(3*q[i]) for i in range(2)]
    u=[Y[i].T@G[i]/(3*q[i]) for i in range(2)]
    x=np.array([q[i]@u[i]**2 for i in range(2)])
    r=B[2]/B.sum(0)
    eq("two-state identity",x.sum(),2/3+6*(B.mean(0)@(r-1/3)**2))
    assert x.sum()+3*x.prod()>=1-1e-11
    for i in range(2):
        eq("active class",Y[i]@a[i],H[i])
        eq("mean projection",Y[i]@u[i],x[i]*G[i])
    z=3*(B.mean(0)@(r*r))
    eq("mean leakage under rat",z,x.mean())
    conditional=[ent(y/3)-ent(y.mean(0)) for y in [B]+Y]
    assert conditional[0]>=sum(conditional[1:])-1e-12
    assert sum(conditional[1:])>=g(min(x.mean(),1.))/3-1e-12
    fs=[np.column_stack([a[i],u[i]/np.sqrt(x[i])]) if x[i]>1e-12 else a[i][:,None] for i in range(2)]
    return Y,x,fs,conditional
def pair(b,k):
    X=k*np.eye(3)+(1-k)*C[0]@C[1]
    return np.block([[(1-b)*C[0],b*X],[b*X.T,(1-b)*C[1]]])/6
def raw(rec,b,k):
    Y,x,fs,conditional=rec
    W=block_diag(*Y)
    p,T,Z=components(W.T@pair(b,k)@W)
    U=block_diag(*fs)
    P=np.sqrt(2*p[:,None])*U
    eq("white columns",P.T@P,np.eye(P.shape[1]))
    M=P.T@Z@P
    r,s=np.sqrt(x)
    D=np.diag([1-b,0.])
    K=b*np.array([[.5,k*rt*s],[k*rt*r,-k*.5*r*s]])
    sel=[0] + ([1] if x[0]>1e-12 else []) + [2]+([3] if x[1]>1e-12 else [])
    eq("class residual operator",M,np.block([[D,K],[K.T,D]])[np.ix_(sel,sel)])
    _,U0=centered(Z,p,np.repeat([0,1],[v.shape[1] for v in Y]))
    eig=np.linalg.eigvalsh(U0)
    eq("all other directions zero",np.sort(np.r_[np.linalg.eigvalsh(M),np.zeros(len(eig)-len(sel))]),eig)
    return p,T,U,M,eig
def symmetric_case(rec,b,k):
    p,T,U,M,eig=raw(rec,b,k)
    Y,x,fs,conditional=rec
    r=math.sqrt(x[0]);phi=d(r,b,k)
    v=np.array([np.cos(phi),np.sin(phi)])
    f=U@np.r_[v,v]
    eq("root frame variance",p@f**2,1)
    assert min(eig[-1]-eig[-2],eig[-1]+eig[0])>0
    eq("all scores at top",T@f,eig[-1]*f)
    for i in range(2):
        w=fs[i]@v
        eq("current angle",H[i]@Y[i]@w/3,np.cos(phi))
        law=Y[i].T@Y[i]/3
        eq("independent repeat",np.sum(law*np.subtract.outer(w,w)**2),A(r,b,k))
        eq("same coin",np.sum(np.diag(law.sum(0))*np.subtract.outer(w,w)**2),0.)

def optimum(M):
    """Local whitening by the two-block eigenvalue dual.
    Equality at the balanced eigenvector certifies the quadratic optimum."""
    L=np.diag([1.,1.,-1.,-1.])
    def ev(t):return np.linalg.eigh(M+t*L)
    def test(t):
        v=ev(t)[1][:,-1]
        return v@L@v
    t=brentq(test,-2,2,xtol=1e-15,rtol=1e-15)
    w,v=ev(t)
    z=v[:,-1].reshape((2,2))
    z=z/np.linalg.norm(z,axis=1)[:,None]
    eq("balanced dual",z.ravel()@M@z.ravel()/2,w[-1])
    return z*np.sign(z[0,0])
def study(rec,b,k):
    p,T,U,M,eig=raw(rec,b,k)
    Y,x,fs,conditional=rec
    order=np.argsort(-x)
    z=np.sqrt(x[order])
    a=2*(1-b)/b
    R,S=np.sqrt(3)*k*np.array([z.sum(),z[0]-z[1]])
    u,v=1+k*z.prod(),1-k*z.prod()
    out=[]
    for head,N in enumerate([M,M@M]):
        Z=optimum(N)
        angle=np.arccos(np.minimum(1.,abs(Z[:,0])))
        if max(angle)>d(1.,b,k)+1.e-11:continue
        if not head:
            if np.linalg.eigvalsh(M)[0] < -(Z.ravel()@M@Z.ravel()/2)-1e-11:
                negative=optimum(-M)
                assert negative.ravel()@(-M)@negative.ravel()<=Z.ravel()@M@Z.ravel()+1e-10
        assert np.all(Z>=-1e-11)
        P=angle.sum();Q=angle[order[0]]-angle[order[1]]
        L=a*a+u*v
        assert Q>=-1e-10
        for A0,B,r,s,m,n in [(P,Q,R,S,u,v),(Q,P,S,R,v,u)]:
            c=np.cos(B);w=np.sin(B)
            stat=(r/(m+a*c) if head==0 else r*(n*c+a+s*w)/(L*c+2*a+m*s*w))
            eq("sum difference equations",np.tan(A0),stat)
        assert max(angle)+1e-10>=d(z[0],b,k)
        assert np.mean(np.sin(angle)**2)+1e-11>=np.sin(d(np.sqrt(x.mean()),b,k))**2
        f=U@Z.ravel()
        if head:
            dist=abs(np.subtract.outer(f,f))
            # Different public symbols can yield the same posterior, scalar
            # and prediction. Check the actual conditional prediction on
            # scalar level sets, including the collisions.
            same=dist<1.e-11
            eq("numerical partition",same,(np.max(np.abs(U[:,None,:]-U[None,:,:]),axis=-1)<1.e-11).astype(float))
            pred=(same@(p*(T@f)))/(same@p)
            eq("nonlinear conditioned lookup",pred,T@f)
            eq("nonlinear direct energy",p@(pred**2),Z.ravel()@N@Z.ravel()/2)
        out.append((head,max(angle),[Y[i]@fs[i]@Z[i] for i in range(2)]))
    return out

def main():
    rng=np.random.default_rng(14061)
    pars=[(.2,.7),(.4,1.),(.5,1.),(.64,.59),(.76,1.),(.91,.5),(.99,1.)]
    counts=dict(arbitrary=0,sharp=0,raw_asymmetric=0,identity=0,fitted=0,pairs=0,opposite=0,mixed=0)
    for _ in range(800):
        n=int(rng.integers(2,21))
        gone=rng.integers(0,3,n)
        if gone.min()==gone.max():gone[0]=(gone[0]+1)%3
        B=rng.uniform(.02,1,(3,n))
        B[gone,np.arange(n)]=0
        B=B/B.sum(1)[:,None]
        records(B)
        counts['arbitrary']+=1
    for x in np.r_[np.linspace(1/3,1,51),.5]:
        a=records(entropy_design(x))
        eq("optimal conditional entropy",a[3],np.array([1, .5,.5])*g(x)/3)
        for law in [a,records(symmetric(x))]:
            eq("prescribed strength",law[1],x)
            for b,k in pars:
                symmetric_case(law,b,k)
                counts['sharp']+=1
    for b,k in pars:
        eligible=[]
        lo=A(1/np.sqrt(3),b,k)
        for n in range(180):
            x=rng.uniform(.34,.999)
            y=rng.uniform((1-x)/(1+3*x),x)
            if n%2:x,y=y,x
            rec=records(exposure(x,y))
            eq("asymmetric feasibility",rec[1],[x,y])
            counts["raw_asymmetric"]+=1
            for head,theta,means in study(rec,b,k):
                counts[['identity','fitted'][head]]+=1
                eligible.append((head,theta,np.array(means),x>y))
        for head,t,m,side in eligible:
            for head2,q,n,side2 in eligible:
                counts["pairs"]+=1
                counts["mixed"]+=int(head!=head2)
                counts["opposite"]+=int(side!=side2)
                costs=2-2*abs((m*n).sum(1)/3)
                r=inv(max(t,q),b,k)
                assert r>=1/np.sqrt(3)-1e-10
                assert costs.max()>=min(A(r,b,k),lo)-1.e-10
    split=1/np.sqrt(3)
    ts=A(split,.5,1.)
    nxt=brentq(lambda r:A(r,.5,1.)-ts,.6,1.)
    u=brentq(lambda q:1+30*q*q-224*q**3-1407*q**4,0,1/3)
    dump('prewrite.json',dict(seed=14061,params=pars,counts=counts,errors=diagnostics,
        threshold=ts,critical_u=u,critical_beta=6*u/(1+3*u),
        threshold_limit_x=nxt**2,
        angles_deg=[np.rad2deg(d(r,.5,1.)) for r in [split,nxt,1.]],
        half_split_entropy=[h(1/3),h(1/3)/2]))
    print(counts,ts,u,max(diagnostics.values()))
if __name__=='__main__':main()
