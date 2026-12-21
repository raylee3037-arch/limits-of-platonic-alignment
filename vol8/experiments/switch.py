"""Three objects. Evaluate the actual paired law, a certified balanced
Rayleigh bound and independent optimization in the two white circles."""
from math import sqrt
import numpy as np
from scipy.optimize import minimize,brentq
from scipy.linalg import block_diag
from population import H,eq,lift_channel,centered,dump

c=.5;t=np.sqrt(.75)
G=(H[::-1]-c*H)/t
eq((H*G).mean(1),0);eq((G*G).mean(1),1)

def delta(r,beta):
    return .5*np.arctan2(2*beta*t*r,1-beta+beta*c*(1+r*r))
def matched(r,beta):
    return 2*(1-r*r)*np.sin(delta(r,beta))**2

def preserve(i,r):
    X=np.zeros((3,3));X[i,0]=1
    for k in range(3):
        if k==i:continue
        X[k,1:]=(1+r*np.sign(G[i,k])*np.array([1,-1]))/2
    return X

def features(Y):
    m=Y.sum(0)
    return np.column_stack(((Y.T@H[0])/m,(Y.T@H[1])/m))

def at_cue(i,Y):
    assert Y.shape[0]==3
    m=Y.sum(0)
    assert min(m)>0
    h=Y.T@H[i]/m
    # Give the current class for free to a *comparison* future predictor.
    YY=Y.copy();YY[i]=0
    s=sqrt(max(0,np.sum((YY.T@G[i])**2/np.maximum(YY.sum(0),1e-100))/3))
    Z=np.array(H[1-i]==H[1-i,1-i],int)
    error=np.sum(np.min(Y.T@np.eye(2)[Z],axis=1))/3
    return h,s,error

def pair(beta,L,R):
    Y=block_diag(L,R)
    p,T,A=lift_channel(beta,Y)
    I=np.repeat([0,1],[L.shape[1],R.shape[1]])
    m0=L.shape[1]-1
    B,M=centered(A,p,I)
    eq(A@B,B@M)
    return Y,p,T,A,I,m0,B,M

def value(v,pr,p):
    # Maximal explained energy of one shared lookup table at actual equal values.
    # Exact IEEE equality is only an audit of the final numerical candidate.
    _,inv=np.unique(v,return_inverse=True)
    wt=np.bincount(inv,weights=p)
    s=np.bincount(inv,weights=p*pr)
    return (s*s/wt).sum()

def angle(x):
    return np.arccos(np.clip(abs(x),0,1))

def metrics(F,Y,p,T,I):
    # Same-object independent deployments and both possible fixed signs.
    e=Y@F
    R=e.reshape(2,3)
    q=(R*H).mean(1)
    acc=(R**2).mean(1)
    eq([2*np.sum(p[I==i]*F[I==i]**2)for i in (0,1)],[1,1])
    eq(R.mean(1),0)
    replica=max(2-2*acc)
    # Independent double read, no conditional-expectation shortcut.
    check=[]
    for i in (0,1):
        Y0=Y[i*3:i*3+3]
        D=Y0.T@Y0/3
        check.append(np.sum(D*(F[:,None]-F[None,:])**2))
    eq(replica,max(check))
    P=T@F
    v=(p*F)@P
    energy=p@P**2
    nonlinear=value(F,P,p)
    assert nonlinear-1e-10<=energy and nonlinear+1e-10>=v*v
    return dict(worst=angle(q).max(),corr=q,replica=replica,raw=v,linear=v*v,energy=energy,lookup=nonlinear)

def dual(M,d1):
    # max f' M f, ||f1||=||f2||=1/sqrt(2)
    n=len(M);J=np.diag(np.where(np.arange(n)<d1,1.,-1.))
    lo=-2.;hi=2.
    for _ in range(55):
        d=(lo+hi)/2
        w,B=np.linalg.eigh(M+d*J)
        r=B[:,-1]
        if r@J@r<0:lo=d
        else:hi=d
    # At a tie search the two extreme J-directions in the maximizing space.
    k=(w[-1]-w<2e-11)
    if k.sum()>1:
        Q=B[:,k];s,A=np.linalg.eigh(Q.T@J@Q)
        if s[0]<0<s[-1]:
            r=Q@(np.sqrt(s[-1])*A[:,0]+np.sqrt(-s[0])*A[:,-1])
        elif abs(s[0])<abs(s[-1]):r=Q@A[:,0]
        else:r=Q@A[:,-1]
    r=r.copy()
    r[:d1]/=np.sqrt(2)*np.linalg.norm(r[:d1])
    r[d1:]/=np.sqrt(2)*np.linalg.norm(r[d1:])
    gap=w[-1]-r@M@r
    assert -1e-10<gap<1e-9,(gap,w,r)
    return w[-1],r,gap

def symmetric():
    out=[]
    for beta in (.05,.2,.5,.8,.95):
        for r in np.linspace(0,1,101):
            L,R=(preserve(i,r) for i in (0,1))
            Y,p,T,A,I,m0,B,M=pair(beta,L,R)
            h=Y.T@H.ravel()/(6*p)
            d=(Y.T@G.ravel())/(6*p)
            a=delta(r,beta)
            F=np.cos(a)*h+np.sin(a)*d/(r if r else 1.)
            z=metrics(F,Y,p,T,I)
            E,V=np.linalg.eigh(M)
            assert E[-1]>abs(E[0])and E[-1]>E[-2]
            eq(abs((np.sqrt(p)*F)@B@V[:,-1]),1)
            eq([z['raw'],z['linear'],z['energy'],z['lookup']],[E[-1],*[E[-1]**2]*3])
            eq(z['worst'],a,5e-8)
            eq(z['replica'],matched(r,beta));eq(T@F,E[-1]*F)
            tests=[at_cue(i,v) for i,v in enumerate([L,R])]
            for _,s,e in tests:eq([s,e],[r,(1-r)/3])
            out.append(dict(beta=beta,r=r,spectrum=E,delta=a,error=(1-r)/3,**z))
    return out

def random_channel(i,preserve_now,rng):
    count=int(rng.integers(3,7))
    X=rng.dirichlet(np.full(count,rng.uniform(.1,2.)),size=3)
    if preserve_now:
        X[i,:]=0;X[:,0]=0;X[i,0]=1
        X=X/X.sum(1,keepdims=True)
    return X

def stress():
    rng=np.random.default_rng(14031)
    tests=[]
    for b in (True,False):
        for trial in range(640):
            beta=rng.uniform(.01,.99)
            if b:L,R=[random_channel(i,True,rng)for i in (0,1)]
            else:
                # Also test tiny corruption of otherwise legible active labels.
                a=10**rng.uniform(-5,0)
                L,R=[(1-a)*preserve(i,rng.uniform(.005,1))+a*rng.dirichlet([1]*3,size=3)
                     if trial%2 else random_channel(i,False,rng) for i in (0,1)]
            e=[at_cue(i,x)for i,x in enumerate([L,R])]
            s=max(z[1] for z in e);z=max(0,1-3*max(z[2]for z in e))
            assert s>=z-1e-13
            Y,p,T,A,I,m0,B,M=pair(beta,L,R)
            h=dual(M,m0);j=dual(-M,m0);k=dual(M@M,m0)
            case=dict(legible=b,n=trial,beta=beta,L=L,R=R,augmented_s=s,z=z,
                      error=[w[2] for w in e],goal=delta(z,beta),stronger=delta(s,beta))
            for name,(top,f,gap) in zip(('raw','linear','energy'),(h,max((h,j),key=lambda x:x[0]),k),strict=True):
                F=B@f/np.sqrt(p)
                v=metrics(F,Y,p,T,I)
                eq(v[name],top*(top if name=='linear'else 1),2e-9)
                if b or name!='energy':
                    assert v['worst']>=delta(s,beta)-2e-7,(case,name,v)
                case[name]=dict(top=top,gap=gap,**v)
            tests.append(case)
    return tests

def fit_angles():
    rng=np.random.default_rng(14032)
    out=[]
    for beta in (.2,.5,.8):
        for r in (0,.22,.78,1):
            L,R=(preserve(i,r)for i in (0,1))
            Y,p,T,A,I,m0,B,M=pair(beta,L,R)
            eig=np.linalg.eigvalsh(M)
            for name in ('raw','linear','energy'):
                M0=M@M if name=='energy'else M
                target=eig[-1] if name=='raw'else eig[-1]**2
                def basis(u):
                    return np.array([np.cos(u),np.sin(u)]).T.ravel()/np.sqrt(2)
                def obj(u):
                    v=basis(u);q=M0@v
                    z=q@v
                    g=(2*q*basis(u+np.pi/2)).reshape(2,2).sum(1)
                    return (-z,-g)if name!='linear'else(-z*z,-2*z*g)
                u=np.array([.32,-1.3])
                eq(obj(u)[1],[(obj(u+e)[0]-obj(u-e)[0])*5e5 for e in np.eye(2)*1e-6],1e-8)
                for seed in range(24):
                    init=rng.uniform(-np.pi,np.pi,size=2)
                    ans=minimize(obj,init,jac=True,method='BFGS',options=dict(maxiter=500,gtol=1e-10))
                    F=B@basis(ans.x)/np.sqrt(p)
                    z=metrics(F,Y,p,T,I)
                    eq(z[name],-ans.fun)
                    dev=target+ans.fun
                    assert dev>=-1e-10
                    out.append(dict(beta=beta,r=r,head=name,index=seed,start=init,finish=ans.x,
                          scipy_status=ans.status,steps=ans.nit,gradient=np.linalg.norm(ans.jac),
                          optimum=target,deficit=dev,hit=dev<=1e-8,**z))
    return out

def jump():
    out=[]
    for b in (.2,.5,.8):
        for lower in (.15,.4,.6,.8):
            crit=matched(lower,b)
            for frac in (0,.25,.5,.75,.99,.999999,1.,1.01):
                tau=frac*crit
                if tau>=crit:r=lower
                else:r=brentq(lambda v:matched(v,b)-tau,lower,1)
                out.append(dict(beta=b,z=lower,fraction=frac,critical=crit,tau=tau,
                                reliability=r,best=delta(r,b)))
    return out

def main():
    S=symmetric();J=jump();print('Symmetric, joint frontier:',len(S),len(J),flush=True)
    T=stress();R=fit_angles()
    dump('symmetric.json',S);dump('jump.json',J);dump('asymmetric.json',T);dump('fit3.json',R)
    print('Worst dual gap',max(t[k]['gap']for t in T for k in ('raw','linear','energy')))
    for k in ('raw','linear','energy'):
        print(k)
        for b in (True,False):
            a=[v[k]['worst']-v['stronger'] for v in T if v['legible']==b]
            d=[v[k]['worst']-v['goal'] for v in T if v['legible']==b]
            print(b,len(a),min(a),min(d),sum(x< -1e-7 for x in d))
        sub=[r for r in R if r['head']==k]
        print('fits',len(sub),sum(r['hit'] for r in sub),'max deficit',max(r['deficit']for r in sub))
if __name__=='__main__':main()
