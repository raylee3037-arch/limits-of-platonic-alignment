"""Raw-table construction and independent phase checks at the critical error."""
import numpy as np
from itertools import product
from prices import laws
from temporal import close, white, moments

t=2/(1+np.sqrt(2))
s=1-t/2
eps=np.sqrt((.5+np.sqrt(2))/3)

def price(g):return g*g*(1+(1+np.sqrt(2))/(4-2*g*g))

def leverage(v,w):
    # v,w are orthogonal matrices giving columns in the cue and output bases.
    return w[0]**2*(1-v[1]**2)+.5*(v[0]*w[1]+v[1]*w[2])**2

def physical(gamma,delta):
    g=4*gamma
    z=price(g)
    assert z<=1
    show=min(delta,z)
    keep=z-show
    u,v,B,A,(_,R)=laws()
    cells={}
    # Four additional independent public tag states. No private tag.
    tags=np.array(list(product([1.,-1.],repeat=2)))
    for i in range(4):
        for flag,prob in enumerate((show,keep,1-z)):
            if prob==0:continue
            for j in range(4):
                key=(int(u[i]),j,flag,int(v[i]) if flag==0 else 0,
                     int(v[i]) if flag==1 else 0)
                cells.setdefault(key,np.zeros(4))[i]=prob/4
    K=np.array(list(cells.values())).T
    close(K.sum(1),1)
    p=K.mean(0)
    ids=np.unique([c[:-1] for c in cells],axis=0,return_inverse=True)[1].ravel()
    pub=np.eye(ids.max()+1)[ids]
    py=p@pub
    H=-p@np.log2(p)+py@np.log2(py)
    close(H,keep)
    peak=int(pub.sum(0).max())
    assert peak==(2 if keep>0 else 1)
    leak=py@(((K@pub).T@v/(4*py))**2)
    close(leak,show)
    mean=K.T@A/(4*p[:,None])
    G=mean.T@(mean*p[:,None])
    close(G,np.diag([z,1,z]))
    X=g*np.array([[0,-np.sqrt(t)/(2*s),1],[0,np.sqrt(1-t)/s,0],[1/np.sqrt(t),0,0]])
    coeff=np.linalg.solve(G,X)
    E=np.eye(3)-X.T@coeff
    eig,vec=np.linalg.eigh(E)
    close(eig[0],0)
    assert eig[1]>0
    tag=tags[np.array(list(cells))[:,1]]
    null=np.column_stack([tag[:,0],tag[:,1],tag[:,0]*tag[:,1]])
    F=mean@coeff+null@((vec*np.sqrt(np.maximum(eig,0)))@vec.T)
    white(p,F)
    close(mean.T@(p[:,None]*F),X)
    cue=np.eye(3)[:,[2,0,1]]
    future=np.array([[np.sqrt(t),np.sqrt(1-t),0],[np.sqrt(1-t),-np.sqrt(t),0],[0,0,1]])
    close(leverage(cue,future),[t,s,.5])
    out=np.einsum('am,abc->mbc',K,R)
    Z=moments(out,[F,B@cue,A@future])
    i=np.arange(3)
    close(Z[i,i,i],gamma)
    normed=Z/Z[i,i,i][:,None,None]
    close(np.sum(normed**2,axis=(1,2)),[1/t,1/s,2])
    normed[i,i,i]=0
    cross=float(np.linalg.norm(normed)/np.sqrt(3))
    close(cross,eps)
    # Lowering energy at fixed witness must make the principal minor negative.
    lower=G.copy()
    lower[0,0]-=min(z/2,.001)
    assert np.linalg.det((lower-X@X.T)[:2,:2])<0
    return dict(gamma=gamma,delta=delta,energy=z,bits=float(H),peak=peak,
                measured=np.diagonal(np.diagonal(Z,axis1=1,axis2=2)).tolist(),
                epsilon=cross, event_mse=1-gamma**2)

def independent():
    rng=np.random.default_rng(15006)
    n=2048
    v=np.linalg.qr(rng.normal(size=(n,3,3)))[0].transpose(1,2,0)
    w=np.linalg.qr(rng.normal(size=(n,3,3)))[0].transpose(1,2,0)
    a=leverage(v,w)
    # A separate least norm solve in each row for arbitrary cue and future frames.
    L=np.zeros((9,3));L[1,0]=L[5,0]=L[0,1]=L[6,2]=1.
    P=L@np.linalg.inv(L.T@L)@L.T
    o=np.einsum('ijk,ljk->iljk',v,w).reshape(9,3,n)
    direct=(P@o.reshape(9,-1)).reshape(9,3,n)
    close(np.sum(direct*direct,axis=0),a)
    p=np.array([1/t,1/s,2])
    order=np.argsort(-(w[0]**2),axis=0)
    values=np.take_along_axis(a,order,axis=0)
    assert np.all((p*p)@values<=p.sum()+1e-10)
    optimum=np.sqrt(np.maximum((1/a).mean(0)-1,0))
    assert min(optimum)>=eps-1e-12
    return dict(random_pairs=n,best_sample=float(min(optimum)))

def min_energy(X):
    """Analytic minimum energy of the residual sign for fixed effective X."""
    anchor=X[1]
    W=np.array([[1.,0.,1.],[1.,0.,-1.]])/np.sqrt(2)
    L=W@X
    d=1-anchor@anchor
    m=L@anchor
    if d<0 or (d==0 and np.max(abs(m))>1e-12):return None
    H=L@L.T
    if d>0:H+=np.outer(m,m)/d
    f=abs(H[0,1])
    caps=1-np.diag(H)
    if min(caps)<0 or caps.prod()+1e-14<f*f:return None
    u=np.clip(f,f*f/caps[1],caps[0]) if f>1e-12 else 0
    v=f*f/u if u else 0
    return np.diag(H)+[u,v]

def memory():
    rng=np.random.default_rng(15007)
    Q=np.array([[1.,0.,1.],[0.,np.sqrt(2),0.],[1.,0.,-1.]])/np.sqrt(2)
    def gram(z):return Q.T@np.diag([z[0],1,z[1]])@Q
    # Feasible matrices are generated with random asymmetric disclosures.
    # Compare the analytic minimum to the boundary of the original PSD test
    # in the two available sign-conditioned energy variables.
    asymmetric=0
    data=[(np.diag([.4,1,.9]),np.ones(2)),(np.zeros((3,1)),np.zeros(2))]
    for _ in range(256):
        z=rng.random(2)
        F=rng.normal(size=(3,int(rng.integers(1,4))))
        F*=rng.uniform(.45,1)/np.linalg.norm(F,ord=2)
        X=Q.T@np.diag([np.sqrt(z[0]),1,np.sqrt(z[1])])@F
        data.append((X,z))
    for X,z in data:
        v=min_energy(X)
        assert v is not None and v.mean()<=z.mean()+1e-11
        assert np.linalg.eigvalsh(gram(v)-X@X.T)[0]>=-1e-10
        asymmetric+=int(abs(v[0]-v[1])>1e-6)
        for val in (max(v.mean()-.001,0),v.mean()):
            x=np.linspace(max(0,2*val-1),min(1,2*val),301)
            grid=np.array([x,2*val-x]).T
            matrices=gram([0,0])[None,:,:]+grid[:,0,None,None]*np.outer(Q[0],Q[0])+grid[:,1,None,None]*np.outer(Q[2],Q[2])
            largest=float(np.max(np.linalg.eigvalsh(matrices-X@X.T)[:,0]))
            if val<v.mean()-1e-9:assert largest < -1e-10
            else:assert largest>=-1/300-1e-8
    assert min_energy(np.array([[.4],[1],[.2]])) is None
    assert min_energy(np.diag([1.1,.8,.1])) is None
    return dict(feasible=len(data),asymmetric=asymmetric,rejected=2)

def run():
    return dict(critical=eps,witnesses=[physical(g,d) for g,d in
        ((.05,0),(.125,0),(.125,.125),(.125,.5),(.18,0),(.18,.4))],
        stress=independent(),memory=memory())
if __name__=='__main__':print(run())
