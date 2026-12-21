"""Small deterministic checks of the numbers in Sections 4-9. Requires NumPy."""
import math
import os
for key in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[key] = "1"
import numpy as np

def check(a,b):
    np.testing.assert_allclose(a,b,atol=2e-11,rtol=2e-11)

def contrast(p):
    """Rows indexed by states. Reflect the unit vector sqrt(p) onto the last axis."""
    v=np.sqrt(p)
    v[-1]-=1
    h=(np.eye(len(p))-2*np.outer(v,v)/(v@v))[:,:-1]/np.sqrt(p[:,None])
    check(p@h,0)
    check(h.T @ (p[:,None]*h),np.eye(len(p)-1))
    return h

def grams(t):
    return [x@x.T for i in range(3) for x in (np.moveaxis(t,i,0).reshape(len(t),-1),)]

def latin(d):
    s=np.zeros((1,1))
    while len(s)<d:
        i=np.eye(len(s))
        s=np.block([[s,s+i],[s-i,-s]])
    eye=np.eye(d)
    j,k=np.indices((d,d))
    labels=(j+k)%d
    h=contrast(np.full(d,1/d))
    dist2=((h[:,None,:]-h[None,:,:])**2).sum(2)
    print("Disjoint views: replacement, smallest channel singular value, MSE per feature")
    for e in (0.,1e-6,.1,1.):
        u=math.sqrt(1-e+e/d)*eye+math.sqrt(e/d)*s
        check(u.T@u,eye)
        t=u[:,labels]
        p=t**2/d**2
        for a,g in enumerate(grams(t)):
            check(g,d*eye)
            check(p.sum(a),1/d**2)
        ch=t.reshape(d,-1)**2/math.sqrt(d)
        check(ch@ch.T,(1-e)**2*eye+(1-(1-e)**2)/d)
        ker=math.sqrt(1-e)*eye+(1-math.sqrt(1-e))/d
        check((ker.T@ker)[:,labels]/d**2,p)
        err=(p*dist2[:,labels]).sum()/(d-1)
        check(err,2*e)
        print(f"{e:.7f}  {math.sqrt(max(0,np.linalg.eigvalsh(ch@ch.T)[0])):.7f}  {err:.7f}")
    logq=math.log1p(-1e-6*(d-1)/d)
    print("No violation in 10,000 draws at 1 ppm:",math.exp(10000*logq))
    print("Draws needed for 95% chance of seeing a violation:",math.ceil(math.log(.05)/logq))

def context(d):
    b4=np.array([[1,1,1,1],[1,1,-1,-1],[1,-1,1,-1],[1,-1,-1,1]],float)
    b=c=np.ones((1,1))
    while len(b)<d:
        b=np.kron(b,b4)
        c=np.kron(c,b4*[1,1,1,-1])
    w=np.full(d,math.sqrt(2.))
    w[0]=math.sqrt(d-1)
    t=w[:,None,None]*b.T[:,:,None]*c.T[:,None,:]
    v=b.T[:,:,None]+c.T[:,None,:]
    v[0]=b@c.T-1
    check(grams(t),grams(v))
    pt,pv=[z**2/(z**2).sum() for z in (t,v)]
    for a in range(3):
        check(pt.sum(a),pv.sum(a))
    h=contrast(pt.sum((1,2)))
    sign=1.-2*(np.arange(d)%2)
    left=np.concatenate([np.broadcast_to(h[:,None,:],(d,d,d-1)),h[:,None,:]*sign[None,:,None]],2)
    code=lambda m: np.maximum(0,2*np.arange(d)[:,None]-1+(m.T<0))
    j,k=code(b),code(c)
    mass=np.bincount(j.ravel(),weights=pv.sum(2).ravel())
    base=contrast(mass)
    for tag,p,x,y,target in [('T',pt,left,left,2*(d-1)),('V',pv,base[j],base[k],0)]:
        for vec,weights in ((x,p.sum(2)),(y,p.sum(1))):
            z=vec.reshape(d*d,-1)
            w=weights.reshape(-1)
            check(w@z,0)
            check(z.T@(w[:,None]*z),np.eye(2*d-2))
        loss=sum(np.sum(p[a]*np.sum((x[a,:,None,:]-y[a,None,:,:])**2,axis=-1)) for a in range(d))
        check(loss,target)
        print(f"Context tensor {tag}: dimension {x.shape[2]}, attained loss {loss:.6f}")

if __name__=="__main__":
    latin(64)
    context(64)

