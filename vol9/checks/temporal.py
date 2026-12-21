"""Reconstruct small temporal laws from masses, not from spectral summaries."""
from itertools import product
from fractions import Fraction
import numpy as np

def close(x,y,tol=3e-11):
    np.testing.assert_allclose(x,y,atol=tol,rtol=tol)

def gram(p,a):
    f=np.moveaxis(p,a,0).reshape(p.shape[a],-1)
    return f@f.T

def moments(p,hs):
    return np.einsum('abc,ai,bj,ck->ijk',p,*hs,optimize=True)

def white(p,h):
    close(p@h,0)
    close(h.T@(p[:,None]*h),np.eye(h.shape[1]))

def angles():
    # U and V are independent four-valued labels. A mixture openly reveals
    # V on a fraction of trials. Check the entire compressed training law.
    N=4
    a,d,p=.5,.25,.125
    vals=np.array(list(product(range(N),repeat=2)))
    U,V=vals.T
    T=lambda x,y:(x[:,None]==y[None,:])/N
    raw=a*T(U,U)+d*T(V,V)+p*(T(U,V)+T(V,U))+(1-a-d-2*p)/N**2
    close(raw.sum(axis=1),1)
    cuts=[]
    for frac in [0,1/16,.375,1]:
        K=np.zeros((N**2,N+N**2))
        K[np.arange(N**2),U]=1-frac
        K[np.arange(N**2),N+np.arange(N**2)]=frac
        K=K[:,K.sum(0)>0]
        prior=K.sum(0)/N**2
        A=(K.T@raw@K)/N**2/np.sqrt(prior[:,None]*prior[None,:])
        eig,F=np.linalg.eigh(A-np.outer(np.sqrt(prior),np.sqrt(prior)))
        fine=F[:,-N+1:]
        H=np.array([[1,1,1],[1,-1,-1],[-1,1,-1],[-1,-1,1]])[U]
        Q=K.T@H/N**2/np.sqrt(prior[:,None])
        close(Q.T@Q,np.eye(N-1))
        c=np.linalg.svd(Q.T@fine,compute_uv=False)
        theta=np.arctan2(2*p*np.sqrt(frac),a-d*frac)/2
        close(c,np.cos(theta))
        assert eig[-N]<a-1e-7
        close(eig[-N+1:],(a+d*frac+np.hypot(a-d*frac,2*p*np.sqrt(frac)))/2)
        cuts.append(dict(release=frac,angle_deg=float(np.degrees(theta)),C=(N-1)*frac,
                    total_squared=float(np.sum(2-2*c).clip(min=0))))
    return cuts

def four():
    x=np.array(list(product([1.,-1.],repeat=2)))
    h=np.column_stack((x.prod(axis=1),x))
    g=np.column_stack((x[:,0],np.sqrt(2)*x[:,1]*(x[:,0]==1),
                       np.sqrt(2)*x[:,1]*(x[:,0]==-1)))
    for z in (h,g):white(np.ones(4)/4,z)
    D=np.zeros((3,3,3));R=D.copy()
    D[0,0,0]=1/np.sqrt(2);D[1,1,1]=D[2,2,2]=.5
    for i in [(0,0,1),(1,0,0),(0,1,2),(2,2,0)]:R[i]=.5
    P=[(1+.5*np.einsum('ijk,ai,bj,ck->abc',T,h,g,h))/64 for T in (D,R)]
    for X,A in zip([D,R],P):
        assert A.min()>0
        for i in range(3):close(A.sum(i),np.ones((4,4))/16)
        close(moments(A,[h,g,h]),.5*X)
    for i in range(3):close(gram(P[0],i),gram(P[1],i))
    # The same three-leg observable survives all unilateral encodings for
    # full, unweighted future squared loss. Deliberately vary the writer.
    rng=np.random.default_rng(15001)
    gap=0
    for q in range(1,8):
        for _ in range(12):
            K=rng.dirichlet(np.ones(q),4)
            laws=[np.einsum('am,abc->mbc',K,A) for A in P]
            losses=[]
            for a,X in zip(laws,[D,R]):
                prob=a.sum(-1)
                means=a@h/prob[:,:,None]
                z=K.T@h/K.sum(0)[:,None]
                G=z.T@(z*(K.sum(0)/4)[:,None])
                full=3-(prob[:,:,None]*means**2).sum()
                close(full,3-.25*np.trace(G@X.reshape(3,-1)@X.reshape(3,-1).T))
                losses.append(full)
            gap=max(gap,abs(losses[0]-losses[1]))
    assert gap<3e-13
    # Ranking flip and the separate, preassigned first high-bit answer.
    sims=16*(P[0]@h)
    flips=(sims[0]*(sims[1]-sims[2])).sum(-1)
    close(flips,[.25,.25,-.25,-.25])
    extra=[]
    for A in P:
        f=16*(A@h)[:,:,1]
        v=f.reshape(2,2,4)
        extra.append(float(np.mean((v-v.mean(1)[:,None,:])**2)))
    close(extra,[0,1/16])
    # k+1 states suffice with positive but nonuniform probabilities.
    pi=np.array([.97,.01,.01,.01])
    basis=np.linalg.qr(np.column_stack((np.sqrt(pi),np.eye(4)[:,:3])))[0][:,1:]/np.sqrt(pi[:,None])
    white(pi,basis)
    tau=.03
    K=pi[None,:]*(1+tau*h@basis.T)
    assert K.min()>0
    close(K.sum(1),1);close(K.mean(0),pi);close(K@basis,tau*h)
    new=np.einsum('am,abc->mbc',K,P[0])
    close(moments(new,[basis,g,h]),tau*.5*D)
    # A two-slice white restriction on R.
    Z=moments(P[1],[h[:,[0,2]],g[:,[1,2]],h[:,[2,0]]])
    close(Z.ravel(),[.25]+[0]*6+[.25])
    return dict(min_mass=[float(A.min()) for A in P],equal_weight_max_difference=gap,
                gate_margins=flips.tolist(),extra_scalar_mse=extra,
                stochastic_writer_entropy=float(-pi@np.log2(pi)),stochastic_gain_scale=tau)

def char_table(n,split):
    vals=np.array(list(product(range(4),repeat=n)))
    if split:
        chars=(-1.)**((vals//2)@(vals//2).T+(vals%2)@(vals%2).T)
        return vals,chars[:,1:],len(vals)-1
    keep=[]
    idx={tuple(v):i for i,v in enumerate(vals)}
    real=0
    for i,g in enumerate(vals[1:],1):
        j=idx[tuple((-g)%4)]
        if j<i: continue
        f=np.cos(np.pi/2*(vals@g))
        if j==i:real+=1
        else:f*=np.sqrt(2)
        keep.append(f)
    return vals,np.array(keep).T,real

def echo(n,split,high):
    vals,Z,num=char_table(n,split)
    q=4**n
    if high and not split:
        Z=(-1.)**((vals%2)@np.array(list(product([0,1],repeat=n)))[1:].T)
    white(np.ones(q)/q,Z)
    left=vals[:,None,:];right=vals[None,:,:]
    total=left^right if split else (left+right)%4
    index=total@4**np.arange(n-1,-1,-1)
    p=np.zeros((q,q,q))
    aa,bb=np.indices((q,q))
    p[aa,bb,index]=1/q**2
    for a in range(3):
        close(gram(p,a),np.eye(q)/q**3)
        close(p.sum(a),1/q**2)
    # Current U and an independent public bit K. S is either V or a
    # deterministic placeholder. All matrices are computed on the record.
    gamma=.9 if high else .6
    alpha=gamma**2 if split or high else 2*gamma**2
    N=2**n
    K=np.zeros((q,N+q))
    K[np.arange(q),np.arange(q)+N]=alpha
    K[np.arange(q),(vals//2)@2**np.arange(n-1,-1,-1)]=1-alpha
    new=np.einsum('ai,abc->ibc',K,p,optimize=True)
    f=np.vstack([np.zeros((N,Z.shape[1])),Z/np.sqrt(alpha)])
    white(new.sum((1,2)),f)
    M=moments(new,[f,Z,Z]);ii=np.arange(Z.shape[1])
    diag=M[ii,ii,ii].copy()
    M[ii,ii,ii]=0
    close(M,0)
    assert np.min(diag)>=gamma-1e-10
    assert len(diag)==(q-1 if split else (N-1 if high else (q+N)//2-1))
    # With a common fixed high target and all B, the number of answer rows
    # within each known U is exactly one or 2^n.
    rows=total//2
    idx0=np.where((vals//2==0).all(1))[0]
    assert len(np.unique(rows[idx0].reshape(N,-1),axis=0))==(1 if split else N)
    return dict(n=n,split=split,gamma=gamma,states=N,entropy=n*alpha,channels=len(diag),
                real_modes=num,minimum=float(diag.min()),crosstalk=float(np.linalg.norm(M)))

def support():
    summary=[]
    for n in [2,3,4,5,8,16,62]:
        q=n+1
        wt=[Fraction(1,2)]+[Fraction(1,2**(i+1)) for i in range(1,n)]+[Fraction(1,2**n)]
        X=[(0,i-1,i,wt[i]) for i in range(1,n+1)]
        X+=[(i,i-1,0,wt[i]) for i in range(1,n)]+[(n,n,0,wt[n])]
        for leg in range(3):
            W=[0]*q;other=set()
            for item in X:
                W[item[leg]]+=item[3]
                u=item[:leg]+item[leg+1:3]
                assert u not in other
                other.add(u)
            assert W==wt
        assert all((a if a!=n else n+1)-b-1+c==0 for a,b,c,w in X)
        assert 2*np.sqrt(n)<q
        summary.append(dict(edge=n,centred_D=q,centred_R=2*np.sqrt(n)))
    return summary

def run():
    return dict(four=four(),pairs=angles(),
       echo=[echo(n,s,h) for n in [1,2,3] for s in [False,True] for h in [False,True]],
       supports=support())

if __name__=='__main__':print(run())
