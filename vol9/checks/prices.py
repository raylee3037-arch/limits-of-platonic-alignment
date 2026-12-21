"""Independent test of the joint four-state frontier, the power bound
and two mathematical failure modes. No fitting, downloads, or GPU."""
from itertools import product
import math
import numpy as np
from temporal import close, white, moments

def laws():
    u,v=np.array(list(product([1.,-1.],repeat=2))).T
    a=np.column_stack([u*v,u,v])
    b=np.column_stack([u,np.sqrt(2)*v*(u==1),np.sqrt(2)*v*(u==-1)])
    A,B,C=a[:,None,None,:],b[None,:,None,:],a[None,None,:,:]
    D=1+A[...,0]*B[...,0]*C[...,0]/(2*np.sqrt(2))
    D+=(A[...,1]*B[...,1]*C[...,1]+A[...,2]*B[...,2]*C[...,2])/4
    R=1+(A[...,0]*(B[...,0]*C[...,1]+B[...,1]*C[...,2])+
         C[...,0]*(A[...,1]*B[...,0]+A[...,2]*B[...,2]))/4
    return u,v,b,a,[D/64,R/64]

def singular_checks():
    rng=np.random.default_rng(15003)
    u,v,b,a,P=laws()
    worst=0
    for m in (1,2,3,7):
        for _ in range(25):
            K=np.zeros((4,2*m))
            for x in range(4):K[x,(x//2)*m:(x//2+1)*m]=rng.dirichlet(np.ones(m))
            mu=K.mean(0)
            r=K.T@v/K.sum(0)
            z=mu@r**2
            for j,p in enumerate(P):
                W=np.einsum('am,abc->mbc',K,p)
                avg=W@a/W.sum(2)[:,:,None]
                G=np.einsum('mb,mbi,mbj->ij',W.sum(2),avg,avg)
                expected=np.diag([z/8,1/16,z/16] if not j else [(1+z)/16,z/16,z/16])
                worst=max(worst,np.abs(G-expected).max())
                close(G,expected)
    return float(worst)

def schedule():
    u,v,b,a,P=laws()
    result=[]
    for delta,h in [(0,0),(0,1/8),(0,1/4),(.1,.1),(.125,.375),(.25,.75),(.6,.8),(1,0)]:
        z=min(1,delta+h)
        # M=(Y,S); U always visible. Public show, private save, forget.
        cells={}
        for i in range(4):
            for key,prob in [((u[i],0,v[i],1),delta),((u[i],1,0,v[i]),z-delta),
                              ((u[i],2,0,1),1-z)]:
                if prob>0:cells.setdefault(key,np.zeros(4))[i]=prob
        K=np.array(list(cells.values())).T
        close(K.sum(1),1)
        mu=K.mean(0);r=K.T@v/K.sum(0);U=K.T@u/K.sum(0)
        close(mu@r**2,z)
        labels=[c[:-1] for c in cells]
        ids=np.unique(labels,axis=0,return_inverse=True)[1].ravel()
        y=np.eye(ids.max()+1)[ids]
        pi=mu@y
        close(pi@(((K@y).T@v/(4*pi))**2),delta)
        price=-mu@np.log2(mu)+pi@np.log2(pi)
        close(price,z-delta)
        G=[np.einsum('am,abc->mbc',K,p) for p in P]
        all_loss=[3-np.sum((p@a)**2/p.sum(2)[:,:,None]) for p in G]
        close(all_loss,11/4+3*(1-z)/16)
        d=[.25,0.,0.]
        cross=[.25,0.,0.]
        if z>0:
            f=np.column_stack([U*r/np.sqrt(z),U,r/np.sqrt(z)])
            white(mu,f)
            D=moments(G[0],[f,b,a]);ii=np.arange(3)
            d=sorted(D[ii,ii,ii],reverse=True)
            D[ii,ii,ii]=0;close(D,0)
            R=moments(G[1],[f[:,[0,2]],b[:,[1,2]],a[:,[2,0]]])
            cross[1]=float(R[0,0,0])
            close(R.ravel(),[cross[1]]+[0]*6+[cross[1]])
        close(d,[max(.25,np.sqrt(z/8)),min(.25,np.sqrt(z/8)),np.sqrt(z/16)])
        close(cross,[.25,np.sqrt(z/16),0])
        result.append(dict(delta=delta,nominal_bits=h,actual_bits=float(price),D=d,R=cross,
                            free_decoder=float(all_loss[0])))
    return result

def spectral_test():
    # The grid is diagnostic only. The uniform constant is proved analytically.
    u=np.linspace(0,1,10001)
    ans=[]
    for t in [2,4,8,16,32,64,128,256]:
        p=t/(t-1)
        At=np.max((1+u**(2*t)+2*((1+u*u)/2)**t)/
           (((1+u)**p+(1-u)**p)/2)**(2*t/p))
        ans.append([t,float(At)])
    rng=np.random.default_rng(15004)
    for n in [1,2,3,4]:
        chars=(1j)**(np.array(list(product(range(4),repeat=n)))@
                         np.array(list(product(range(2),repeat=n))).T)
        for _ in range(18):
            mu=rng.dirichlet(np.ones(2**n)*.2)
            density=(2**n)*(mu@mu)
            for t in [2,3,5,8]:
                # A conservative rigorously valid bound via splitting the
                # interval at 1-1/sqrt(t), rather than the sampled maximum.
                q=.5/np.sqrt(t)
                ent=-q*np.log2(q)-(1-q)*np.log2(1-q)
                bound=max(1+3*np.exp(-np.sqrt(t)/2),2**(2*ent))
                assert np.sum(abs(chars@mu)**(2*t))<=bound**n*density**2+1e-9
    return ans

def slice_checks():
    # Generate arbitrary killed product projections. Normalize by the
    # observed diagonal to test the calibrated, stronger inequality.
    rng=np.random.default_rng(15005)
    worst=np.inf
    for k in [3,4,8,16]:
        for _ in range(12):
            a,b=rng.normal(size=(2,k))
            B,C=rng.normal(size=(2,k,k))
            Z=np.einsum('i,jk->ijk',a,B)+np.einsum('ij,k->ijk',C,b)
            d=np.arange(k)
            Z/=Z[d,d,d][:,None,None]
            close(Z[d,d,d],1)
            Z[d,d,d]=0
            gap=2*(1+(Z*Z).sum()/k)-k
            assert gap>=-1e-8
            worst=min(worst,gap)
    # A balanced two-slice matrix analogue embedded as a tensor is not
    # used to claim tightness for the measured three-leg problem.
    return dict(count=48,minimum_slack=float(worst))

def counts():
    # Counts below are constructive lower bounds only; constants in the
    # polynomial upper bound need not match.
    gamma=.1
    def degree(t):return math.floor(math.log(gamma)/math.log(t))
    D=degree(1/(2*np.sqrt(2)));R=degree(.25)
    assert [D,R]==[2,1]
    return [dict(bits=2*l,positions=l,D=math.comb(l,D),R=math.comb(l,R))
        for l in (4,8,16,32,64,128)]

def supply():
    # Cell-wise mean-square diameter bound before optimising the frames.
    rng=np.random.default_rng(15008)
    u,v,b,a,laws4=laws()
    worst=0.;runs=0
    for P in laws4:
        f=np.einsum("abc,bj,ck->ajk",P*4,b,a).reshape(4,-1)
        for width in [1,2,3,5]:
            for _ in range(25):
                # Three public cells with nonuniform positive posterior weights.
                K=rng.dirichlet(np.full(3*width,1.2),4).reshape(4,3,width)
                joint=K/4
                p=joint.sum(0)
                h=joint.sum(2)
                z=(np.einsum("ays,aj->ysj",joint,f)/p[:,:,None])
                py=p.sum(1)
                z0=h.T@f/py[:,None]
                dist=np.max(np.sum((f[:,None]-f[None,:])**2,axis=2))
                d=np.sum(p*np.sum(z*z,2))-np.sum(py*np.sum(z0*z0,1))
                ps=p/py[:,None]
                entropy=-np.sum(ps*np.log2(ps),axis=1)
                upper=dist*.25*(py@np.minimum(entropy,2*(1-1/width)))
                assert -1e-12<=d<=upper+1e-12
                other=.5*np.sum(py[:,None,None]*ps[:,:,None]*ps[:,None,:]*
                    np.sum((z[:,:,None,:]-z[:,None,:,:])**2,axis=3))
                worst=max(worst,abs(d-other))
                runs+=1
        # D and R have identical total useful energy, even inside a U cell.
        disp=np.max(np.sum((f[:2,None]-f[None,:2])**2,axis=2))
        close(disp,.75)
    for point in schedule():
        if point['delta']==0 and point['actual_bits']>0:
            close(np.sum(np.square(point['D'])),(1+3*point['actual_bits'])/16)
    return dict(tested=runs,pair_identity_error=float(worst),diameter_squared=float(disp))

def run():
    return dict(frontier=schedule(),gram_residual=singular_checks(),four_phase_grid=spectral_test(),
                calibrated=slice_checks(),attainable=counts(),supply=supply())
if __name__=='__main__':print(run())
