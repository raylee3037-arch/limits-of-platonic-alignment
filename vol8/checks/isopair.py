"""Strengthening the 5-site example. Exact Q(sqrt(3)) data, then independent
construction of the entire 150-state Markov law in ordinary precision."""
import numpy as np
import itertools
from pathlib import Path
import sys
from world5 import (V,E,angles,sign,integer_block,layers,check_cut,compatible,all_subsets,
                    rowmap,complement,modes,digits)
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'experiments'))
from population import components,centered,eq,dump
if not __debug__:raise RuntimeError('run without -O')
parity=(-1)**digits
rho=1/4;lam=1/8;gam=rho/40
def phase_coeff(law,i,rad):
    # 8 times the conditional density, constant and sqrt(3) components.
    v=np.outer(parity,parity)
    if i==3:
        return (8+integer_block(angles[law][i])+(1-2*law)*v)if not rad else 0*v
    return v if rad else 8+integer_block(angles[law][i])

def prelim():
    # For every active edge and every candidate pair of endpoint flips,
    # compatibility of the original first harmonic also fixes the third.
    n=0
    for e,(i,j) in enumerate(E):
        for a,b in itertools.product((1,-1),repeat=2):
            f=list(np.ones(5,dtype=int));f[i]=a;f[j]=b
            ix=np.ix_(*rowmap((i,j),f))
            pred=sign(i,e)*a==sign(j,e)*b
            checks=[np.array_equal(phase_coeff(0,e,r),phase_coeff(1,e,r)[ix]) for r in (0,1)]
            assert all(checks)==pred
            n+=1
    return n

def tensor(tags,which,law,rad):
    P=np.zeros((30,)*5,dtype=np.int8)
    for q,i in zip(tags,which):
        u,v=E[i]
        wave=phase_coeff(law,i,rad)
        assert wave.min()>=(3 if rad==0 else -1)
        assert (wave.sum(0)==(0 if rad else 48)).all()
        assert (wave.sum(1)==(0 if rad else 48)).all()
        shape=tuple(6 if j in (u,v) else 1 for j in V)
        P[tuple(slice(6*x,6*x+6)for x in q)]=wave.reshape(shape)
    assert P.sum()==(0 if rad else 7776000)
    if not rad:assert np.count_nonzero(P)==972000
    return P

def exact(rad):
    tags,which=layers()
    P,Q=[tensor(tags,which,law,rad)for law in (0,1)]
    sub=0
    for k in (1,2,3,4):
        for W in all_subsets(k):
            M=P.sum(axis=complement(W));N=Q.sum(axis=complement(W))
            edges=[e for e,(i,j)in enumerate(E)if i in W and j in W]
            phi=rowmap(W,compatible(edges))
            idx=[(np.arange(5)[:,None]*6+row).ravel()for row in phi]
            assert np.array_equal(M,N[np.ix_(*idx)])
            if len(W)==2:
                for law,O in enumerate((M,N)):
                    if edges:
                        C=phase_coeff(law,edges[0],rad)
                        expected=216*(np.tile(C,(5,5)).astype(int)+(32 if not rad else 0))
                        assert np.array_equal(O,expected)
                    else:assert (O==(8640 if not rad else 0)).all()
            sub+=1
    entries=sum(check_cut(T,tags,which,P,Q)['entries'] for n in (1,2)for T in all_subsets(n))
    assert entries==364500000 and sub==30
    return dict(component=rad,marginals=sub,cut_entries=entries)

def make(law):
    k=np.array(angles[law])*np.pi/6
    j=np.array(angles[1-law])*np.pi/6
    t=np.arange(30)%6*np.pi/3
    r=np.tile(parity,5)
    H=np.sqrt(2)*np.column_stack((np.cos(t),np.sin(t)))
    u=np.column_stack((np.cos(k),np.sin(k)))
    u0=np.column_stack((np.cos(j),np.sin(j)))
    def diff(w):
        D=np.zeros((5,10))
        for e,(a,b)in enumerate(E):
            D[e,2*a:2*a+2]=w[e];D[e,2*b:2*b+2]=-w[e]
        return D
    D=diff(u);Y=diff(u0)
    Z=np.roll(Y,-1,axis=0)
    W=np.kron(np.eye(5),H)/np.sqrt(30)
    R=np.kron(np.eye(5),r[:,None])/np.sqrt(30)
    E0=np.kron(np.eye(5),np.ones((30,1)))/np.sqrt(30)
    T=np.zeros((150,150))
    for e,(a,b) in enumerate(E):
        I=slice(30*a,30*a+30);J=slice(30*b,30*b+30)
        # Derive inter-cue transition from the *verified pair marginal*.
        A=phase_coeff(law,e,0)+np.sqrt(3)*phase_coeff(law,e,1)
        inter=(32+np.tile(A,(5,5)))/40
        w=u0[b]@u0[(b+1)%5]
        eq(inter,1+rho/5*(np.outer(H@u[e],H@u[e])+w*np.outer(r,r)))
        T[I,J]=T[J,I]=inter/240
        B=(4/3)*(lam*np.eye(2)-gam*(np.outer(u[e-1],u[e-1])+np.outer(u[e],u[e])))
        local=1+H@B@H.T+(4/3)*(lam-2*gam)*np.outer(r,r)
        assert local.min()>.5
        T[I,I]=local/40
    p,_,M=components(T/150)
    eq(T,M);eq(p,1/150)
    core=lam*np.eye(10)-gam*(D.T@D)
    dual=lam*np.eye(5)-gam*(Z@Z.T)
    eq(W.T@T@W,core);eq(R.T@T@R,dual)
    C=E0.T@T@E0
    eq(T,W@core@W.T+R@dual@R.T+E0@C@E0.T)
    eq(T@np.tile(H,(5,1)),lam*np.tile(H,(5,1)))
    P,Q=centered(M,p,np.repeat(np.arange(5),30))
    sp=np.linalg.eigvalsh(Q)
    assert sp[-6]<lam-1e-5
    eq(sp[-5:],lam)
    return T,dict(full=np.linalg.eigvalsh(M),centered=sp,
                  marginal_gain=np.linalg.eigvalsh(dual),nvalid=len(modes(angles[law])),
                  edge_eigenvalues=np.linalg.eigvalsh(D@D.T))

def localize(T,U):
    cnt=0
    for m in range(5):
        for edges in all_subsets(m):
            phi=rowmap(V,compatible(edges))
            ix=[(np.arange(5)[:,None]*6+phi[i]+30*i).ravel()for i in V]
            for i,j in [E[e]for e in edges]+[(i,i)for i in V]:
                eq(T[30*i:30*i+30,30*j:30*j+30],U[np.ix_(ix[i],ix[j])])
            cnt+=1
    return cnt

def main():
    z=prelim();print('Signed endpoint cases',z,flush=True)
    meta=[]
    for rad in (0,1):
        meta.append(exact(rad));print(meta[-1],flush=True)
    P,A=make(0);Q,B=make(1)
    err=float(np.max(abs(A['full']-B['full'])))
    eq(A['full'],B['full']);eq(A['centered'],B['centered'])
    cnt=localize(P,Q)
    assert cnt==31 and A['nvalid']==2 and B['nvalid']==8
    print('Proper edge sets, max full spectral discrepancy, gauge counts:',cnt,err,A['nvalid'],B['nvalid'])
    dump('isospectral.json',dict(components=meta,endpoint_cases=z,proper_edge_sets=cnt,
        max_ordinary_precision_discrepancy=err,locked=A,mixed=B))
if __name__=='__main__':main()
