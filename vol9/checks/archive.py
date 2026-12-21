"""Independent finite checks for batch lists, histories and public caps."""
from itertools import product, permutations, combinations
import numpy as np
from fractions import Fraction as Q

def close(a,b,tol=2e-10):
    np.testing.assert_allclose(a,b,atol=tol,rtol=tol)

def words(cyclic):
    return np.array([(a,b,c,(-(a+b+c))%4 if cyclic else a^b^c)
        for a,b,c in product(range(4),repeat=3)])

def laws():
    # Multiply the laws by 384. Then every comparison uses exact integers.
    p=np.zeros((4,4,4,4,4),dtype=np.int64)
    for i in [0,1]:
        p[i][tuple(words(i).T)]=6
    for z in product(range(4),repeat=4):
        k=int(np.bitwise_xor.reduce(z))
        p[(2,)+z]=[0,2,2,2][k]
        p[(3,)+z]=[3,1,1,1][k]
    assert list(p.sum(axis=(1,2,3,4)))==[384]*4
    for i in range(4):
        assert np.all(p.sum(i+1)==6)
    report=[]
    for l,r in [(0,1),(2,3)]:
        for n in range(1,8):
            a=(0,)+tuple(i for i in range(1,4) if not (n>>(i-1))&1)
            b=tuple(i for i in range(1,4) if (n>>(i-1))&1)
            m,u=[w.transpose(a+b).reshape(4**len(a),-1) for w in (p[l],p[r])]
            # Raw group cuts are permutation equivalent; compare spectra
            # by the polynomial identity G^2 = constant G in that case.
            if l==0:
                for f in [m,u]:
                    G=f@f.T
                    assert np.all(G@G==576*G)
                    assert np.trace(G)==4*576
            else:
                assert np.array_equal(m@m.T,u@u.T) and np.array_equal(m.T@m,u.T@u)
        report.append(dict(cuts=7,supports=[int(np.count_nonzero(p[i])) for i in (l,r)]))
    return report

def bins():
    mult=[0,2,3,1]
    split=set((mult[a],b,mult[mult[a^b]],a^mult[b]) for a,b in product(range(4),repeat=2))
    out=[]
    for cyclic in (False,True):
        x=words(cyclic)
        if cyclic:
            codes=((x[:,1]+2*x[:,2]+3*x[:,3])%4)//2
        else:
            cells=[{(a,b,c^i,d^i) for a,b,c,d in split} for i in range(4)]
            ids={w:i for i,cell in enumerate(cells) for w in cell}
            codes=np.array([ids[tuple(w)] for w in x])
        sizes=[]
        for i in np.unique(codes):
            v=x[codes==i]
            sizes.append(len(v))
            for a,b in combinations(range(4),2):
                assert np.all(np.bincount(v[:,a]*4+v[:,b],minlength=16)==len(v)//16)
        assert set(sizes)=={32 if cyclic else 16}
        out.append(sizes)
    return out

def discrepancy(x,p):
    q=4
    div=0; joint=0
    for i,j in permutations(range(4),2):
        table=np.bincount(x[:,i]*4+x[:,j],weights=p,minlength=16).reshape(4,4)
        marginal=table.sum(1)
        live=marginal>0
        div+=q*np.sum((table[live]**2)/marginal[live,None])-1
        joint+=q*q*np.sum(table**2)-1
    return div/12,joint/12

def continuous():
    H=np.array([[8,-4,-2,1],[-4,8,1,-2],[-2,1,0,0],[1,-2,0,0]])
    x=words(True)
    h=sum(H[x[:,i],x[:,j]] for i,j in combinations(range(4),2))
    assert np.array_equal(h,48*(np.all(x==0,axis=1)|np.all(x==1,axis=1)))
    hs2=H+H[(-np.arange(4))%4,:][:,(-np.arange(4))%4]
    expected=np.array([[4,4,0,4],[4,0,12,24],[0,12,12,12],[4,24,12,0]])
    # Integer cosine and sine transforms.
    ij=np.indices((4,4))
    for a,b in product(range(4),repeat=2):
        k=(a*ij[0]+b*ij[1])%4
        assert np.sum(hs2*np.array([1,0,-1,0])[k])==2*expected[a,b]
        assert np.sum(hs2*np.array([0,1,0,-1])[k])==0
    assert max(np.sum(expected**2,axis=0))==24**2*Q(23,18)
    rng=np.random.default_rng(15002)
    # Exact extremizers, a point mass, and sparse and non-uniform posteriors.
    v=((x[:,1]+2*x[:,2]+3*x[:,3])%4<2).astype(float)/32
    families=[v,np.ones(64)/64,np.eye(64)[0]]+[rng.dirichlet(np.ones(64)*a)
        for a in (.04,.3,4) for _ in range(50)]
    for p in families:
        C,D=discrepancy(x,p)
        assert 32*(p@p)<=1+6*D+1e-10 and D<=5*C+1e-10
    # Same joint archive; revealing the first object changes the second
    # posterior. Reproduce the product sign construction for two episodes.
    plus=['0000','0112','0121','0233','1133','1201','1210','1322',
          '2011','2222','2303','2330','3023','3032','3100','3311']
    z=x[v>0];sign=np.array([1 if ''.join(map(str,w)) in plus else -1 for w in z])
    assert sign.sum()==0
    sa=z[sign>0];sb=z[sign<0]
    Ca=discrepancy(sa,np.ones(16)/16)[0]
    Cb=discrepancy(sb,np.ones(16)/16)[0]
    close([Ca,Cb],[1/6,1/6])
    I,J=np.where(sign[:,None]==sign[None,:])
    assert len(I)==512
    div=[]
    for (i,j),(l,r) in product(permutations(range(4),2),repeat=2):
        u=4*z[I,i]+z[J,l];w=4*z[I,j]+z[J,r]
        p=np.bincount(u*16+w,minlength=256).reshape(16,16)/512
        close(p.sum(0),np.full(16,1/16))
        div.append(256*np.sum(p*p)-1)
    close(np.mean(div),1/36)
    return dict(tested_posteriors=len(families),half_cell_size=len(I),batch=float(np.mean(div)),
      first=discrepancy(z,np.ones(32)/32)[0],after_first=(Ca+Cb)/2)

def list_chain(fresh):
    # Non-transitive label law: only the first three coordinates obey parity.
    x=np.array([(a,b,a^b,c) for a,b,c in product(range(2),repeat=3)])
    assert (x[:,:3].sum(1)%2==0).all() and (x[:,1:].sum(1)%2==1).any()
    edges=list(permutations(range(4),2))
    M=2; K=len(x); lists=list(product(range(K),repeat=M))
    p=1/64;t=16*p*p
    # Underlying equally probable microstates include the unknown true
    # list position. Functions and transitions below identify duplicates.
    states=list(product(range(len(edges)),range(len(lists)),range(M)))
    sizes=len(states)
    Y=np.array([lists[r] for e,r,s in states])
    i,j=np.array([edges[e] for e,r,s in states]).T
    real=np.array([lists[r][s] for e,r,s in states])
    a=x[real,i]
    H=2.*a-1
    def groups(rows):
        _,ix=np.unique(np.array(rows),axis=0,return_inverse=True)
        ix=ix.ravel()
        mat=np.eye(ix.max()+1)[ix]
        return mat/np.sqrt(mat.sum(0))
    def fit(G,F):return G@(G.T@F)
    current=groups(np.stack([i,a],1))
    reverse=np.array([edges.index((edges[e][1],edges[e][0]))*len(lists)*M+r*M+s for e,r,s in states])
    bank=np.array([r for e,r,s in states])
    visible=groups(np.stack([i,j,a,bank],1))
    truths=groups(np.stack([i,j,real],1))
    # J maps a row to the reverse edge with the same current letter.
    bucket={(e,b):np.where((i==e[0])&(j==e[1])&(a==b))[0] for e in edges for b in [0,1]}
    Jidx=np.array([bucket[((jj,ii),aa)] for ii,jj,aa in zip(i,j,a)])
    def W(F):
        E=fit(truths,F) if fresh else F
        return fit(visible,E[reverse])
    def T(F):
        return (1-p-t)*fit(current,F)+t*F[Jidx].mean(1)+p*W(F)
    probe=np.bincount((2*x[Y,i[:,None]]+x[Y,j[:,None]]+4*np.arange(sizes)[:,None]).ravel(),
                        minlength=4*sizes).reshape(-1,4)
    pairs=groups(np.column_stack([a,probe]))
    # Center the common statistic and lift the top vector back to all
    # microstates. Check every transition, not just a fitted eigenvalue.
    tr=pairs.T@T(pairs)
    close(tr,tr.T)
    eig,F=np.linalg.eigh(tr)
    f=np.sqrt(sizes)*(pairs@F[:,-2])
    if f@H<0:f=-f
    close(T(f),f*eig[-2])
    for ii in range(4):
        close(f[i==ii].mean(),0); close(np.mean(f[i==ii]**2),1)
    C=np.mean(W(H)**2)
    D=np.sqrt(np.mean((f-H)**2))
    close(C,2*(1-.5**M)/M)
    assert 3*p*np.sqrt(C)/32<=D<=2*p*np.sqrt(C)
    return dict(fresh=fresh,states=sizes,table_states=tr.shape[0],C=float(C),RMS=float(D),
            eigenvalue=float(eig[-2]),residual=float(np.max(abs(T(f)-f*eig[-2]))))

def run():
    return dict(laws=laws(),bins=bins(),history=continuous(),list_chain=[list_chain(f) for f in (False,True)])

if __name__=='__main__': print(run())
