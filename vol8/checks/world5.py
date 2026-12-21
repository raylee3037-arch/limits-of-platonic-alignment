"""Two genuine finite distributions, integer checks for EVERY spatial cut.
Each tensor is 30^5 and the denominator is common. No SVD tolerances.
"""
from pathlib import Path
import itertools as it
import json
import numpy as np
if not __debug__:raise RuntimeError("use python without -O")
ROOT=Path(__file__).resolve().parents[1]
V=tuple(range(5))
angles=((0,1,2,3,4),(0,1,2,3,2))
E=[(i,(i+1)%5)for i in V]
K0,K1=angles
digits=np.arange(6)
maps=np.stack([(-digits)%6,digits,digits,digits,(3-digits)%6])
# The local signs on the left and right endpoint of each edge, good to bad.
def factor(k):
    if k%2:return np.array((1,1,0,-1,-1,0),dtype='i1')[(digits-k//2)%6]
    return np.array((2,1,-1,-2,-1,1),dtype='i1')[(digits-k//2)%6]
def integer_block(k):
    v=factor(k)
    # exactly 2 times a_k(x) a_k(y)
    return np.outer(v,v)*(3 if k%2 else 1)

def sign(i,e):
    a=factor(K1[e])[maps[i]];b=factor(K0[e])
    for s in (1,-1):
        if np.array_equal(a,s*b):return s
    raise AssertionError((i,e,a,b))

def all_subsets(k):
    return it.combinations(V,k)
def complement(T):
    return tuple(i for i in V if i not in T)
def compatible(selected):
    # A shift by three inverts both incident lines on that site.
    for flips in it.product((1,-1),repeat=5):
        if all(flips[i]*sign(i,e)==flips[j]*sign(j,e)
               for e in selected for i,j in [E[e]]):
            return flips

def rowmap(side,flips):
    turns=(np.array(flips)<0)[:,None]*3
    return (maps+turns)[list(side)]%6

def layers():
    tag=[];which=[]
    for a,b,j in it.product(V,repeat=3):
        tag.append([(a+i*b+i*i*j)%5 for i in V]);which.append(j)
    tags=np.array(tag,dtype='i2');which=np.array(which,dtype='i2')
    for T in all_subsets(3):
        assert np.unique(tags[:,T],axis=0).shape[0]==125
    for T in all_subsets(2):
        for e in V:assert np.unique(tags[which==e][:,T],axis=0).shape[0]==25
    return tags,which

def tensor(tags,which,k):
    # local index is tag*6+phase
    P=np.zeros((30,)*5,dtype=np.int8)
    for b,e in zip(tags,which):
        u,v=E[e]
        wave=integer_block(k[e])
        assert np.all(wave.sum(0)==0) and np.all(wave.sum(1)==0)
        shaped=wave if u<v else wave.T
        P[tuple(slice(6*x,6*x+6)for x in b)]=8+shaped.reshape(tuple(6 if i in (u,v)else 1 for i in V))
    assert P.min()==0 and P.max()==12 and np.count_nonzero(P)==972000 and P.sum()==7776000
    return P

def flat(tags):
    return np.ravel_multi_index(tuple(tags.T),(5,)*tags.shape[1])

def perm(positions,phi):
    n=30**len(positions)
    loc=np.stack(np.unravel_index(np.arange(n),(30,)*len(positions)),axis=1)
    if phi.ndim==2:
        phi=phi[None,:,:]
        h=np.zeros(n,dtype=np.int8)
    else:h=flat(loc//6)
    out=[loc[:,j]//6*6+phi[h,j,loc[:,j]%6]for j in range(len(positions))]
    r=np.ravel_multi_index(out,(30,)*len(positions))
    assert (np.bincount(r,minlength=n)==1).all()
    return r

def check_cut(T,tags,which,P,Q):
    S=complement(T)
    inside=[e for e,(i,j)in enumerate(E)if i in T and j in T]
    f=compatible(inside)
    assert f is not None
    right=rowmap(T,f)
    # For legal S-tags, J is known from this side. Choose S-signs independently
    # for the one edge J. The column permutation depends only on the T states.
    look=np.tile(digits,(5**len(S),len(S),1))
    selected=[]
    for e,(i,j)in enumerate(E):
        g=list(f)
        if sign(i,e)*g[i]!=sign(j,e)*g[j]:
            l=i if i in S else j
            assert l in S
            g[l]*=-1
        assert sign(i,e)*g[i]==sign(j,e)*g[j]
        look[flat(tags[which==e][:,S])]=rowmap(S,g)
        selected.append(g)
    leftperm=perm(S,look);rightperm=perm(T,right)
    M=P.transpose(S+T).reshape(len(leftperm),len(rightperm))
    N=Q.transpose(S+T).reshape(M.shape)
    # Include every zero, in bounded blocks. No floating point comparisons.
    for off in range(0,len(leftperm),8192):
        sl=slice(off,off+8192)
        assert np.array_equal(M[sl],N[np.ix_(leftperm[sl],rightperm)])
    return dict(rows=S,cols=T,flips_T=f,flips_S_by_J=selected,shape=M.shape,entries=M.size)

def marginal(W,P,Q):
    M=P.sum(axis=complement(W));N=Q.sum(axis=complement(W))
    edges=[e for e,(i,j)in enumerate(E)if i in W and j in W]
    f=compatible(edges)
    phi=rowmap(W,f)
    idx=[(np.arange(5)[:,None]*6+row).ravel()for row in phi]
    assert np.array_equal(M,N[np.ix_(*idx)])
    for e,(i,j)in enumerate(E):
        if (i,j)==W or (j,i)==W:
            expected=(8*5+np.tile(integer_block(K0[e]),(5,5))).astype(int)*216
            assert np.array_equal(M,expected)
    if len(W)==2 and not edges: assert (M==8640).all()
    return dict(sites=W,flips=f,entrywise_equal=bool(np.array_equal(M,N)))

def modes(k):
    # Work in units pi/6, orientations indexed mod 12. Recover rotations
    # by walking, then enforce the last edge. Independent subset test.
    out=[]
    turn=[(k[i]-k[i-1])%6 for i in V]
    for s in it.product((1,-1),repeat=5):
        phi=[0]
        for i,j in E:
            phi.append((phi[-1]+(s[i]-s[j])*k[i])%12)
        subset=sum(turn[i]for i in V if s[i]==-1)%6
        assert phi[-1]%12==(-2*subset)%12
        if phi[-1]:continue
        out.append(dict(signs=s,phi=phi[:-1]))
    return out

def orientation():
    # Test every permutation of a six-atom endpoint, independently of the
    # chosen dihedral representatives. At any vertex all possible sign pairs
    # have the same product. The product around the loop is negative.
    prod=1;result=[]
    for i in V:
        a,b=(i-1)%5,i
        pairs=[]
        for pi in it.permutations(range(6)):
            for s,t in it.product((1,-1),repeat=2):
                if np.array_equal(factor(K0[a]),s*factor(K1[a])[list(pi)]) and \
                   np.array_equal(factor(K0[b]),t*factor(K1[b])[list(pi)]):
                    pairs.append([s,t])
        prods={s*t for s,t in pairs}
        assert len(prods)==1
        prod*=prods.pop()
        result.append(pairs)
    assert prod==-1
    return result

def main():
    tags,which=layers()
    P,Q=(tensor(tags,which,k)for k in angles)
    sub=[marginal(T,P,Q)for k in (1,2,3,4)for T in all_subsets(k)]
    proper=[]
    for n in range(5):
        for W in all_subsets(n):
            f=compatible(W);assert f is not None
            proper.append([list(W),f])
    assert compatible(V) is None
    cuts=[]
    for k in (1,2):
        for T in all_subsets(k):
            cross=[e for e,(i,j)in enumerate(E)if (i in T)!=(j in T)]
            assert len(cross)<5 and compatible(cross) is not None
            cuts.append(check_cut(T,tags,which,P,Q))
    total=sum(z['entries']for z in cuts)
    assert total==15*30**5
    print('Cuts / entries / proper marginals / proper edge sets:',len(cuts),total,len(sub),len(proper))
    solutions=[modes(k)for k in angles]
    assert len(solutions[0])==2<len(solutions[1])
    print('Compatible signs:',*[len(s)for s in solutions],flush=True)
    res=dict(units='pi/6',angles=angles,denominator=8*125*6**5,nonzero=972000,
             cuts=cuts,marginals=sub,edge_subsets=proper,local_changes=orientation(),solutions=solutions)
    (ROOT/'results'/'world5.json').write_text(json.dumps(res,indent=1)+'\n',encoding='utf8')
if __name__=='__main__':main()
