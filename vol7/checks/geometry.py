"""Build trajectory tensors from trajectories, independently test spatial cuts."""
from fractions import Fraction
from itertools import product
from collections import Counter
from pathlib import Path
import json, numpy as np
if not __debug__: raise RuntimeError('Use python without -O')
BASE=Path(__file__).resolve().parents[1]


def combine(xs,M,L,sigma):
    h=sum(x//L for x in xs)
    u=sum(x%L for x in xs)
    return ((h+sigma*(u//L))%M)*L+u%L


def trajectories(M,L,n,t,sigma):
    # A trajectory is a tuple of times bundled by spatial station.
    # One destination column. Integer masses after multiplying the kernels
    # for the persistent digit vector, each with denominator 4*L**n.
    d={}
    for a in product(product(range(M*L),repeat=n),repeat=t):
        weight=1
        for j in range(1,t):
            stay=all(x%L==y%L for x,y in zip(a[j-1],a[j]))
            weight*=1+3*(L**n)*int(stay)
        x=tuple(zip(*a))+(tuple(combine(b,M,L,sigma) for b in a),)
        assert x not in d
        d[x]=weight
    total=(M*L)**(n*t) * 4**(t-1)
    assert len(d)==(M*L)**(n*t) and sum(d.values())==total
    return d,total


def pull(x,keep):
    return tuple(x[i] for i in keep)


def marg(d,keep):
    p=Counter()
    for x,w in d.items():p[pull(x,keep)]+=w
    return p


def perm(x,side,M,L):
    # map a carried table into the split table by a row and a column map
    # defined on the entire alphabet (also away from support).
    n=len(x)-1
    right=[i for i in range(n) if i not in side]
    a=side[-1]
    y=list(zip(*x))
    out=[]
    for row in y:
        v=sum(row[i]%L for i in side)
        w=sum(row[i]%L for i in right)
        other_res=(row[n]%L-w)%L
        z=list(row)
        z[a]=(z[a]+L*(v//L))%(M*L)
        z[n]=(z[n]-L*((other_res+w)//L))%(M*L)
        out.append(z)
    return tuple(zip(*out))


def gram(d,A,B,total):
    left=sorted({pull(x,A) for x in d})
    right=sorted({pull(x,B) for x in d})
    a={x:i for i,x in enumerate(left)}
    b={x:i for i,x in enumerate(right)}
    mat=np.zeros((len(left),len(right)))
    for x,w in d.items(): mat[a[pull(x,A)],b[pull(x,B)]]=np.sqrt(w/total)
    small=mat if len(left)<=len(right) else mat.T
    G=small@small.T
    return np.linalg.eigvalsh(G)[::-1],G


def assess(M,L,n,t):
    a,total=trajectories(M,L,n,t,0)
    b,mass=trajectories(M,L,n,t,1)
    assert a!=b and total==mass
    # deleting one full station is sufficient for all proper subsets
    for i in range(n+1):
        sides=tuple(j for j in range(n+1) if j!=i)
        assert marg(a,sides)==marg(b,sides)
    rows=[]
    for mask in range(1,1<<n):
        left=tuple(i for i in range(n) if mask>>i&1)
        right=tuple(i for i in range(n+1) if i not in left)
        # exact integer tests of equality and splitness
        maps=[{},{}]
        for x,w in b.items():
            y=perm(x,left,M,L)
            assert a[y]==w
            for z,K in zip(maps,(left,right)):
                k=pull(x,K)
                assert z.setdefault(k,pull(y,K))==pull(y,K)
        for u in maps: assert len(set(u.values()))==len(u)==len(u.keys())
        eig,G=gram(a,left,right,total)
        f,J=gram(b,left,right,total)
        np.testing.assert_allclose(eig,f,atol=2e-12,rtol=0)
        if min(len(left),len(right))==1: np.testing.assert_allclose(G,J,atol=1e-13)
        rows.append(dict(A=left,squared_singular_values=eig.tolist(),rank=int((eig>1e-12).sum()),
            eig_diff=float(abs(eig-f).max()),unpermuted_gram_diff=float(abs(G-J).max())))
    return dict(M=M,L=L,sites=n+1,times=t,integer_mass=total,trajectories_per_world=len(a),
        missing_one_site_tables=n+1,cuts=rows)


def rowcounts(M,L):
    out=[]
    for sigma in (0,1):
        rows=[tuple(combine((x,y),M,L,sigma)//L for y in range(M*L)) for x in range(M*L)]
        assert len(set(rows))==M*(L if sigma else 1)
        assert all(Counter(r)==Counter({z:L for z in range(M)}) for r in rows)
        d=min(sum(v!=w for v,w in zip(x,y)) for x in rows for y in rows if x!=y)
        assert d==(M if sigma else M*L)
        out.append(dict(sigma=sigma,classes=len(set(rows)),suffixes=M*L,min_difference=d,
            first_few=[list(r[:min(8,M*L)]) for r in rows[:min(8,M*L)]]))
    return dict(M=M,L=L,rows=out)


def main():
    # n+1 stations, t full consecutive time steps
    cases=[assess(*a) for a in [(10,6,2,1),(2,2,3,1),(2,2,4,1),(2,2,2,3),(2,2,3,2),(3,2,2,2)]]
    d=dict(meaning='All spatial cuts. One independent destination column, before opening any gate.',
           examples=cases, continuations=[rowcounts(m,l) for m in range(2,11) for l in range(2,11)])
    for c in cases:
        print(c['sites'],c['times'],len(c['cuts']),max(r['eig_diff'] for r in c['cuts']))
    (BASE/'results'/'geometry.json').write_text(json.dumps(d,indent=2,allow_nan=False)+'\n',encoding='utf8')


if __name__=='__main__':main()
