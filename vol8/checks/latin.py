"""Exact posterior prices for the two four-site worlds. No floating optimization."""
from fractions import Fraction as Q
from itertools import combinations, product
from collections import Counter
from pathlib import Path
from functools import cache
import json
if not __debug__:
    raise RuntimeError("run without -O")
ROOT=Path(__file__).resolve().parents[1]
V=range(4)
def solve(a, rhs):
    """Pivoted fraction-free elimination with exact back substitution."""
    t=[[*r,v] for r,v in zip(a,rhs,strict=True)]
    m=len(t)
    b=len(a[0])
    i=0
    piv=[]
    previous=1
    for j in range(b):
        k=next((l for l in range(i,m) if t[l][j]),None)
        if k is None:continue
        t[i],t[k]=t[k],t[i]
        pivot=t[i][j]
        for u in range(i+1,m):
            old=t[u][j]
            for w in range(j+1,b+1):
                new=t[u][w]*pivot-old*t[i][w]
                assert new%previous==0
                t[u][w]=new//previous
            t[u][j]=0
        piv.append(j);previous=pivot;i+=1
        if i==m:break
    if any(r[b] for r in t[i:]):return len(piv),None
    x=[Q(0)]*b
    for i in reversed(range(len(piv))):
        j=piv[i]
        x[j]=(t[i][-1]-sum(z*y for z,y in zip(t[i][j+1:b],x[j+1:])))/Q(t[i][j])
    return len(piv),x

@cache
def stationary(g):
    # g is the upper triangle off the diagonal of the triple coincidence matrix.
    n=next(i for i in range(1,8) if i*(i-1)//2==len(g))
    M=[[3*int(i==j) for j in range(n)]for i in range(n)]
    for (i,j),v in zip(combinations(range(n),2),g,strict=True):M[i][j]=M[j][i]=v
    rank,y=solve(M,[1]*n)
    if rank<n or y is None or min(y)<=0:return None
    s=sum(y);x=tuple(v/s for v in y)
    assert all(sum(a*b for a,b in zip(row,x))==1/s for row in M)
    return (4/s-3)/9,x

def errs(points, weights):
    assert sum(weights)==1
    return sum(4*sum(sum(t for t,x in zip(weights,points) if x[j]==a)**2 for a in V)-1 for j in range(3))/9

def curve(triples):
    """A singular Gram lets one reduce support at unchanged marginals.
    Otherwise an interior minimum has weights proportional to G^{-1}1.
    Include every smaller support, so boundary optima are also covered."""
    G=[[sum(i==j for i,j in zip(x,y))for x in triples]for y in triples]
    out=[]
    for n in range(1,8):
        best=Q(2);arg=None;cnt=0;tried=0
        for I in combinations(range(16),n):
            tried+=1
            candidate=stationary(tuple(G[i][j]for i,j in combinations(I,2)))
            if not candidate:continue
            val,x=candidate
            if val<best:best=val;arg=(I,x);cnt=0
            if val==best:cnt+=1
        assert arg and (not out or best<Q(out[-1]['leak2']))
        I,x=arg
        pts=[triples[i]for i in I]
        assert best==errs(pts,x)
        out.append(dict(slots=n,leak2=str(best),points=pts,weights=list(map(str,x)),
                        supports=tried,attaining_supports=cnt))
        if not best:break
    return out

def vertices(t):
    # Define three uniform marginals by four plus three plus three equations.
    # One vertex has an independent support, extendible to a basis of ten.
    M=[[int(x[j]==a) for x in t] for j in range(3) for a in range(4-(j!=0))]
    assert solve(M,[1]*10)[0]==10
    found=set()
    for I in combinations(range(16),10):
        rank,y=solve([[r[j]for j in I]for r in M],[1]*10)
        if rank<10 or min(y)<0:continue
        v=[Q(0)]*16
        for j,val in zip(I,y):v[j]=val/4
        if tuple(v) in found:continue
        assert not errs(t,v)
        found.add(tuple(v))
    return dict(Counter(' '.join(str(x) for x in sorted(v) if x) for v in found))

def worlds(split):
    plus=(lambda x,y:x^y) if split else (lambda x,y:(x+y)%4)
    inv=(lambda x:x) if split else (lambda x:-x%4)
    def total(x):
        z=0
        for y in x:z=plus(z,y)
        return z
    W=[x for x in product(V,repeat=4) if total(x)==0]
    assert len(W)==64
    # Every proper marginal. For each oriented cut, construct the exact two
    # groupings into four equal classes and verify every entry of the flattening.
    cuts=[]
    for k in (1,2,3):
        for I in combinations(V,k):
            J=[i for i in V if i not in I]
            c=Counter(tuple(x[i]for i in I)for x in W)
            assert len(c)==4**k and set(c.values())=={4**(3-k)}
            left=list(product(V,repeat=k));right=list(product(V,repeat=4-k))
            assert Counter(map(total,left))=={a:4**(k-1)for a in V}
            assert Counter(map(total,right))=={a:4**(3-k)for a in V}
            for l,r in product(left,right):
                z=dict(zip([*I,*J],l+r))
                assert (tuple(z[i]for i in V)in W)==(total(l)==inv(total(r)))
            cuts.append(''.join(map(str,I)))
    t=[tuple([a,b,inv(plus(a,b))])for a,b in product(V,repeat=2)]
    C=curve(t)
    assert [Q(d['leak2'])for d in C]==([Q(1,n)for n in ([1,3,9] if split else [1,3,9,21,41,81])]+[0])
    # Implement Bayes splitting by all group translations of the whole word.
    # Translation label is public. Private slot i is the local point.
    for row in C:
        counts=Counter()
        for a in V:
            for y in W:
                obs=Counter()
                for t0,p in zip(row['points'],row['weights']):
                    u=list(t0);u.insert(a,0)
                    w=tuple(plus(x,b)for x,b in zip(y,u))
                    counts[a,w]+=Q(p)
                    assert w[a]==y[a]
                    obs[tuple(w[j] for j in V if j!=a)]+=Q(p)
                assert len(obs)==row['slots']
                assert errs(list(obs),list(obs.values()))==Q(row['leak2'])
        assert set(counts)==set(product(V,W)) and set(counts.values())=={1}
    vv=vertices(t)
    if not split:
        assert vv=={' '.join(['1/8']*6+['1/4']):16,' '.join(['1/8']*8):12}
    # The permanent public record has posterior pairwise uniformity.
    f=lambda t: (0,2,3,1)[t]
    if split:
        B=[(f(a),b,f(f(a^b)),a^f(b))for a,b in product(V,repeat=2)]
        assert len(B)==16
    else:
        B=[w for w in W if (w[1]+2*w[2]+3*w[3])%4 in (0,1)]
        assert len(B)==32
    assert set(B)<=set(W)
    for i,j in combinations(V,2):
        assert Counter((w[i],w[j])for w in B)=={x:len(B)//16 for x in product(V,repeat=2)}
    # Rational row space certificate for the sharp atom cap at the origin.
    M=[[int((w[i],w[j])==(x,y)) for w in W]for i,j in combinations(V,2) for x,y in product(V,repeat=2)]
    obj=[int((w[:2]==(0,0)) if split else w in [(0,0,0,0),(1,1,1,1)])for w in W]
    rank,c=solve(list(zip(*M)),obj)
    assert rank==58 and c and sum(c)/16==Q(1,len(B))
    assert all(sum(x*y for x,y in zip(c,col))==v for col,v in zip(zip(*M),obj))
    return dict(cuts=cuts,curve=C,vertices=vv,fixed=dict(slots=len(B),posterior=B,
                pair_rank=rank,atom_certificate={str(i):str(v)for i,v in enumerate(c)if v}))

def main():
    res={}
    for name in ['split','cyclic']:
        w=res[name]=worlds(name=='split')
        print(name, [d['leak2']for d in w['curve']], w['vertices'],w['fixed']['slots'],flush=True)
    dest=ROOT/'results'/'latin.json'
    dest.write_text(json.dumps(res,indent=2)+'\n',encoding='utf8')

if __name__=='__main__': main()
