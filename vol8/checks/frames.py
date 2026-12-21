"""Minimum-size calibrations. Independent checks of graph contractions,
small partitions, disjoint tree certificates and the actual tangent matrix.
Only the analytic construction gives a global guarantee.
"""
from itertools import combinations
from functools import lru_cache
from collections import deque
from pathlib import Path
import sys
import numpy as np
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'experiments'))
from population import dump
if not __debug__:raise RuntimeError("run without -O")

SEED=14047

def perm(n,s):
    j=n//2
    return [(i,j+(i+s)%j) for i in range(j)]

def ring(n,t):
    # Walecki cycles, infinity is the final index.
    j=n//2
    a,b=[],[]
    for x,y in combinations(range(2*j),2):
        if (x+y-2*t)%(2*j)==2*j-1:a.append((x,y))
        if (x+y-2*t)%(2*j)==0:b.append((x,y))
    b.extend([(t%(2*j),n-1),((t+j)%(2*j),n-1)])
    return a,b

def step(n,m):
    # Old m-dimensional graph and a two-plane extension with the indicated partition.
    assert n>=3 and m>=2
    if n==3:
        a,b=[(0,1)],[(1,2),(2,0)]
        return (a+b)*(m//2)+b*(m%2),a,b
    if n==4:
        a,b=[(0,1),(2,3)],[(1,2),(3,0)]
        return (a+b)*(m//2)+[(0,2),(1,3)]*(m%2),a,b
    j=n//2
    if n%2==0:
        old=sum([perm(n,i)for i in range(m)],[])
        a,b=perm(n,m),perm(n,m+1)
        if m%j==j-1:a[0],b[0]=b[0],a[0]
        return old,a,b
    old=ring(n,j-1)[1]*(m%2)
    for i in range(m//2):
        a,b=ring(n,i%j)
        old+=a+b
    return old,*ring(n,(m//2)%j)

def contract(n,F,G):
    groups=list(range(n))
    for a,b in F:
        if groups[a]==groups[b]:continue
        groups=[groups[a] if x==groups[b] else x for x in groups]
    v=sorted(set(groups))
    labels=[v.index(x) for x in groups]
    return len(v),[(labels[a],labels[b])for a,b in G if labels[a]!=labels[b]]

def connected(n,G):return contract(n,G,[])[0]==1

def cubic(n):
    # In odd order, split the distinguished vertex before the 3D start.
    E=step(n,3)[0]
    if n%2:
        k=n-1 if n>3 else 2
        part=[a for a,e in enumerate(E) if k in e]
        assert len(part)==4
        sub=part[:2] if n>3 else [part[0],part[-1]]
        E=[tuple(n if p==k and a in sub else p for p in e)for a,e in enumerate(E)]
        E.append((k,n))
        n+=1
    assert len({tuple(sorted(e))for e in E})==len(E)
    assert all(sum(i in e for e in E)==3 for i in range(n))
    for i,j in combinations(range(len(E)),2):
        assert connected(n,[e for k,e in enumerate(E) if k!=i and k!=j]),(n,i,j)
    return len(E)*(len(E)-1)//2

@lru_cache(None)
def set_partitions(k):
    if k==1:return [((0,),1)]
    return [(s+(i,),max(t,i+1))for s,t in set_partitions(k-1)for i in range(t+1)]

def exhaustive_test(n,m,a):
    k,E=a
    ps=set_partitions(k)
    best=None
    for c,r in ps:
        if r==1: continue
        gap=sum(c[x]!=c[y]for x,y in E)-m*(r-1)
        if gap<0:raise ArithmeticError((n,m,k,E,c,r,gap))
        if best is None or gap<best:best=gap
    return len(ps)-1,best

def tree_test(k,E,m):
    # Try to pack m forests simultaneously. Every accepted certificate
    # is checked by a separate connectivity and edge count test.
    if k<=1:return 0
    need=m*(k-1)
    if len(E)<need:raise ArithmeticError('too few edges')
    trees=[set()for _ in range(m)]
    def add(t):
        # Breadth first search for a shortest chain of exchanges.
        links={t:None}
        queue=deque([t])
        while queue:
            y=queue.popleft()
            x,z=E[y]
            for h,W in enumerate(trees):
                if y in W:continue
                adj=[[]for _ in range(k)]
                for a in W:
                    p,q=E[a]
                    adj[p].append((q,a))
                    adj[q].append((p,a))
                path={x:[]}
                stack=[x]
                while stack and z not in path:
                    v=stack.pop()
                    for w,a in adj[v]:
                        if w not in path:
                            stack.append(w)
                            path[w]=path[v]+[a]
                if z not in path:
                    while True:
                        trees[h].add(y)
                        if y==t:return True
                        prev,g=links[y]
                        trees[g].remove(y)
                        y,h=prev,g
                    # Unreachable.
                for a in path[z]:
                    if a not in links:
                        links[a]=(y,h)
                        queue.append(a)
        return False
    used=0
    for t in range(len(E)):
        if add(t):used+=1
        if used==need:break
    if used!=need:raise ArithmeticError((k,m,len(E),used,need))
    assert len(set().union(*trees))==need
    for W in trees:
        assert len(W)==k-1 and connected(k,[E[a]for a in W])
    return m

def check(n,m,parts,trees):
    G,A,B=step(n,m)
    assert sorted(tuple(sorted(e))for e in G+A+B)==sorted(tuple(sorted(e))for e in step(n,m+2)[0])
    assert len(G)==(n*m+1)//2
    assert len(A+B)==n and all(sum(i in e for e in A+B)==2 for i in range(n))
    assert connected(n,A+B)
    tests=[]
    for F in (A,B):
        a=contract(n,F,G)
        c,b=exhaustive_test(n,m,a) if parts else (0,None)
        t=tree_test(*a,m)if trees else 0
        tests.append([a[0],len(a[1]),c,b,t])
    return [n,m,*tests]

def tangent(n,m,edges,vectors):
    dims=list(combinations(range(m),2))
    a=np.zeros((len(edges)*m,(n-1)*len(dims)),dtype=vectors.dtype)
    for e,(x,y)in enumerate(edges):
        for z,sg in ((x,1),(y,-1)):
            if z==0:continue
            for j,(u,v) in enumerate(dims):
                a[e*m+u,(z-1)*len(dims)+j]=sg*vectors[e,v]
                a[e*m+v,(z-1)*len(dims)+j]=-sg*vectors[e,u]
    return a

def mod_rank(T):
    # Exact full column rank modulo 1009 implies full real rank of
    # the integer matrix. Positive rescaling to unit vectors preserves rank.
    A=T.copy()%1009
    r=0
    for j in range(A.shape[1]):
        b=np.flatnonzero(A[r:,j])
        if not len(b):continue
        u=r+int(b[0])
        A[[r,u]]=A[[u,r]]
        A[r,j:]=A[r,j:]*pow(int(A[r,j]),-1,1009)%1009
        nonzero=np.flatnonzero(A[r+1:,j])+r+1
        if nonzero.size:
            A[nonzero,j:]=(A[nonzero,j:]-A[nonzero,j,None]*A[r,j:])%1009
        r+=1
    return r

def example4():
    e=[(i,(i+1)%4)for i in range(4)]*2
    z=np.array([[1,0],[1,1],[0,1],[-1,1]])
    data=[]
    for a in [z,z*np.array([1,2]),np.array([[1,0],[2,1],[0,1],[-1,1]])]:
        v=block_diag_rows(z,a)
        M=tangent(4,4,e,v)
        s=np.linalg.svd(tangent(4,4,e,v/np.linalg.norm(v,axis=1)[:,None]),compute_uv=False)
        data.append(dict(second=a,rank_mod=mod_rank(M),cols=M.shape[1],singular=s))
    assert [d['rank_mod']for d in data]==[17,17,18]
    return data

def block_diag_rows(x,y):
    z=np.zeros_like(x)
    return np.block([[x,z],[z,y]])

def main():
    rng=np.random.default_rng(SEED)
    ex=example4()
    print('two 4-plane controls and the changed direction',[(t['rank_mod'],t['singular'][-1]) for t in ex],flush=True)
    runs=[]
    c=[]
    for n in range(3,26):
        c.append([n,cubic(n)])
        # Exhaust partitions at most eight contracted vertices.
        for m in range(2,2*n+4 if n<=15 else n+4):
            runs.append(check(n,m,n<=15,True))
        if n%5==0:print('disjoint trees through',n,'sites',flush=True)
    tg=[]
    for n in range(3,16):
        for m in [2,3,4,5,6,7,8,9]:
            G=step(n,m)[0]
            v=rng.integers(1,1000,(len(G),m),dtype=np.int64)
            P=tangent(n,m,G,v)
            r=mod_rank(P)
            tg.append([n,m,len(G),r,P.shape[1]])
            if r!=P.shape[1]:
                raise ArithmeticError(('finite field rank',n,m,r,P.shape[1]))
    pc=sum(z[2] for v in runs for z in v[2:])
    tc=sum(z[-1] for v in runs for z in v[2:])
    counts=dict(extensions=len(runs),partitions=pc,trees=tc,deleted_pairs=sum(x[1]for x in c),tangent=len(tg))
    dump('frames.json',dict(seed=SEED,counts=counts,example=ex,deleted_pairs=c,
        fields='n,m, each contraction [vertices,edges,partitions,min slack,trees]',extensions=runs,
        ranks='n,m,edges,rank mod 1009,columns',linearizations=tg))
    print(counts,flush=True)
if __name__=='__main__':main()
