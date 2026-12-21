"""Finite menu and deadline tests. The star calculation uses rational arithmetic."""
from collections import Counter
from fractions import Fraction as Q
from itertools import product, combinations, permutations
from math import comb
from model import cyc, cyclic, view, edges, entropy, flat, save

def rref(rows,ncols):
    A=[list(map(Q,r)) for r in rows]
    i=0;piv=[]
    for c in range(ncols):
        k=next((k for k in range(i,len(A)) if A[k][c]),None)
        if k is None:continue
        A[k],A[i]=A[i],A[k]
        a=A[i][c];A[i]=[x/a for x in A[i]]
        for j in range(len(A)):
            if j!=i and (z:=A[j][c]):
                A[j]=[x-z*y for x,y in zip(A[j],A[i])]
        i+=1;piv.append(c)
    return A,piv

def star():
    words=[x for x in cyc if x[0]==0]
    # Solve the homogeneous system in deviations from uniform. All subsequent tests exact.
    mat=[[int(x[i]==v) for x in words] for i in range(1,4) for v in range(4)]
    A,piv=rref(mat,16)
    free=[j for j in range(16) if j not in piv]; assert len(free)==6
    B=[[Q(j==f) if j in free else -A[piv.index(j)][f] for f in free] for j in range(16)]
    V=set();bases=0
    for idx in combinations(range(16),6):
        T,P=rref([B[j]+[-1] for j in idx],6)
        if len(P)<6:continue
        bases+=1
        sol=[r[-1] for r in T]
        v=tuple((1+sum(a*b for a,b in zip(row,sol)))/16 for row in B)
        if min(v)>=0:
            assert sum(v)==1 and all(sum(k*t for k,t in zip(row,v))==Q(1,4) for row in mat)
            V.add(v)
    hist=Counter(tuple(sorted(p for p in v if p)) for v in V)
    assert hist=={(Q(1,8),)*6+(Q(1,4),):16,(Q(1,8),)*8:12}
    assert min(map(entropy,V))==2.75
    return dict(bases_checked=comb(16,6),independent_bases=bases,
                vertices=[[int(8*a) for a in row] for row in sorted(V)],
                mass_denominator=8,minimum_entropy=2.75,minimum_support=7)

def coloring(G):
    # Relabel to C4 or triangle, never change a physical answer.
    for perm in permutations(range(4)):
        A={tuple(sorted((perm.index(i),perm.index(j)))) for i,j in G}
        if all((i-j)%2 for i,j in A): return perm,0
        if all(j<3 for i,j in A):return perm,1

def mask(x,p,t):
    z=view(x,p)
    return cyclic(z), ((z[1]>>1)^(z[3]&1)) if t else (z[1]+z[3])%2

def menus():
    hist=Counter()
    for i in range(1,7):
        for G in combinations(edges,i):
            c=coloring(G)
            d=max(sum(a in e for e in G) for a in range(4))
            assert bool(c)==(d<=2)
            if c:
                hist['no_star']+=1
                for e in G:assert len({(mask(x,*c),view(x,e)) for x in cyc})==64
            else:
                hist['star']+=1
    # Two complementary archives. An unobserved first bit is common to all words.
    f=(0,1);g=(2,3)
    perm=(0,1,2,3)
    # Condition explicitly on the first two public high bits and the low-bit difference.
    records={}
    for chosen in [[f],[g],[f,g]]:
        groups={}
        for x,y in product(cyc,repeat=2):
            a,u=mask(x,perm,0); b,v=mask(y,perm,0)
            h=(a,b,u^v,tuple(view(x,e) for e in chosen))
            groups.setdefault(h,[]).append(y)
        valid=[flat(xs,[1]*len(xs)) for xs in groups.values()]
        assert all(v==(len(chosen)==1) for v in valid)
        records[str(chosen)]={'cells':len(groups),'cell_size':len(next(iter(groups.values()))),'flat':sum(valid)}
    return {**hist,'receivers':records}

def schedule(T,edges):
    graph=[(i,i+1,0) for i in range(T)]+edges
    dist=[0]*(T+1)
    for j in range(1,T+1):dist[j]=max(dist[i]+w for i,k,w in graph if k==j)
    return dist

def calendar():
    # Tiny exhaustive marker allocations independent of the longest-path recurrence.
    count=0
    for levels in product([0,2,4,5],repeat=3):
        tasks=[(i,i+1,w) for i,w in enumerate(levels) if w in (2,4,5)]+[(i,3,5) for i in range(3)]
        d=schedule(3,tasks)
        candidates=((0,a,b,c) for a in range(6) for b in range(a,11) for c in range(b,16))
        opt=min(r[3] for r in candidates if all(r[j]-r[i]>=w for i,j,w in tasks))
        assert d[-1]==opt;count+=1
    n=8
    sets={'deferred':[(i,min(n,i+2),5) for i in range(n)]+[(i,i+1,4) for i in range(n)],
          'two_immediate':[(i,min(n,i+2),5) for i in range(n)]+[(i,i+1,5 if i in (1,5) else 4) for i in range(n)],
          'unannounced':[(i,i+1,5) for i in range(n)]}
    tables={k:schedule(n,T) for k,T in sets.items()}
    assert [t[-1] for t in tables.values()]==[33,35,40]
    return {'schedules':tables,'small_instances':count}
def run():
    m=menus();s=star();c=calendar();save('routing',{'menus':m,'star':s,'deadlines':c})
    print('Menus',m['no_star'],'without a star and',m['star'],'with a star. Star vertices',len(s['vertices']),'deadline instances',c['small_instances'])

if __name__=='__main__':run()
