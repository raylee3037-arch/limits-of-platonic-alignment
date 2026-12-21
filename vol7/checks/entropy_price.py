"""Independent posterior and mode-set enumeration for the binary sensor,
plus the exact integer price recursion. No generic continuous optimizer.
The small table checks use all posterior supports, not just subcubes.
"""
from functools import lru_cache
from fractions import Fraction as F
from itertools import combinations,product
from math import log2
from collections import Counter
from pathlib import Path
from parity import ch
import json
ROOT=Path(__file__).resolve().parents[1]
if not __debug__:raise RuntimeError("Run without -O")

def linear_solve(matrix,target):
    """Exact elimination. A singular set of columns is discarded."""
    n=len(matrix[0]);m=len(matrix)
    if n>m:return None
    M=[list(map(F,row))+[F(t)] for row,t in zip(matrix,target)]
    for c in range(n):
        i=next((i for i in range(c,m) if M[i][c]),None)
        if i is None:return None
        M[i],M[c]=M[c],M[i]
        M[c]=[a/M[c][c] for a in M[c]]
        for j in range(m):
            if j!=c and (u:=M[j][c]):M[j]=[a-u*b for a,b in zip(M[j],M[c])]
    if any(row[-1] for row in M[n:]):return None
    return [row[-1] for row in M[:n]]

def optimum(L,settings):
    # The posterior minima are attainable as experiments with an
    # unrestricted tag by publishing a translate of a fixed support.
    # The mean of translated posteriors is uniform. Translation multiplies
    # each sign coefficient by a sign, preserving every objective.
    # For each minimum there is a translate whose support contains zero.
    best={};dimension=len(settings);count=0;ext=[]
    for n in range(1,min(L,dimension+1)+1):
        for u in combinations(range(1,L),n-1):
            X=(0,)+u
            vals=[[ch(m,x) for x in X] for m in settings]
            gr=[[sum(row[i]*row[j] for row in vals) for j in range(n)] for i in range(n)]
            # On its relative interior, the optimum has this support and
            # its gradient is constant. Dependent columns can be collapsed
            # while preserving the entire vector of mode means.
            M=[row+[-1] for row in gr]+[[1]*n+[0]]
            val=linear_solve(M,[0]*n+[1]);count+=1
            if not val or min(val[:-1])<=0:continue
            v=val[:-1]
            energy=sum(sum(a*b for a,b in zip(row,v))**2 for row in vals)
            assert energy==val[-1] and sum(v)==1
            best[n]=min(best.get(n,F(L)),energy)
            if energy==0:
                # These are all vertices of the zero-response polytope
                # up to translation, because the augmented columns are
                # then independent. Entropy is concave.
                H=-sum(float(a)*log2(float(a)) for a in v)
                ext.append((H,n,X,tuple(v)))
    cost={r:min(t for n,t in best.items() if n<=2**r) for r in range(L.bit_length())}
    h={r:min((a for a,n,_,_ in ext if n<=2**r),default=float('inf')) for r in cost}
    assert ext
    # Independent exact check of the support of every vertex in Fourier
    # space against the jump, and the group constraints.
    for value,n,X,v in ext:
        support=sum(any([sum(ch(m,x)*a for a,x in zip(v,X))]) for m in range(L))
        assert (2**int(value+1e-10))*support>=L
    return cost,h,count,len(ext),max(max(v).denominator for _,_,_,v in ext)

def covers(n):
    if n==0:yield ();return
    for P in covers(n-1):
        yield P+((n,),)
        for j in range(len(P)):yield P[:j]+(P[j]+(n,),)+P[j+1:]
@lru_cache(None)
def trees(n,p):
    if n==1:return ((0,),)
    if n>2**p:return ()
    return tuple(sorted(set(tuple(sorted(t+1 for t in a+b)) for k in range(1,n//2+1)
                         for a in trees(k,p-1) for b in trees(n-k,p-1))))
def expected_depth(weights,p):
    return min(sum(a*b for a,b in zip(sorted(weights,reverse=True),lens)) for lens in trees(len(weights),p))

def price(d,p,r,alpha=0,amin=1):
    """Expected cost for all deterministic or randomized releases with
    integer state widths. Unnormalized weights are counts of settings.
    l is a depth, the used slots in the recursion are prefix-code slots.
    """
    alpha=F(alpha);a=max(1,amin)
    @lru_cache(None)
    def rec(t,u,prev):
        if t<=0:return F(0),()
        if t>u*r:return None
        best=None
        for h in range(a,min(r,max(t,a))+1):
            w=(1<<t)-(1<<max(t-h,0))
            for l in range(prev,p+1):
                tokens=1<<(p-l)
                if tokens>u:continue
                child=rec(t-h,u-tokens,l)
                if child is None:continue
                cand=(w*(h+alpha*l)+child[0],((h,l,w),)+child[1])
                if best is None or cand<best:best=cand
        return best
    C=rec(d,1<<p,0)
    if C is None:return C
    g,plan=C
    assert sum(x[2] for x in plan)==2**d-1
    assert sum(1<<(p-l) for h,l,w in plan)<=2**p
    assert all(a<=h<=r for h,_,_ in plan)
    assert all(q[2]>=t[2] for q,t in zip(plan,plan[1:]))
    return (g/(2**d-1),plan)

def scan(d):
    L=2**d;opt={};checks=vertices=0;den=1
    for n in range(1,L):
        for A in combinations(range(1,L),n):
            c,h,count,t,D=optimum(L,A);opt[A]=(c,h)
            checks+=count;vertices+=t;den=max(D,den)
    groups=list(covers(L-1));results=[]
    for p in range(d+1):
        opts=[(G,expected_depth(tuple(map(len,G)),p)) for G in groups if len(G)<=2**p]
        for r in range(d+1):
            v=min(sum(opt[A][0][r] for A in G) for G,_ in opts)
            assert v==2**max(0,d-r*2**p)-1
            for a in [F(0),F(1,5),F(1,2),F(2),F(5)]:
                b=min((sum(opt[A][1][r]*len(A) for A in G)+t*float(a))/(L-1) for G,t in opts)
                C=price(d,p,r,a)
                if C is None:assert b==float('inf')
                else:assert abs(b-float(C[0]))<1e-10,(d,p,r,a,b,C)
                results.append(dict(d=d,r=r,p=p,alpha=str(a),numerator=str(v),
                    count_partitions=len(opts),optimum=str(C[0]) if C else 'infeasible'))
    return dict(d=d,settings=L-1,subsets=len(opt),supports_with_origin=checks,
        partitions=len(groups),vertices_with_origin=vertices,largest_denominator=den,results=results)
def illustrate():
    tab=[]
    for p in range(4):
        for cap in sorted({64,32,16,8}):
            for a in [F(0),F(1,2),F(4),F(10)]:
                z=price(64,p,cap,a)
                if z:
                    w,T=z
                    tab.append(dict(p=p,cap=cap,d=64,alpha=str(a),exact=str(w),
                      mean_storage=sum(h*n for h,l,n in T)/(2**64-1),
                      mean_probes=sum(l*n for h,l,n in T)/(2**64-1),
                      pattern=[list(t) for t in T]))
                    if not a and cap==64:print('p',p,float(w),T)
    for d in [8,16,32,64,100,128,256,1024]:
        v=find_one(d)
        tab.append(dict(d=d,p=1,cap=d,alpha='0',exact=str(v[0]),first=v[1]))
        if d<=128:assert float(price(d,1,d)[0])==float(v[0])
    return tab
def find_one(d):
    return min((F(k)+F((d-2*k)*(2**(d-k)-1),2**d-1),k) for k in range(1,d//2+1))
def code_lengths():
    # Independent enumeration of full trees and all assignments of leaf
    # sizes. Cap and minimum public width are varied together.
    count=0
    for d in range(2,9):
        for p in range(3):
            for r in range(1,d+1):
                for amin in sorted({1,min(r,2),r}):
                    for a in [F(0),F(1,7),F(2)]:
                        best=None
                        for n in range(1,2**p+1):
                            if n*r<d:continue
                            for u in product(range(amin,r+1),repeat=n):
                                if not sum(u[:-1])<d<=sum(u):continue
                                t=d;masses=[]
                                for h in u:
                                    masses.append(2**t-2**max(0,t-h));t-=h
                                g=(sum(x*y for x,y in zip(masses,u))+
                                   a*expected_depth(masses,p))/(2**d-1)
                                best=g if best is None else min(best,g)
                        C=price(d,p,r,a,amin);count+=1
                        assert best==(C[0] if C else None)
    return count
def main():
    small=[scan(d) for d in [1,2,3]]
    for row in small:print({k:v for k,v in row.items() if k!='results'},flush=True)
    C=code_lengths();print('Independent trees and width tables',C)
    report=dict(small=small,tree_comparisons=C,costs=illustrate())
    (ROOT/'results'/'entropy_price.json').write_text(json.dumps(report,indent=2)+'\n',encoding='utf8')
if __name__=='__main__':main()
