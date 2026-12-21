"""Temporal reuse. Enumerate the histories of the stream, then compare
with the full posterior operator and exact rational transfer formulas.
"""
from fractions import Fraction as F
from itertools import product,combinations
from collections import defaultdict,Counter
from math import log2,log,ceil,floor
from pathlib import Path
import numpy as np,json
from ledger import matching
if not __debug__:raise RuntimeError('Do not disable assertions.')
ROOT=Path(__file__).resolve().parents[1]
L=6
DIG=range(L)

def psi(x):
    k=int(1/x)
    w=float((x-F(1,k+1))*k*(k+1))
    return w*log2(k)+(1-w)*log2(k+1)

def codebook(M):
    # Each live row gets either a parity tag or a wildcard.
    cands={};probs=Counter();nondouble=set()
    for i,u,prior in product(range(M),DIG,(0,1)):
        a=matching(u,i,L,True);bit=a.index(u)
        flag=F(1) if i//5==0 else (F(1,3) if M==10 else F(int(i//5==1)))
        for pub,weight in ((prior^bit,flag),(-1,1-flag)):
            if not weight:continue
            e=i,a,pub
            if flag==0:nondouble.add((i,u))
            assert cands.setdefault((e,bit),(i,u))==(i,u)
            probs[(a,prior,bit,pub)]+=weight/F(2*M*L)
    for B in combinations(DIG,2):
        for x,y in product(range(2),repeat=2):
            assert probs[(B,x,y,x^y)]==F(2,180)
            assert probs[(B,x,y,-1)]==F(1,180)
    assert len(cands)==(150 if M==10 else 150)
    assert len(nondouble)==(0 if M==10 else 30)
    # Decode all actual raw suffixes, including every carry boundary.
    cases=0;Q=L*M
    for (e,z),(i,u) in cands.items():
        for incoming in range(Q):
            assert (e[0]+incoming//6+(e[1][z]+incoming%6)//6)%M==((6*i+u+incoming)%Q)//6
            cases+=1
    return dict(M=M,total=len(cands),unique_rows=len(nondouble),suffixes=cases)

def key(row):
    x=0
    for y in row:x=L*x+y
    return x

def prefix(d):
    # The whole record formed from iid cumulative digits, each with
    # a uniform second choice. The public tag has three possible values.
    # Condition on B and the link symbols. All legal endpoint paths
    # in each such record have the same weight.
    patterns=defaultdict(list)
    for z in product(range(2),repeat=d):
        for f in product([0,1],repeat=d-1):
            tag=tuple((z[k]^z[k+1]) if fl else -1 for k,fl in enumerate(f))
            patterns[tag].append(z)
    D=L**d;B=list(combinations(DIG,2))
    Z=np.zeros((D,D),dtype=np.int64)
    hidden=Counter()
    for tags,paths in patterns.items():
        independent=tags.count(-1)
        K=len(paths)
        assert K==2**(1+independent)
        mass=2**(d-1-independent)*K
        hidden[1+independent]+=mass
        for b in product(B,repeat=d):
            labels=[key(tuple(B0[j] for B0,j in zip(b,z))) for z in paths]
            Z[np.ix_(labels,labels)]+=mass*4**d//(K*K)
    n=int(Z.sum())
    assert n==4**d*len(B)**d*2**d*3**(d-1)
    h=F(sum(k*v for k,v in hidden.items()),sum(hidden.values()))
    assert h==1+F(d-1,3)
    assert np.ptp(Z.sum(1))==0 and n%D==0
    vals=np.linalg.eigvalsh(Z/(n//D)-1/D)
    # Test the entire transfer matrix entry by entry, not just its lead.
    K=np.zeros_like(Z,dtype=object)
    for signs in product((1,-1),repeat=d):
        p=F(1,2)
        A=np.array([[1]],dtype=object)
        for j,z in enumerate(signs):
            if j:p*=F(5 if signs[j-1]==z else 1,6)
            I=np.eye(L,dtype=int)
            A=np.kron(A,I if z==1 else (1-I))
        K+=A*(p/F(5)**signs.count(-1))
    assert np.array_equal(K*(n//D),Z)
    assert abs(vals[-1]-.4)<1.e-11
    return dict(d=d,cells=len(B)**d*len(patterns),symbols=D,hidden=str(h),
                entropy_hist={str(k):str(F(v,sum(hidden.values()))) for k,v in hidden.items()},
                lead=float(vals[-1]),smallest=float(vals[0]))

def single_pair(d):
    # A shared index once two histories diverge. Every alternative ordered
    # path, of any divergence depth, must have the same mass.
    D=L**d
    tau=F(1,2)-F(1,4*(D-1))
    q=lambda n:2*(tau+(1-tau)/L**n)-1
    assert 0<q(d)<1
    seen=Counter()
    for fake in product(DIG,repeat=d):
        w=F(1);div=False
        for j,x in enumerate(fake,1):
            if div:w/=L
            elif x==0:w*=q(j)/q(j-1)
            else:
                w*=(1-q(j)/q(j-1))/(L-1)
                div=True
        assert w==(2*(1-tau)/D if div else q(d))
        seen[div]+=w
    assert seen[True]+seen[False]==1
    return dict(d=d,tau=str(tau),h=str(seen[True]),limit=str(1-F(1,D)),
                training_margin=str(F(3,4)*(F(1,2)-tau)))

def trit(d):
    # Enumerate all possible lists, including collisions on all clocks.
    D=L**d
    lead=F(0)
    for m,w in [(2,F(2,5)),(3,F(3,5))]:
        C=np.zeros((D,D),dtype=np.int64)
        for row in product(range(D),repeat=m):
            for u,v in product(row,repeat=2):C[u,v]+=1
        den=m*m*D**(m-1)
        assert np.array_equal(C*m*D,den*(D*np.eye(D,dtype=int)+m-1))
        lead+=w/m
    assert lead==F(2,5)
    return dict(d=d,lead=str(lead),lower=psi(lead+(1-lead)/D),upper=psi(lead))

def stream(d):
    a=F(2,5);c=F(3,5)
    prev,v=1,a
    for k in range(1,d+1):
        if k<=8:
            S=0
            for x in product([-1,1],repeat=k):
                w=F(1,2)
                for j in range(k):
                    if j:w*=F(5 if x[j]==x[j-1] else 1,6)
                    w*=a+x[j]*c
                S+=w
            assert S==v
        assert 0<v<=a
        yield dict(d=k,contiguous=str(v),conditional=1+(k-1)/3,
                   independent=k,strict_inf=1-6.**(-k),trit=psi(a),
                   lower_trit=psi(a+(1-a)/L**k))
        prev,v=v,F(2,3)*v+F(2,15)*prev

def rate(delta):
    tau=F(1,2)-delta
    k=2
    while 2*(1-tau)>delta*L**k:k+=1
    low=(psi(tau+(1-tau)/L**k)-1)/(k-1)
    t=1
    while L**(t+1)-1<=1/(2*delta):t+=1
    v=F(1,L**t-1);assert (1-v)/2<=tau
    a=(1+v*v)/2
    p=(a-tau)/(a*(1-a))
    assert 0<p<=1 and (1-p)*a+p*a*a==tau
    remain=F(1)
    for r in range(t,0,-1):
        change=F(5*6**(r-1),6**r-1)
        assert remain*change/(5*6**(r-1))==v
        remain*=1-change
    assert remain==0
    # Averaging over the actual reset process. Contiguous active blocks.
    x,y=F(1,2),F(1,2)
    for _ in range(32):
        x,y=x,-v*y
        assert 0<=x+y<=tau
        avg=(x+y)/2
        x,y=(1-p)*x+p*avg,(1-p)*y+p*avg
    hi=float(p/t)
    assert 0<low<=hi
    return dict(delta=str(delta),lower_depth=k,block=t,p=str(p),lower=low,upper=hi,
                order=float(delta)/log(1/float(delta)))

def main():
    out=dict(raw=[codebook(m) for m in [10,15]],active=[prefix(d) for d in (1,2,3)],
       exact=[single_pair(d) for d in range(1,6)],three=[trit(d) for d in (1,2)],
       curve=list(stream(48)),rates=[rate(F(1,10*2**n)) for n in range(27)])
    print(out['raw'],out['active'],out['three'],out['rates'][-1])
    (ROOT/'results'/'serial.json').write_text(json.dumps(out,indent=2,allow_nan=False)+'\n',encoding='utf8')

if __name__=='__main__':main()
