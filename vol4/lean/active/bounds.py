"""Exact integer decisions for fixed 008 scalar readouts. No optimization over
sensor functions. Fractions certify each endpoint and the adjacent threshold."""
from fractions import Fraction as Q
from collections import defaultdict
from pathlib import Path
import math,gzip,csv
if not __debug__:raise RuntimeError('Run without -O')
root=Path(__file__).resolve().parent
out=root/'results';out.mkdir(exist_ok=True)
EPS=(44,45,50)
def write(name,rows):
    with (out/(name+'.csv')).open('w',encoding='utf8',newline='') as f:
        w=csv.DictWriter(f,fieldnames=list(rows[0]))
        w.writeheader();w.writerows(rows)
def load_data():
    data=defaultdict(list)
    with gzip.open(root/'data'/'steps8.csv.gz','rt',encoding='utf8') as f:
        for r in list(csv.reader(f))[1:]:data[r[0]].append(tuple(map(int,r[1:])))
    assert len(data)==20 and sum(map(len,data.values()))==18081
    assert len({r[0] for rows in data.values() for r in rows})==2009
    return dict(data)
def read008():
    with gzip.open(root/'data'/'limits008.csv.gz','rt',encoding='utf8') as f:
        return {(r['env'],int(Q(r['epsilon'])*100)):r for r in csv.DictReader(f)}
def gram_stats(groups):
    # Input has no F:E alignment. Each element is (stage,slot,K,sorted F,sorted E).
    means=defaultdict(lambda:[0,0,0,0]);ss=[0,0,0];kf=ke=0
    for stage,slot,k,x,y in groups:
        assert len(x)==len(y)>0
        n=len(x)
        a,b=sum(x),sum(y)
        for j,m in enumerate((n,k*n,a,b)):means[stage,slot][j]+=m
        ss[0]+=n*k*k;ss[1]+=sum(z*z for z in x);ss[2]+=sum(z*z for z in y)
        kf+=k*a;ke+=k*b
    base=Q(0)
    for n,k,x,y in means.values():
        for j,u in enumerate((k,x,y)):ss[j]-=Q(u*u,n)
        kf-=Q(k*x,n);ke-=Q(k*y,n);base+=Q(x*y,n)
    assert min(ss)>0
    return (kf,ss[0]*ss[1]),(ke,ss[0]*ss[2]),base,ss[1]*ss[2]
def rho(x):return float(x[0])/math.sqrt(float(x[1]))
def enclose_rho(z):
    a,s=z
    # Integer square root of T^2 a^2/s gives a rational outer interval.
    T=10**16
    w=(T*a)**2/s
    k=math.isqrt(w.numerator//w.denominator)
    if a>=0:return Q(k,T),Q(k+1,T)
    return Q(-k-1,T),Q(-k,T)
def score_interval(a,b,c):
    # Supporting plane bound for the minimum of w'G w on a simplex.
    # G is the Gram of a feasible fractional completion in this use.
    A,B,C=map(enclose_rho,(a,b,c))
    r,s,t=A[0],B[0],C[0]
    adj=[(1-s)*(1+s-r-t),(1-t)*(1+t-r-s),(1-r)*(1+r-s-t)]
    pts=[[1,1,0],[1,0,1],[0,1,1]]
    if min(adj)>0:pts.append(adj)
    lower=Q(0);upper=Q(1)
    for x in pts:
        i,j,k=[Q(u,sum(x)) if type(u)==int else u/sum(x) for u in x]
        high=i*i+j*j+k*k+2*(i*j*A[1]+j*k*B[1]+k*i*C[1])
        low=2*min(i+j*r+k*t,i*r+j+k*s,i*t+j*s+k)-high
        lower=max(lower,low);upper=min(upper,high)
    assert lower<=upper and upper-lower<Q(1,10**11)
    return lower,upper
def analyze(groups):
    a,b,offset,v=gram_stats(groups)
    lo=sum(sum(i*j for i,j in zip(x,reversed(y))) for _,_,_,x,y in groups)
    hi=sum(sum(i*j for i,j in zip(x,y)) for _,_,_,x,y in groups)
    def edge(raw):return (raw-offset,v)
    cache={}
    def enough(raw,ep):
        if raw not in cache:cache[raw]=score_interval(a,b,edge(raw))
        l,u=cache[raw];bound=(1-Q(ep,200))**2
        assert u<bound or l>bound
        return l>bound
    def request(ep):
        r,s=rho(a),rho(b);q=(1-ep/200)**2
        if min(r,s)<2*q-1:return None
        u=(q-r)/(1-q);z=(q-s)/(1-q)
        w=-1 if u+z<=0 else u*z-math.sqrt(max(0.,(1-u*u)*(1-z*z)))
        return q+(1-q)*w
    cut={};req={}
    for ep in EPS:
        need=request(ep);req[ep]=need
        if enough(lo,ep):c=lo
        elif not enough(hi,ep):c=hi+1
        else:
            L=lo;U=hi
            while U-L>1:
                m=(L+U)//2
                if enough(m,ep):U=m
                else:L=m
            c=U
        if need is not None:
            assert min(hi+1,max(lo,math.ceil(float(offset)+need*math.sqrt(float(v)))))==c
        else:assert c==hi+1
        cut[ep]=c
    return dict(lo=lo,hi=hi,need=cut,request=req,offset=offset,variance=v,
                rho=lambda h:rho(edge(h)),score=lambda h:score_interval(a,b,edge(h)),checked=len(cache))
def verify_prior(info,r,observed,ep):
    assert info['lo']<=observed<=info['hi']
    for h,name in [(info['lo'],'minimum'),(observed,'paired'),(info['hi'],'maximum')]:
        assert abs(info['rho'](h)-float(r[name]))<3e-12
    a=info['request'][ep]
    if a is None:assert r['required']=='edge_failure'
    else:assert abs(a-float(r['required']))<3e-12
    assert (observed>=info['need'][ep])==(r['passed']=='True')
    q='yes' if info['need'][ep]<=info['lo'] else 'no' if info['need'][ep]>info['hi'] else 'depends'
    assert q==r['status']
