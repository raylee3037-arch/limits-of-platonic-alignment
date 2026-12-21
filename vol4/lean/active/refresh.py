"""Sharp coverage and pulse budgets in the balanced model.
python -B refresh.py examples/pulses.json    -> print a design without editing tables
python -B refresh.py                         -> reproduce three CSVs
Terms are exact fractions. All pulse counts below are per measured pair, not totals.
"""
import json,sys
from pathlib import Path
from fractions import Fraction as F
from math import ceil,prod
from decide import root,rat,encode
from bounds import write
if not __debug__:raise RuntimeError('Run without -O')
T=F(37763,80000)
assert T==(3*(2*(1-F(1,20))**2-1)**2-1)/2
def gap(t,g,b):
    assert 0<g<=min(t,1-t) and 0<=b<=1
    return 1-b-(t-g),1-(t+g)
def log_near(x,n=20):
    # range [1,2], log(x) = 2 atanh((x-1)/(x+1)); bound the positive tail.
    assert 1<=x<=2
    z=(x-1)/(x+1)
    s=sum(2*z**i/i for i in range(1,2*n,2))
    return s,s+2*z**(2*n+1)/((2*n+1)*(1-z*z))
def log_bounds(x):
    assert x>=1
    if x==1:return F(0),F(0)
    k=x.numerator.bit_length()-x.denominator.bit_length()
    if x<2**k:k-=1
    a,b=log_near(x/2**k)
    c,d=log_near(F(2))
    return a+k*c,b+k*d
def polyval(p,x):
    return sum(u*x**j for j,u in enumerate(p))
def polynomial(k,a):
    # Coefficients in the power basis of Chebyshev T_k(2x/a-1)
    r=[F(1)];p=[F(-1),2/a]
    for _ in range(1,k):
        q=[F(0)]*(len(p)+1)
        for j,v in enumerate(p):q[j]-=2*v;q[j+1]+=4*v/a
        for j,v in enumerate(r):q[j]-=v
        r,p=p,q
    return p
def make_design(P,N,a,k,fixed):
    p=([-F(1)]+[F(0)]*(k-1)+[2/a**k]) if fixed else polynomial(k,a)
    assert polyval(p,F(0)) in {-1,1} and polyval(p,a)==1
    A=sum(p);M=sum(map(abs,p[1:]));d=(P-N)*A-(P+N)
    assert A>=1 and M>0
    if fixed:assert (d>0)==(a**k*P<P-N)
    return p,A,M,d
def least(P,N,a):
    # add a power without computing coefficients
    if P<=N:return None,None
    k=1;r=a
    while r*P>=P-N:k+=1;r*=a
    j=1;z=2/a-1;c,d=F(1),z
    while d*(P-N)<=P+N:j+=1;c,d=d,2*z*d-c
    assert j<=k
    return j,k
def plan(o):
    t,g,b,a,alpha=(rat(o[v]) for v in ['cut','margin','missing','retention','alpha'])
    if not (0<t<1 and 0<g<=min(t,1-t) and 0<=b<=1 and 0<a<1 and 0<alpha<F(1,2)):
        raise ValueError('cut, margin, missing, retention or alpha out of range')
    P,N=gap(t,g,b)
    if P<=N:return dict(status='blind_area_too_large',missing=b,maximum_exclusive=2*g)
    depth,fixed=least(P,N,a)
    out=dict(status='separated',varying_min_depth=depth,fixed_min_depth=fixed,
             cap_positive_exclusive=(P-N)/P,cap_signed_exclusive=(P-N)/(P+N))
    for key,k in [('varying',depth),('fixed',fixed)]:
        p,A,M,d=make_design(P,N,a,k,key=='fixed')
        assert d>0
        # Direct, uniform, full matching on the normalized domain for the scalar sample bound.
        # A randomized level is drawn with probability |p_k|/M, then the signed product recorded.
        threshold=((1-b-P)*A+P+(1-b-N)*A-N)/2
        mix=[abs(x)/M for x in p[1:]]
        cost=sum((j+1)*x for j,x in enumerate(mix))
        limit=ceil(8*log_bounds(1/alpha)[1]*(M/d)**2)
        out[key]=dict(coefficients=p,probabilities=mix,average_pulses=cost,test_threshold=threshold,
                      normalized_gap=d/M,sufficient_pairs_direct_one_mode=limit,
                      maximum_total_pulses_for_this_bound=limit*k)
    return encode(out)

def endpoints():
    rows=[]
    for g in [F(1,32),F(1,8),F(3,8)]:
        for b in [F(0),g,3*g/2,2*g,3*g/2+g, F(1)]:
            P,N=gap(T,g,b)
            for signed in [False,True]:
                cut=(P-N)/(P+int(signed)*N) if P>N else F(0)
                for eta in sorted({F(0),cut/2,cut,(cut+1)/2,F(1)}):
                    plus=eta;minus=eta if signed else F(0)
                    can=P>N and plus*P+minus*N<P-N
                    assert can==(eta<cut)
                    if P>N and not can:
                        x=min(P-N,plus*P);y=P-N-x
                        assert 0<=x<=plus*P and 0<=y<=minus*N
                        # ternary conditional means +1,0,-1; defects only on the zero part
                        assert T-g+x==T+g-b-y
                        assert 0<=1-b-P<=1-b and 0<=1-b-N<=1-b
                    rows.append(dict(t=T,gamma=g,missing=b,signed=int(signed),eta=eta,
                                     allowed_below=cut,can=int(can),
                                     gap=P-N-plus*P-minus*N if P>N else '',
                                     cause='blind' if P<=N else 'pass' if can else 'residual'))
    write('reset_budget',rows)
def menus():
    rows=[]
    # Validate the interpolation obstruction using exact rational nodes for degrees 1,2,3.
    nodes={1:[F(0),F(1)],2:[F(0),F(1,2),F(1)],3:[F(0),F(1,4),F(3,4),F(1)]}
    for a in [F(1,4),F(1,2),F(3,4),F(9,10),F(99,100)]:
        for g in [F(1,64),F(1,32),F(1,8)]:
            for b in [F(0),g,2*g]:
                P,N=gap(T,g,b)
                depth,single=least(P,N,a)
                if P<=N:
                    rows.append(dict(t=T,gamma=g,missing=b,retention=a,varying_min='',fixed_min='',
                        scheme='none',k='',A='',separation='',slope='',possible=0,interpolation_check='blind'))
                    continue
                for fixed,d in [(False,depth),(True,single)]:
                    for k in sorted({1,2,3,d,max(1,d-1)}):
                        p,A,M,sep=make_design(P,N,a,k,fixed)
                        assert (k>=d)==(sep>0)
                        note=''
                        if fixed or k in nodes:
                            z=[F(0),a] if fixed else [v*a for v in nodes[k]]
                            # Interpolate separately in x^k for a single level
                            r=[x**k for x in z] if fixed else z
                            w=[prod((1-y)/(x-y) for y in r if x!=y) for x in r]
                            assert sum(w)==1 and sum(map(abs,w))==A
                            assert all(polyval(p,x)==(1 if u>0 else -1) for x,u in zip(z,w))
                            indices=[0,k] if fixed else list(range(k+1))
                            for i in indices:assert sum(v*x**i for x,v in zip(z,w))==1
                            if sep<=0:
                                slack=-sep/2
                                left=[(P-N)*max(u,0) for u in w]
                                right=[(P-N)*max(-u,0) for u in w]
                                left[0]+=slack;right[0]+=slack
                                assert sum(left)==P and sum(right)==N and min(left+right)>=0
                                for i in indices:
                                    assert 1-b-P+sum(u*x**i for u,x in zip(left,z))==1-b-N+sum(u*x**i for u,x in zip(right,z))
                                note='equal laws'
                            else:note='dual weights'
                        rows.append(dict(t=T,gamma=g,missing=b,retention=a,varying_min=depth,fixed_min=single,
                           scheme='fixed' if fixed else 'mix',k=k,A=A,separation=sep,slope=M,possible=int(sep>0),
                           interpolation_check=note))
    write('pulses',rows)
def hard_pair():
    g=F(1,32);a=F(1,2);lo=T-g;hi=T+g
    P,N=gap(T,g,F(0))
    s=F(71737,192000);d=F(263,1920000)
    assert 0<s<P and 0<N<1
    z=F(1,4)
    rows=[]
    for k in [1,2]:
        x=lo+s*a**k;y=hi+N*z**k
        assert x-y==(-1)**(k+1)*d
        # The two signs have zero mean. Their joint law is uniform
        # within each of the two product classes.
        left=[(1+x)/4,(1-x)/4,(1-x)/4,(1+x)/4]
        right=[(1+y)/4,(1-y)/4,(1-y)/4,(1+y)/4]
        assert sum(left)==sum(right)==1
        A=sum(root(i*j)[0] for i,j in zip(left,right))
        B=sum(root(i*j)[1] for i,j in zip(left,right))
        assert 0<A<=B<1 and B-A<=F(4,10**24)
        rows.append((k,x,y,A,B))
    p,A,M,sep=make_design(P,N,a,2,False)
    assert p==[1,-16,32] and A==17 and M==48 and sep==M*d
    assert 1-16*rows[0][1]+32*rows[1][1]==A*lo+P
    assert 1-16*rows[0][2]+32*rows[1][2]==A*hi-N
    a0=min(j[3] for j in rows);a1=min(j[4] for j in rows)
    reports=[]
    for alpha in [F(1,100),F(1,20),F(1,10)]:
        scale=log_bounds(1/(4*alpha*(1-alpha)))
        lb=scale[0]/(2*log_bounds(1/a0)[1]);lb1=scale[1]/(2*log_bounds(1/a1)[0])
        assert ceil(lb)==ceil(lb1)
        alg=plan(dict(cut=str(T),margin=str(g),missing=0,retention='1/2',alpha=str(alpha)))
        assert alg['varying_min_depth']==2 and alg['fixed_min_depth']==4
        bound=[alg[x]['sufficient_pairs_direct_one_mode'] for x in ['varying','fixed']]
        assert bound[1]<ceil(lb)<bound[0]
        pin=2*(1-2*alpha)**2*(1-rows[0][2]**2)/d**2
        assert pin<lb
        for k,x,y,r,v in rows:
            reports.append(dict(alpha=alpha,k=k,low=x,high=y,difference=x-y,affinity_lower=r,affinity_upper=v,
                pinsker_lower=ceil(pin),affinity_necessary=ceil(lb),mix_sufficient=bound[0],fixed4_sufficient=bound[1]))
        print('alpha',alpha,'2 pulse required',ceil(lb),'sufficient',bound[0],'4 pulse sufficient',bound[1])
    write('pulse_witness',reports)
if __name__=='__main__':
    if len(sys.argv)==2:
        o=json.loads(Path(sys.argv[1]).read_text(encoding='utf-8-sig'))
        print(json.dumps(encode(plan(o)),indent=2))
    elif len(sys.argv)==1:
        endpoints();menus();hard_pair()
    else:raise SystemExit(__doc__)
