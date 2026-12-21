"""Active channel on the 52 allowed words. All policy masses are rational.
The unsymmetrized comparison optimizes one weight for EACH word separately.
"""
import argparse, csv
from collections import defaultdict
from math import log2
from fractions import Fraction as Q
from itertools import product
from model import cyc, edges, family, kind, orient, view, entropy, save, out, np

def Hb(s):
    return entropy([s,1-s])
def time_gap(r):
    if r>=.75:return 9/8+2*(r-.75)
    s=4*r/3
    if s>=.25:return .75*(1.5-(1-s)*log2(3))
    return .75*(1.5-(1-s)*entropy([(0.5-s)/(1-s),.25/(1-s),.25/(1-s)]))
def free_gap(r):
    u=1-r
    if r<=.25:return r
    if r<=.375:return 1-u*Hb(.375/u)
    if r<=.5:return 13/8-u*(1+Hb(.25/u))
    return 13/8-2*u

def overall(a,t,gap):
    return t if t<=1-a else 1-a+a*gap((t-1+a)/a)

def policy_cost(joint,prior):
    # Use all messages, including the identity of the ordered list of coordinates and the full flag.
    def H(q):return entropy(q.values())
    by_message=defaultdict(Q); by_word=defaultdict(Q)
    for (x,msg),p in joint.items():
        assert p>=0 and msg[1]==view(x,msg[0])
        by_message[msg]+=p; by_word[x]+=p
    assert by_word==prior
    assert sum(by_message.values())==1
    return H(prior)+H(by_message)-H(joint),sum(v for (ids,_),v in by_message.items() if len(ids)>2)

def parameters(r):
    a,b=Q(1,2),Q(1,2)
    if r<=Q(1,4):
        m=[Q(1,4)+r,Q(1,4)-r,Q(1,2)-r]
    elif r<=Q(3,8):
        b=Q(3,8)/(2*(Q(5,8)-r))
        m=[(1+2*b)/4,Q(0),(1+2*b)*(Q(3,8)-r)]
    elif r<=Q(1,2):
        a=Q(1,4)/(Q(3,4)-r);b=Q(1)
        m=[1-r,Q(0),Q(0)]
    else:
        a=b=Q(1)
        m=[1-r,Q(0),Q(0)]
    return {'D':Q(1),'A':a,'B':b},dict(zip('UVW',m))

def active_channel(sign,r,export=None):
    assert sign in (-1,1) and isinstance(r,Q) and 0<=r<=1
    prior={x:Q(1+sign*orient(x),64) for x in cyc if orient(x)!=-sign}
    w,m=parameters(r)
    assert sum(m.values())==1-r
    z=max(2*w['A']+2*w['B'],1+2*w['A'],1+2*w['B'])
    joint=defaultdict(Q);rem=prior.copy()
    for e in edges:
        for ij in product(range(4),repeat=2):
            row=[x for x in prior if view(x,e)==ij];t=family(row[0],e)
            den=sum(w[kind(x)] for x in row)
            assert den<=z and (m[t]==0 or den==z)
            for x in row:
                v=m[t]*w[kind(x)]/den/(48 if t=='W' else 24)
                joint[x,(e,ij)]+=v; rem[x]-=v
    for x,v in rem.items():
        assert v>=0 and (v==0 or w[kind(x)]==1)
        joint[x,((0,1,2),x[:3])]+=v
    cost,rate=policy_cost(joint,prior)
    dual=entropy(prior.values())-(1-float(r))*log2(z)+sum(float(v)*log2(w[kind(x)]) for x,v in prior.items())
    assert rate==r and abs(cost-dual)<1e-12 and abs(cost-4-free_gap(float(r)))<1e-12
    if export is not None:
        for (x,(e,vals)),v in sorted(joint.items()):
            if v: export.writerow([sign,''.join(map(str,x)),kind(x),''.join(map(str,e)),''.join(map(str,vals)),str(v/prior[x])])
    return cost-4

def external_channel(sign,r):
    prior={x:Q(1+sign*orient(x),64) for x in cyc if orient(x)!=-sign}
    joint=defaultdict(Q)
    for e in edges:
        for ij in product(range(4),repeat=2):
            row=[x for x in prior if view(x,e)==ij]
            fill=max(Q(0),4*r-3) if len(row)==4 else min(Q(1),4*r/3)
            p=[16*prior[x] for x in row]
            assert sum(p)==1
            # Flatten the unreported mass. A generic pour removes no prior mass until necessary.
            left=1-fill; remaining=len(p)
            u={}
            for i in sorted(range(len(p)),key=p.__getitem__):
                u[i]=min(p[i],left/remaining)
                left-=u[i];remaining-=1
            assert left==0
            for i,x in enumerate(row):
                full=e+(next(k for k in range(4) if k not in e),)
                joint[x,(e,ij)]+=u[i]/96
                joint[x,(full,view(x,full))]+=(p[i]-u[i])/96
    cost,rate=policy_cost(joint,prior)
    assert rate==r and abs(cost-4-time_gap(float(r)))<1e-12
    return cost-4

def numeric(sign,r):
    from scipy.optimize import minimize
    xs=[x for x in cyc if orient(x)!=-sign]
    p=np.array([(1+sign*orient(x))/64 for x in xs])
    A=np.array([[float(view(x,e)==ij) for x in xs] for e in edges for ij in product(range(4),repeat=2)])
    assert A.shape==(96,52)
    # q contains log weights; log normalizer is epigraph coordinate, with 96 row inequalities.
    c=np.r_[-p,1-r]
    def slack(q):
        return q[-1]-np.log(A@np.exp(q[:-1]))
    def jac(q):
        rows=A*np.exp(q[:-1])
        return np.c_[-rows/rows.sum(1)[:,None],np.ones(96)]
    init=np.r_[np.linspace(-.1,-.2,len(xs)),np.log(4)]
    opt=minimize(lambda q:q@c,init,method='SLSQP',jac=lambda q:c,
        bounds=[(-10,0)]*len(xs)+[(-12,4)],constraints={'type':'ineq','fun':slack,'jac':jac},
        options={'ftol':1e-12,'maxiter':500})
    gap=13/8-opt.fun/np.log(2)
    err=abs(gap-free_gap(r))
    assert opt.success and slack(opt.x).min()>-1e-8 and err<1e-8,(sign,r,gap,opt.message)
    return {'sign':sign,'r':r,'gap':round(float(gap),12),'iterations':int(opt.nit),
            'error':float(err),'min_slack':float(slack(opt.x).min())}

def export_table(r):
    dest=out/f'channel_{r.numerator}_of_{r.denominator}.csv'
    with dest.open('w',newline='',encoding='utf8') as f:
        w=csv.writer(f);w.writerow(['early_sign','true_x0abc','class','coordinates','values','conditional_probability'])
        for s in [-1,1]:active_channel(s,r,w)
    return dest

def run():
    with (out/'curves.csv').open('w',encoding='utf8',newline='') as f:
        w=csv.writer(f)
        w.writerow(['early_fraction','full_fraction','independent_extra_bits','fixed_pair_extra_bits','free_pair_extra_bits'])
        for i in range(65):
            r=Q(i,64)
            for s in [-1,1]:
                r1=active_channel(s,r); r2=external_channel(s,r)
                assert float(r)-1e-12<=r1<=r2+1e-12 and r2<=float(r)*13/8+1e-12
            for a in [0,.25,.5,.75,1]:
                w.writerow([a,float(r),float(r)*(1+5*a/8),overall(a,float(r),time_gap),overall(a,float(r),free_gap)])
    nums=[numeric(s,i/32) for s in [-1,1] for i in (0,2,7,8,9,10,11,12,13,14,15,16,17,24,31,32)]
    save('active_dual',{'solves':nums,'max_error':max(t['error'] for t in nums)})
    print('260 exact conditional channels, 325 cost triples and',len(nums),'individual 52-word dual optimizations. Max error',max(t['error'] for t in nums))
    for r in [Q(1,4),Q(5,16),Q(7,16),Q(1,2)]:export_table(r)

if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--rate',type=Q,help='Export one additional free policy at the requested r, e.g. 5/16.')
    par=parser.parse_args()
    if par.rate is None:run()
    elif 0<=par.rate<=1:print(export_table(par.rate))
    else:parser.error('rate must be in [0,1]')
