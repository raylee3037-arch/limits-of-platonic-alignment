"""Four low states, two high states. Exact certificates for policy width six.
SciPy is not needed for replay. Spectral dual witnesses were found by a
numerical search, simplified, then verified here over fractions and all vertices.
"""
from fractions import Fraction as F
from itertools import product,permutations,combinations
from pathlib import Path
from collections import Counter
from math import sqrt,exp,log
import json, numpy as np
if not __debug__:raise RuntimeError("Run without -O")
ROOT=Path(__file__).resolve().parents[1]
V=range(4)
EDGES=list(combinations(V,2))
FIXED={
 (1,0,0,0):((12,12,11,11), [(1,(1,2,-4,1)),(1,(1,2,1,-4))]),
 (1,0,0,1):((14,10,9,9), [(1,(0,1,-2,1)),(1,(1,-2,4,-3)),(1,(1,1,-1,-1)),
                              (1,(2,-1,3,-4)),(1,(3,2,-1,-4))]),
 (1,0,0,2):((12,8,14,10), [(1,(2,3,-2,-3)),(1,(3,2,-1,-4))]),
 (1,0,3,2):((12,12,12,12), [(1,(1,1,-1,-1))]),
 (1,2,0,0):((12,10,10,13), [(6,(1,-3,-2,4)),(1,(1,-3,2,0)),(1,(1,-3,4,-2))])}
CYCLE=(1,2,3,0)


def assign(f,p):
    # Rows are U, columns are public unordered pairs of possible U.
    # The deterministic high value leads to f[u]. The other is split
    # in proportion p[u] towards the smaller remaining neighbour.
    a=np.full((4,6),F(0),dtype=object)
    for u in V:
        x,y=sorted(set(V)-{u,f[u]})
        for j,q in zip([f[u],x,y],[1,p[u],1-p[u]]):
            a[u,EDGES.index(tuple(sorted((u,j))))]=q*F(1,2)
    assert (a.sum(1)==1).all()
    return a


def norm2(g):return sum(z*z for z in g)


def test(w,g,h):
    # Conditional mean is a supremum of these affine lower bounds.
    return sum(2*h*(g@w)-h*h*w.sum(0))/norm2(g)


def orbits():
    perm=list(permutations(V))
    labels=Counter()
    for f in product(*[[j for j in V if i!=j] for i in V]):
        rep=min(tuple(q[f[q.index(u)]] for u in V) for q in perm)
        labels[rep]+=1
    assert sum(labels.values())==81 and set(labels)==set(FIXED)|{CYCLE}
    return {''.join(map(str,k)):v for k,v in sorted(labels.items())}


def duals():
    for f,(p,tests) in FIXED.items():
        anchor=assign(f,[F(i,24) for i in p])
        out=[]
        for weight,g in tests:
            assert sum(g)==0 and weight>0 and norm2(g)>0
            g=np.asarray(g,dtype=object)
            out.append((weight,g,(g@anchor)/anchor.sum(0)))
        vals=[]
        for vertex in product((0,1),repeat=4):
            w=assign(f,vertex)
            v=sum(k*test(w,g,h) for k,g,h in out)/sum(k for k,_,_ in out)
            assert v>F(5,12)
            vals.append(v)
        yield dict(arrows=f,p_over_24=p,contrasts=tests,
                   vertex_values=[str(v) for v in vals],minimum=str(min(vals)),decimal=float(min(vals)))


def partitions(items):
    # All unordered partitions with cell sizes <= 2.
    if not items:
        yield []
        return
    for p in partitions(items[1:]):yield [(items[0],)]+p
    for k in range(1,len(items)):
        for p in partitions(items[1:k]+items[k+1:]):yield [(items[0],items[k])]+p


def posterior(P):
    a=np.asarray(P,dtype=float)
    keep=a.sum(0)>0
    K=(a[:,keep]/a[:,keep].sum(0))@a[:,keep].T
    eig,vec=np.linalg.eigh(K-np.ones((4,4))/4)
    return K,eig,vec


def deterministic():
    best=1;h=Counter()
    for part in partitions(list(range(8))):
        P=np.zeros((4,len(part)))
        for j,block in enumerate(part):
            for x in block:P[x%4,j]+=.5
        _,d,_=posterior(P)
        assert d[-1]>.5-1e-12
        best=min(best,float(d[-1]));h[len(part)]+=1
    assert sum(h.values())==764 and abs(best-.5)<1e-12
    # b=3,e=3, deterministic assignment of the 8 states.
    P=np.array([[1,1,0],[1,1,0],[1,0,1],[0,1,1]],dtype=float)/2
    assert all(abs(x)==0 or 0<x<=3 for x in 2*P.sum(0))
    _,d,_=posterior(P)
    np.testing.assert_allclose(d,[0,0,1/6,1/3],atol=1e-12)
    pairs=[(2,6),(3,3),(4,2),(8,1)]
    return dict(hist=dict(h),best=float(best),three_by_three=d.tolist(),
                pareto_b_e=pairs,private_premium_one=[e*b*b for b,e in pairs])


def cycle(p):
    w=np.full((4,6),F(0),dtype=object)
    for u in V:
        for hop,t in ((1,F(1,2)),(-1,p/2),(2,(1-p)/2)):
            z=(u+hop)%4
            w[u,EDGES.index(tuple(sorted((u,z))))]=t
    return w


def cycle_certificate():
    out=[]
    for p in (F(1,3),F(7,17),F(5,12),F(1,2),F(2,3)):
        w=cycle(p)
        K=(w/w.sum(0))@w.T
        x=(1-p)/(1+p)
        y=(1+p*p)/(2*(1+p))
        for g,score in [([1,1,1,1],F(1)),([1,-1,1,-1],x),([1,0,-1,0],y),([0,1,0,-1],y)]:
            assert np.array_equal(K@np.array(g,dtype=object),np.array(g,dtype=object)*score)
        limit=max(x,y)
        assert (limit<F(5,12))==(F(7,17)<p<F(1,2))
        out.append(dict(p=str(p),scores=[str(x),str(y),str(y)],margin=str(F(5,12)-limit),
                  correct_side=limit<F(5,12)))
    return out


def plan(steps=8192):
    # No oracle interval used for the updates. Per-row posterior update on
    # feasible actions. Average ties in the top eigenspace; its basis is arbitrary.
    # All 4 rows have the same two conditional choices by rotational symmetry.
    # Only high 1 varies, high 0 is fixed to the clockwise neighbour.
    p=.5
    average=0.
    bound=0.
    seen=None;save=[]
    lo=np.array([EDGES.index(tuple(sorted((u,(u-1)%4)))) for u in V])
    hi=np.array([EDGES.index(tuple(sorted((u,(u+2)%4)))) for u in V])
    for k in range(1,steps+1):
        w=np.array(cycle(p),dtype=float)
        average+=(p-average)/k
        K,ev,_=posterior(w)
        # A fixed real Fourier basis resolves eigenspace sensitivity near
        # a coincident eigenvalue. Check the full eigen-equation on each step.
        g=np.array([[1,-1,1,-1],[sqrt(2),0,-sqrt(2),0],[0,sqrt(2),0,-sqrt(2)]])
        scores=((g@K)*g).mean(1)
        assert np.max(abs(g@K-scores[:,None]*g))<1e-12
        active=g[scores>=ev[-1]-1e-12]
        h=active@w/w.sum(0)
        prices=(2*active[:,:,None]*h[:,None,:]-h[:,None,:]**2).mean(0)
        d=(prices[np.arange(4),lo]-prices[np.arange(4),hi])
        assert np.ptp(d)<1e-9
        # exact separation oracle lower bound from this supporting plane
        bound=max(bound,float(ev[-1]+.5*min(0,d.mean())-.5*p*d.mean()))
        _,e,_=posterior(np.array(cycle(average),dtype=float))
        if e[-1]<5/12-1e-12 and seen is None:seen=k
        if k in (1,2,4,8,16,32,64,128,256,512,1024,2048,4096,steps):
            save.append(dict(round=k,current=p,average=average,lambda_average=float(e[-1]),
                             active_multiplicity=len(active),dual_lower=bound))
        # 1/sqrt(k) step, symmetric rows only. The general regret bound
        # with a fixed step in the paper does not certify this empirical trace.
        odds=log(p/(1-p))-d.mean()/sqrt(k)
        p=1/(1+exp(-odds))
    assert e[-1]<5/12-1e-6 and e[-1]>=sqrt(2)-1-1e-10
    return dict(first_strict=seen,checkpoints=save,optimal_lambda=sqrt(2)-1)


def main():
    res=dict(deterministic=deterministic(),orbits=orbits(),dual_certificates=list(duals()),
             cyclic=cycle_certificate(),planning=plan())
    (ROOT/'results'/'policy.json').write_text(json.dumps(res,indent=2,allow_nan=False)+'\n',encoding='utf8')
    print(res['deterministic'])
    print('orbits',res['orbits'],'bounds',[x['minimum'] for x in res['dual_certificates']])
    print('cycle',res['cyclic'][2],'final',res['planning']['checkpoints'][-1])


if __name__=='__main__':main()
