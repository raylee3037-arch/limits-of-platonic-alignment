"""Calibration counts -> conservative certificates in the nested-switch model.
Only Python, NumPy, SciPy. Uncertainty bands and final comparisons use rationals.
See math/未知记忆.md for assumptions and the meaning of each outcome."""
import json,math,sys
from pathlib import Path
from fractions import Fraction as F
from functools import lru_cache
import numpy as np
from scipy.optimize import minimize
if not __debug__:raise RuntimeError('Run without -O')
S=10**16
def sqrt_range(v):
    if v<0:raise ValueError('negative square')
    a,b=math.isqrt(v.numerator),math.isqrt(v.denominator)
    if a*a==v.numerator and b*b==v.denominator:return F(a,b),F(a,b)
    j=math.isqrt(v.numerator*S*S//v.denominator)
    return F(j,S),F(j+1,S)
def width(alpha,envs,n):
    # e > 8/3. Select k with 4 E exp(-k) <= alpha, then round upward.
    k=0;v=F(1)
    while v*alpha<4*envs:
        v*=F(8,3);k+=1
    return sqrt_range(F(k,2*n))[1]
def bands(spec):
    alpha=F(spec['alpha'])
    rows=spec['environments']
    if not 0<alpha<1 or not rows:raise ValueError('alpha or number of environments')
    def band(pair):
        a,n=pair
        if type(a)!=int or type(n)!=int or not (n>0 and 0<=a<=n):raise ValueError('expected [count, total]')
        h=width(alpha,len(rows),n)
        return max(F(0),F(a,n)-h),min(F(1),F(a,n)+h)
    return [(band(r['reset']),band(r['run'])) for r in rows]
def B_opt(intervals):
    """Certified enclosure of the minimum of B, using sorted interval endpoints."""
    points=sorted(set(x for pair in intervals for x in pair))
    def edge(x,y):
        l,u=sqrt_range(x*(1-y)/(y*(1-x)))
        return (1-u)/(1+u),(1-l)/(1+l)
    @lru_cache(None)
    def dp(pos):
        tail=[b for a,b in intervals if pos is None or a>pos]
        if not tail:return F(0),F(0),()
        cap=min(tail)
        candidates=[]
        for y in points:
            if y>cap:break
            if pos is not None and y<=pos:continue
            l,h,after=dp(y)
            a,b=(F(1),F(1)) if pos is None else edge(pos,y)
            candidates.append((a+l,b+h,(y,)+after))
        lo=min(item[0] for item in candidates)
        _,hi,path=min(candidates,key=lambda item:item[1])
        return lo,hi,path
    lo,hi,path=dp(None)
    ell=[next(x for x in path if a<=x<=b) for a,b in intervals]
    chosen=sorted(set(ell))
    # Unused selected endpoints, if any, can only increase the cost.
    upper=1+sum((edge(x,y)[1] for x,y in zip(chosen,chosen[1:])),F(0))
    assert 1<=lo<=upper<=hi
    return lo,upper,ell
def dot(m,x,y):return sum((p*a*b for p,a,b in zip(m,x,y)),F(0))
def worst(ps,ls):
    """Column generation proposes a direction and a hull point. Rational
    inequalities certify them, whether or not the optimizer converged."""
    knots=sorted({F(0),F(1),*ps})
    mass=[b-a for a,b in zip(knots,knots[1:])]
    ecount=len(ps);n=len(mass)
    limits=[knots.index(p) for p in ps]
    sigma2=[l*(1-l) for l in ls]
    sig=[math.sqrt(float(v)) for v in sigma2]
    lows=[sqrt_range(v)[0] for v in sigma2]
    if min(lows)<=0:return F(0),F(1),{},'precision'
    def validate(e,h):
        assert len(h)==n and all(0<=t<=int(j<limits[e]) for j,t in enumerate(h))
        assert sum(v*d for v,d in zip(h,mass))==ls[e]
        return tuple(h)
    def minimize_response(e,q):
        h=[F(0)]*n;left=ls[e]
        for j in sorted(range(limits[e]),key=lambda j:q[j]):
            t=min(left,mass[j]);h[j]=t/mass[j];left-=t
            if left==0:break
        assert not left
        return validate(e,h)
    def initial(i):return validate(i,[ls[i]/ps[i] if j<limits[i] else F(0) for j in range(n)])
    cols=[(i,initial(i)) for i in range(ecount)]
    dm=np.array(mass,dtype=float)
    lb=F(0);ub=F(1);recipe={}
    reason='iteration_limit'
    for step in range(100):
        X=np.array([[float(t-ls[i])/sig[i] for t in h] for i,h in cols])
        A=(X*dm)@X.T
        m=len(cols)
        fit=minimize(lambda w:.5*float(w@A@w),np.ones(m)/m,jac=lambda w:A@w,
            bounds=[(0.,1.)]*m,constraints=[{'type':'eq','fun':lambda w:w.sum()-1,'jac':lambda w:np.ones(m)}],
            method='SLSQP',options={'ftol':1e-14,'maxiter':400})
        if not np.isfinite(fit.x).all():reason='numeric_candidate_failed';break
        # Represent a hull point before normalization as a nonnegative
        # rational combination of unstandardized centered responses.
        weights=[max(0,round(S*w/sig[e])) for w,(e,_) in zip(fit.x,cols)]
        if not sum(weights):reason='empty_numeric_candidate';break
        raw=[sum((a*(h[j]-ls[i]) for a,(i,h) in zip(weights,cols)),F(0)) for j in range(n)]
        assert sum(t*d for t,d in zip(raw,mass))==0
        denom=sum(a*lows[i] for a,(i,_) in zip(weights,cols))
        n2=dot(mass,raw,raw)
        assert n2>0 and denom>0
        upper=n2/denom**2
        if upper<=ub:
            ub=upper
            choice=[]
            for i in range(ecount):
                group=[(a,h) for a,(e,h) in zip(weights,cols) if e==i and a]
                weight=sum(a for a,_ in group)
                h=initial(i) if not weight else validate(i,[sum(a*h[j] for a,h in group)/weight for j in range(n)])
                choice.append(list(map(str,h)))
            recipe['adverse_response']=choice
            recipe['adverse_weights']=[int(sum(a for a,(e,h) in zip(weights,cols) if e==i)) for i in range(ecount)]
        adds=[];lower=F(1)
        for e in range(ecount):
            h=minimize_response(e,raw)
            val=dot(mass,raw,[t-ls[e] for t in h])
            lower=min(lower,max(F(0),val)**2/(sigma2[e]*n2))
            if (e,h) not in cols:adds.append((e,h))
        if lower>=lb:
            lb=lower
            recipe['reference_proportional_to']=list(map(str,raw))
        assert 0<=lb<=ub<=1
        if ub-lb<=F(1,10**11):reason='certified_gap';break
        if not adds:reason='no_new_response';break
        cols+=adds
    recipe['interval_endpoints']=list(map(str,knots))
    return lb,ub,recipe,reason
def decide_boxes(boxes,epsilon):
    e=F(epsilon);tau=2*(1-e/2)**2-1
    if not (0<=e<2 and tau>0):raise ValueError('requires 0 <= epsilon < 2-sqrt(2)')
    if not boxes:raise ValueError('no conditions')
    if any(not (0<=a<=b<=1 and 0<=c<=d<=1) for (a,b),(c,d) in boxes):
        raise ValueError('invalid probability bounds')
    dest=dict(epsilon=str(e),required_correlation=str(tau),
        bands=[dict(p=[str(a),str(b)],ell=[str(c),str(d)]) for (a,b),(c,d) in boxes])
    if any(c>b or d==0 or b==0 or a==1 or c==1 for (a,b),(c,d) in boxes):
        return dict(dest,status='incompatible')
    if any(b==1 or c==0 for (_,b),(c,_) in boxes):
        return dict(dest,status='boundary_unresolved')
    ps=[b for (a,b),_ in boxes];intervals=[(c,min(b,d)) for (_,b),(c,d) in boxes]
    ell=[c for c,_ in intervals]
    lB,uB,best=B_opt(intervals)
    lo,hi,receipt,reason=worst(ps,ell)
    assert lo*lB<=1
    if lo>=tau**2:status='guaranteed_yes'
    elif lB*tau**2>1:status='guaranteed_no'
    elif hi<tau**2 and uB*tau**2<=1:status='opposite_worlds'
    else:status='numeric_unresolved'
    return dict(dest,status=status,best_ell=list(map(str,best)),best_B_interval=[str(lB),str(uB)],
        worst_gamma_squared_interval=[str(lo),str(hi)],certificate=receipt,optimizer_stop=reason)
def solve(spec):
    return dict(decide_boxes(bands(spec),spec['epsilon']),alpha=str(F(spec['alpha'])))
if __name__=='__main__':
    if len(sys.argv)!=2:raise SystemExit('Use: python -B calibrate.py examples/counts.json')
    spec=json.loads(Path(sys.argv[1]).read_text(encoding='utf-8-sig'),parse_float=str)
    print(json.dumps(solve(spec),ensure_ascii=False,indent=2))
