"""Independent checks for math/软协方差与一般损失.md.
Cost in this file is q_H(X), before adding the constant or multiplying by lambda/m.
All numerical support values refer to one linear query, not the entire joint test.
"""
from pathlib import Path
import math, csv, json
import numpy as np
import sympy as sy

SEED = 20261221


def score(A,m):
    """Sum of squares of the largest at most m strictly positive eigenvalues."""
    if m < 1: raise ValueError("m must be positive")
    r = np.maximum(0., np.linalg.eigvalsh(A)[-m:])
    return float(r @ r)


def upper(H,C,m,excess,t):
    """Dual upper bound at a positive multiplier, with excess in q-units."""
    if t<=0 or excess<0: raise ValueError("invalid multiplier or tolerance")
    return t*(excess-score(H,m))+score(C+2*t*H,m)/(4*t)


def numerical_dual(H,C,m,excess):
    """Search for an upper witness in log multiplier. The result is not a proof."""
    def f(t): return upper(H,C,m,excess,math.exp(t))
    left,right=-24.,24.
    for _ in range(90):
        a=(2*left+right)/3
        b=(2*right+left)/3
        if f(a)<f(b): right=b
        else: left=a
    return f((left+right)/2)


def grid_rank_one(H,C,excess,dirs):
    """On each sampled ray X=r vv', maximize the linear objective over r>=0."""
    b=excess-score(H,1)
    h=np.sum((dirs@H)*dirs,axis=1)
    c=np.sum((dirs@C)*dirs,axis=1)
    dd=h*h+b
    s=np.sqrt(np.maximum(dd,0.))
    lo=np.maximum(0.,h-s)
    hi=h+s
    ok=(dd>=0.) & (hi>=lo)
    if not np.any(ok):raise ValueError("grid missed the feasible set")
    return float(np.max(np.where(c>=0.,c*hi,c*lo)[ok]))


def symbolic():
    # Bipolar balanced law. lambda=1. h is its centered eigenvalue.
    x,h=sy.symbols("x h",real=True)
    assert sy.expand(2*(1-h)*x+(x-1)**2-((x-h)**2+1-h*h))==0
    R=sy.Rational
    a,b=R(1,4),R(3,4)
    err=sy.simplify((sy.sqrt(a)-sy.sqrt(b))**2)
    assert sy.simplify(err-(1-sy.sqrt(3)/2))==0
    # Negative h implies a unique constrained minimizer at zero.
    assert sy.expand((x+R(1,2))**2-R(1,4))==x**2+x
    # At the optimum the top space of H+C/(2t) splits. No coordinate choice works.
    H=sy.diag(R(3,4),R(1,4)); C=sy.diag(0,1)
    X=R(3,8)*sy.ones(2)
    threshold=R(-3,16)
    assert X.rank()==1 and X.trace()>0 and X==X.T
    assert sy.trace(X*X-2*H*X)==threshold
    assert H+C/2==R(3,4)*sy.eye(2)
    assert sy.trace(C*X)==threshold+R(3,4)**2==R(3,8)
    assert -R(1,4)**2>threshold
    return {"binary_error":str(err),"tie_support":"3/8","collapse_at_h":"-1/2"}


def main():
    if not __debug__: raise RuntimeError("run without -O")
    rows=[]
    exact=symbolic()
    n=65536
    a=np.arange(n)*math.pi/n
    dirs=np.column_stack((np.cos(a),np.sin(a)))
    rng=np.random.default_rng(SEED)
    # Every H below is the centered part of a valid uniform three-history law.
    V=np.array([[2,-1,-1],[0,1,-1]],float).T/np.sqrt([6.,2.])
    def check(label,H,C,delta):
        M=1/3+V@H@V.T
        assert M.min()>0 and np.allclose(M.sum(axis=1),1.)
        lower=grid_rank_one(H,C,delta,dirs)
        d=numerical_dual(H,C,1,delta)
        assert -5e-11<d-lower<0.001, (label,d,lower,H,C)
        rows.append(dict(case=label,h1=H[0,0],h2=H[1,1],c11=C[0,0],c12=C[0,1],
                         c22=C[1,1],excess_q=delta,grid=lower,dual=d,difference=d-lower))
    H=np.diag([.75,.25])
    check("tie",H,np.diag([0.,1.]),3/8)
    check("negative_interior",H,-np.eye(2),.04)
    check("negative_endpoint",H,-np.eye(2),.75)
    check("kernel_endpoint",H,np.diag([0.,-1.]),.05)
    check("ties_native",np.eye(2)*.6,np.diag([1.,0.]),.01)
    assert np.allclose([r["dual"] for r in rows],[.375,-.55,0.,0.,.7],atol=5e-10,rtol=0.)
    for i in range(60):
        h1=rng.uniform(.2,.9)
        h2=rng.uniform(-.25,h1)
        q=rng.normal(size=(2,2))
        C=(q+q.T)/2
        if i%4==0:C=-q.T@q
        C=C/np.linalg.norm(C)
        check("seeded%02d"%i,np.diag([h1,h2]),C,float(rng.uniform(.01,.75)))
    out=Path(__file__).resolve().parent/"results"
    out.mkdir(exist_ok=True)
    report=dict(seed=SEED,rays=n,cases=len(rows),symbolic=exact,
                max_gap=max(r["difference"] for r in rows),
                max_lower_over_dual=max(0.,-min(r["difference"] for r in rows)))
    with (out/"soft.csv").open("w",encoding="utf8",newline="") as f:
        w=csv.DictWriter(f,fieldnames=list(rows[0]));w.writeheader();w.writerows(rows)
    (out/"soft.json").write_text(json.dumps(report,indent=2)+"\n",encoding="utf8")
    print(report)

if __name__=="__main__":main()
