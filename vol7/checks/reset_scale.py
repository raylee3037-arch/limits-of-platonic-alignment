"""Combinatorial and numerical checks for an arbitrary number of low bits.
For d<=12 the numerical LP keeps every nonzero mask separately.
The exact dual checks do not assume exchangeable masks.
"""
from pathlib import Path
from fractions import Fraction as F
from math import comb
from itertools import combinations,product
import sys,json
import numpy as np
if not __debug__:raise RuntimeError('Use Python without -O')
ROOT=Path(__file__).resolve().parents[1]
CAP=F(3,8)
Q=F(3,4)


def check_sizes(d):
    ell=(2*d+1)//3
    rem=F(2*d+1,3)-ell
    w={ell:F(d,2*ell)*(1-rem),ell+1:F(d,2*(ell+1))*rem}
    A,B=F(d*(2*ell+1-d),ell*(ell+1)),F(d*(d-1),2*ell*(ell+1))
    opt=A/2+B/3
    assert opt==sum(w.values())==F(d*(3*ell+1-d),3*ell*(ell+1))
    assert A>0 and B>0 and opt<1
    for k in range(d+1):
        q=A*F(k,d)+B*F(2*k*(d-k),d*(d-1))
        assert q==1-F((ell-k)*(ell+1-k),ell*(ell+1))<=1
    short=[]
    for j in range(1,d+1):
        # Exact hypergeometric probability of an odd intersection.
        f=0
        for k,t in w.items():
            a=sum(comb(k,h)*comb(d-k,j-h) for h in range(1,j+1,2))
            f+=t*F(a,comb(d,j))
        assert 0<=f<=1
        assert Q**j*(1-f)<=CAP
        if j<=2:assert Q**j*(1-f)==CAP
        if j<=3:short.append(str(f))
    return dict(cost=str(opt),sizes={str(k):str(v) for k,v in w.items() if v},dual=[str(A),str(B)],
                first=short)


def primal_lp(d,expected):
    from scipy.optimize import linprog,OptimizeWarning
    import warnings
    # Modes above degree 3 are vacuous even at full disclosure.
    masks=np.arange(1,1<<d,dtype=np.uint32)
    fit=masks[np.bitwise_count(masks)<=3]
    A=(np.bitwise_count(masks[None,:]&fit[:,None])%2).astype(float)
    b=1.-float(CAP)/float(Q)**np.bitwise_count(fit)
    with warnings.catch_warnings():
        warnings.filterwarnings('ignore',message='Unrecognized options detected.*threads',category=OptimizeWarning)
        x=linprog(np.ones(len(masks)),A_ub=-A,b_ub=-b,method='highs-ds',
                  options={'threads':1,'time_limit':25})
    assert x.success,(d,x.message)
    assert abs(x.fun-float(expected))<1.e-8
    assert min(A@x.x-b)>-1.e-8
    return dict(d=d,variables=len(masks),requirements=len(fit),value=float(x.fun))


def projective(n):
    v=np.array([a for a in product(range(3),repeat=n) if next((x for x in a if x),0)==1],
               dtype=np.int64)
    d=len(v)
    assert d==(3**n-1)//2
    g=(v@v.T%3!=0).astype(np.int64)
    k=3**(n-1)
    assert np.all(g.sum(1)==k)
    assert np.all(g.T@g==(k//3)*(2+np.eye(d,dtype=np.int64)))
    strings=[sum(int(b)<<i for i,b in enumerate(row)) for row in g.T]
    assert len(set(strings))==d
    assert all(a.bit_count()==k for a in strings)
    assert all((a^b).bit_count()==2*k//3 for a,b in combinations(strings,2))
    triples={}
    for a,b,c in combinations(strings,3):
        t=(a^b^c).bit_count()
        triples[t]=triples.get(t,0)+1
    assert sum(triples.values())==comb(d,3)
    # Functional vectors differing by a nonzero scalar represent one block.
    counts={3**(n-2)} if n==2 else {3**(n-2),7*3**(n-3)}
    assert set(triples)==counts
    assert F(min(triples),2*k)>=F(1,9)
    assert F(d,2*k)==F(check_sizes(d)['cost'])
    return dict(n=n,d=d,size=k,triples={str(t):c for t,c in sorted(triples.items())},
                minimum_hidden=str(F(d,2*k)))


def reset_band(d,r):
    y=1-r
    if y<=F(1,2):
        h=lo=a=b=theta=F(0)
    else:
        a=1-F(1,2)/y
        b=max(F(0),1-F(2,3)/y**2)
        h=2*a*a/(2*a-b)
        theta=a/h
        assert 0<=b<=a<=h and F(1,2)<=theta<=1
        lo=a
        if b:
            lo=max(lo,2*(y-F(1,2))**2/(F(2,3)-y*(1-y)+(y-F(2,3))/d))
    for j in [1,2,3,4]:
        # IID mask coordinates, except that a zero mask is free.
        deficit=h*(1-(1-2*theta)**j)/2
        assert (Q*y)**j*(1-deficit)<=CAP
    use=h*(1-(1-theta)**d)
    assert lo<=use<=h<=F(3,4)
    assert h-lo<=F(3,5*d)
    return float(h-lo)


def main():
    finite={str(d):check_sizes(d) for d in range(2,129)}
    geom=[projective(n) for n in range(2,6)]
    bands={}
    for d in [2,3,4,5,8,13,32,40,64,121,128]:
        worst=max(reset_band(d,F(i,240)) for i in range(241))
        bands[str(d)]=worst
    if '--verify' not in sys.argv:
        lp=[primal_lp(d,F(finite[str(d)]['cost'])) for d in range(2,13)]
    dest=ROOT/'results'/'reset_scale.json'
    body=dict(finite=finite,projective=geom,bands=bands)
    if '--verify' in sys.argv:
        prev=json.loads(dest.read_text('utf8'))
        lp=prev.pop('lp')
        assert prev==body
        assert [a['d'] for a in lp]==list(range(2,13))
        for a in lp:
            d=a['d']
            assert a['variables']==2**d-1 and a['requirements']==sum(comb(d,t) for t in (1,2,3))
            assert abs(a['value']-float(F(finite[str(d)]['cost'])))<1.e-8
    else:
        body['lp']=lp
        dest.write_text(json.dumps(body,allow_nan=False,indent=2)+'\n',encoding='utf8')
    print('127 optimal prices checked. Full LP through',lp[-1])
    print('Ternary constructions',[(a['d'],a['minimum_hidden']) for a in geom])
    print('Reset band, 241 fractions on each of 11 dimensions. Largest d times width',
          max(int(d)*v for d,v in bands.items()))

if __name__=='__main__':main()
