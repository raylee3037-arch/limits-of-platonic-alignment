"""Confidence certificate for 008 binary response orbits.
Usage: python -B decide.py examples/calibration.json
All exact inputs must be integers or rational strings. Counts are [hits,total].
This checks a model assumption mathematically, not the causal adequacy of a rig.
"""
from fractions import Fraction as F
from itertools import combinations,combinations_with_replacement
from math import isqrt
import json,sys

def rat(x):
    if type(x) not in (int,str):raise ValueError('please give fractions as strings')
    return F(x)
def root(x):
    if x<0:raise ArithmeticError('negative square')
    unit=10**24
    y=F(isqrt((x.numerator*unit**2)//x.denominator),unit)
    return y,y if y*y==x else y+F(1,unit)
def interval(o,k):
    if not isinstance(o,list):
        x=rat(o)
        if not 0<=x<=1:raise ValueError('probability')
        return x,x
    u,n=o
    if type(n)!=int or type(u)!=int or n<=0 or u<0 or u>n:raise ValueError('counts')
    x=F(u,n);r=root(F(k,2*n))[1]
    return max(F(0),x-r),min(F(1),x+r)
def gaussian(m):
    a=[list(row) for row in m];n=len(a)
    for i in range(n):
        j=next((j for j in range(i,n) if a[j][i]),None)
        if j is None:return
        a[i],a[j]=a[j],a[i]
        a[i]=[x/a[i][i] for x in a[i]]
        for h in range(n):
            if h!=i and a[h][i]:a[h]=[x-a[h][i]*y for x,y in zip(a[h],a[i])]
    return [row[-1] for row in a]
def minimum(M):
    # Exact minimum on the nonnegative simplex, including indefinite
    # matrices. A minimizer of least support has nonsingular KKT system.
    n=len(M);answer=None
    for h in range(1,n+1):
        for S in combinations(range(n),h):
            z=gaussian([[M[i][j] for j in S]+[F(-1),F(0)] for i in S]+[[F(1)]*h+[F(0),F(1)]])
            if z is None or min(z[:-1])<=0:continue
            w=[F(0)]*n
            for i,t in zip(S,z[:-1]):w[i]=t
            assert sum(w)==1 and sum(M[i][j]*x*y for i,x in enumerate(w)
                      for j,y in enumerate(w))==z[-1]
            if answer is None or z[-1]<answer[0]:answer=(z[-1],w)
    assert answer is not None
    return answer
def edges(n):return list(combinations_with_replacement(range(n),2))
def key(i,j):return f'{i+1},{j+1}'
def encode(z):
    if isinstance(z,F):return str(z)
    if isinstance(z,(tuple,list)):return [encode(i) for i in z]
    if isinstance(z,dict):return {k:encode(v) for k,v in z.items()}
    return z
def evaluate(o):
    alpha=rat(o['alpha']);eps=rat(o['epsilon']);ell=[rat(x) for x in o['ell']]
    n=len(ell)
    if not 0<alpha<1 or not n or any(not 0<x<1 for x in ell):raise ValueError('probabilities')
    tau=2*(1-eps/2)**2-1
    if not 0<=eps<1 or not 0<tau<=1:raise ValueError('require 0 <= epsilon < 2-sqrt(2)')
    mode=o['mode']
    if mode not in {'perfect','separate','factor'}:raise ValueError('mode')
    idx=edges(n);terms=0
    if len(o['pairs'])!=len(idx):raise ValueError('need one row for each unordered pair')
    for i,j in idx:
        z=o['pairs'][key(i,j)]
        if mode=='perfect' and 'agreement' in z:raise ValueError('agreement not used for perfect pairs')
        terms+=isinstance(z['both'],list)
        if mode!='perfect':terms+=isinstance(z['agreement'],list)
    k=0
    while F(8,3)**k*alpha<2*terms:k+=1
    def zeros():return [[F(0) for _ in ell] for _ in ell]
    L=zeros();U=zeros();rl=zeros();ru=zeros()
    def uncertain(cause):return {'status':'undetermined','reason':cause}
    def conflict(cause):return {'status':'incompatible','reason':cause}
    for i,j in idx:
        row=o['pairs'][key(i,j)];a,b=interval(row['both'],k)
        u,v=ell[i],ell[j]
        a=max(a,u+v-1)
        b=min(b,u,v)
        if a>b:return conflict('joint and marginal probabilities at '+key(i,j))
        a-=u*v;b-=u*v
        if mode=='perfect':r=s=F(1)
        else:
            g,h=interval(row['agreement'],k)
            r=max(F(0),2*g-1);s=2*h-1
            if s<=0:return conflict('positive matching required at '+key(i,j))
        rl[i][j]=rl[j][i]=r;ru[i][j]=ru[j][i]=s
        if i==j:a=max(F(0),a)
        if a>b or a>s*(min(u,v)-u*v) or b<s*(max(F(0),u+v-1)-u*v):
            return conflict('replica inequalities at '+key(i,j))
        t0,t1=(tau**2*q for q in root(u*(1-u)*v*(1-v)))
        if mode=='separate':
            if r==0:return uncertain('no positive lower calibration at '+key(i,j))
            a,b=min(a/r,a/s),max(b/r,b/s)
            r=s=F(1)
        L[i][j]=L[j][i]=a-s*t1;U[i][j]=U[j][i]=b-r*t0
    if mode=='factor':
        for i,j in idx:
            if rl[i][j]**2>ru[i][i]*ru[j][j] or ru[i][j]**2<rl[i][i]*rl[j][j]:
                return conflict('factorization excluded at '+key(i,j))
    lo,x=minimum(L);hi,y=minimum(U)
    assert lo<=hi
    status='yes' if lo>=0 else 'no' if hi<0 else 'undetermined'
    return encode(dict(status=status,mode=mode,epsilon=eps,alpha=alpha,estimated_terms=terms,
       hoeffding_k=k,lower=lo,upper=hi,lower_simplex=x,upper_simplex=y,
       lower_matrix=L,upper_matrix=U,box_on_effective_match=[rl,ru]))
if __name__=='__main__':
    if len(sys.argv)!=2:raise SystemExit(__doc__)
    with open(sys.argv[1],encoding='utf-8-sig') as f:print(json.dumps(evaluate(json.load(f)),indent=2))
