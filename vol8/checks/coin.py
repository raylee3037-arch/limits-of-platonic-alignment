"""Entropy and source-size tests for the permanent public write (math/27)."""
from pathlib import Path
import sys,numpy as np
from itertools import product
from scipy.optimize import minimize_scalar
from math import sqrt
sys.path.insert(0,str(Path(__file__).resolve().parent))
from prewrite import records,ent,h,g,eq,clean,exposure,entropy_design,diagnostics,dump
if not __debug__:raise RuntimeError("Run without -O")

def bank(x,y,m=None):
    d=(1-np.array([x,y]))/2
    w=d/(1-d)
    if m is None:
        if d.sum()<=.5:z=2*d[0]
        else:z=np.clip(d[0]/d.sum(),w[0],1-w[1])
    else:z=m
    M=np.array([z,1-z])
    cost=sum(p*g(1-u/p) for u,p in zip(d,M) if u>0)/3
    v=np.minimum(M,2*d)
    other=np.zeros(2)
    active=d>0
    other[active]=d[active]/(1-d[active]/v[active])
    # Where w1+w2=1 both mixed symbols use the complete other row.
    # Avoid the difference 1-d/v of nearly equal numbers on that face.
    if abs(w.sum()-1)<4.e-15:
        other[active]=1.
        v=w/w.sum()
    e,a=other
    ch=np.array([[0,a,1-a,0,0],[e,0,0,1-e,0],[*v,0,0,1-v.sum()]])
    return cost,clean(ch)

def write(B):
    return sum(ent(r) for r in B)/3
def curve(x,y):
    w,u=(1-x)/(1+x),(1-y)/(1+y)
    return ent(np.maximum([w,u,1-w-u],0))/3
def validate(B):
    Y,x,fs,cost=records(B)
    opt,mem=bank(*np.clip(x,0,1))
    assert opt<=cost[0]+1.e-10
    assert write(B)>=curve(*x)-1.e-10
    eq("private minimum",records(mem)[3][0],opt)
    eq("private hit",records(mem)[1],x)
    w,u=(1-x)/(1+x)
    if w<1-u-1.e-6:
        alt=minimize_scalar(lambda m:bank(*x,m=m)[0],bounds=(w,1-u),method="bounded",
                            options=dict(xatol=1e-9))
        assert alt.fun>=opt-1.e-10
    ch=clean(exposure(*x))
    eq("coin hit",records(ch)[1],x)
    eq("minimum coin entropy",write(ch),curve(*x))

def main():
    rng=np.random.default_rng(14063)
    total=0
    for _ in range(1000):
        n=int(rng.integers(2,13))
        ban=rng.integers(3,size=n)
        if np.ptp(ban)==0:ban[0]=(ban[0]+1)%3
        B=rng.uniform(.004,1,(3,n))**2
        B[ban,np.arange(n)]=0
        B/=B.sum(1)[:,None]
        validate(B);total+=1
    special=[]
    for x in np.linspace(1/3,1,121):
        ch=clean(entropy_design(x))
        target=(1+2*h(1. if x==1/3 else (1-x)/(2*x)) if x<=.5 else ent(np.array([1-x,1-x,2*x-1]))+2*h(1-x))/3
        eq("coin under private minimum",write(ch),target)
        eq("optimal on diagonal",bank(x,x)[0],g(x)/3)
        if 1/3<x<1:assert target>curve(x,x)
        if x in [1/3,.5,1]:
            r=clean(exposure(x,x))
            special.append([x,curve(x,x),records(r)[3][0],write(ch),records(ch)[3][0]])
    counts=0;hits=[]
    for q in np.r_[np.linspace(.005,.5,100),sqrt(2)-1]:
        p=1-q
        for i,j in product(range(3),repeat=2):
            a,b=np.array([q,p,1.])[[i,j]]
            B=clean(np.array([[0,b,1-b,0],[a,0,0,1-a],[q,p,0,0]]))
            x,y=records(B)[1]
            eq("binary source law",[x,y],[1-2*a*q/(a+q),1-2*b*p/(b+p)])
            counts+=1
            if abs(x-y)<1e-11:
                cases=[1-2*p*q,1/3] if q==.5 else [1-2*p*q]
                if abs(q-(sqrt(2)-1))<1e-11:cases.append(q)
                assert min(abs(x-z) for z in cases)<1.e-10
                hits.append((q,a,b,x))
            if (i,j)==(1,0):eq('two states on high interval',[x,y],1-2*p*q)
    assert any(abs(z-sqrt(2)+1)<1.e-10 for *_,z in hits)
    dump('coin.json',dict(seed=14063,arbitrary=total,binary=counts,special=special,
         binary_hits=hits,errors=diagnostics))
    print(total,counts,len(hits),max(diagnostics.values()))
if __name__=='__main__':main()
