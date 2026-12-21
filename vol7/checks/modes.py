"""An unknown persistent device setting. Certify the full private vs total
memory frontier, including adaptive calibration, by integer arithmetic.
The 37-symbol dictionary was selected by a search. Its certificate stands
on its own. No floating point comparison decides feasibility.
"""
from pathlib import Path
from itertools import product
from collections import Counter,defaultdict
from fractions import Fraction as Q
from math import log
import json,numpy as np
if not __debug__:raise RuntimeError("Do not disable assertions")
ROOT=Path(__file__).resolve().parents[1]
I=range(10);U=range(6)
BOUND=Q(37,67)
LIGHT=[1,2,1,3,1,3,1,4,1,5,2,3,2,4,2,4,2,5,3,5,3,5,4,5,4,5]

def port(mode,i,u,j,v):
    return (i+j+mode*((u+v)//6))%10

def probe(mode):
    # Deliberate boundary input. The extra actuator replies with a bit only.
    reply=(port(mode,0,5,0,1)==0)
    return int(not reply)

def minimum(b):
    # k public symbols admit a row of the form (i,0). At most k(b-1)
    # positive-low rows can share them. Every such symbol has to pay
    # at least one slot in addition to the 50 positive rows.
    if b==1:return None
    k=next(x for x in range(1,61) if Q(10+x*(b-1),60)>BOUND)
    e=max((60+b-1)//b,k,(50+k+b-1)//b)
    return e,k

def book(b,weak=False):
    if b==2:
        mult=[2]*6+[3]*4
        counts=[[1,1,3,3,4],[4,4,2,2,0]]
        stream=[u+1 for c in counts for u,count in enumerate(c) for _ in range(count)]+LIGHT
        if weak:stream=list(range(1,6))*10
    elif b==3:
        mult=[1]*7+[2]*3
        stream=list(range(1,6))*10
    else:
        assert b==4
        mult=[1]*10
        stream=list(range(1,6))*10
    assert Counter(stream)=={i:10 for i in range(1,6)}
    # Fill one copy of a zero row per public cell. Assign the remaining
    # positive digits to consecutive distinct high labels, separately by digit.
    cells=[[(i,0)] for i,k in enumerate(mult) for _ in range(k)]
    idx=0;high=Counter()
    for u in stream:
        if idx==len(cells):cells.append([])
        cells[idx].append((high[u],u));high[u]+=1
        if len(cells[idx])==b:idx+=1
    assert max(map(len,cells))==b
    rev=defaultdict(list)
    for e,B in enumerate(cells):
        for slot,x in enumerate(B):rev[x].append((e,slot))
    assert set(rev)==set(product(I,U))
    assert all(len(v)==(1 if u else mult[i]) for (i,u),v in rev.items())
    return cells,rev

def channel(b,weak=False):
    cells,rev=book(b,weak)
    W=np.zeros((12,len(cells)),dtype=np.int64)
    answers=0
    for mode,i,u in product(range(2),I,U):
        inferred=probe(mode)
        assert inferred==mode
        choices=rev[i,u*inferred]
        for e,t in choices:
            assert 6%len(choices)==0
            W[6*mode+u,e]+=6//len(choices)
            a,x=cells[e][t]
            for j,v in product(I,U):
                assert port(1,a,x,j,v)==port(mode,i,u,j,v)
                answers+=1
    assert np.all(W.sum(1)==60)
    return cells,W,answers

def leading_minors(A):
    # Fraction-free elimination, no pivoting. Positive leading minors
    # are Sylvester's criterion. Python integers, no fixed-size overflow.
    assert A.dtype==object and np.array_equal(A,A.T)
    a=A.copy()
    last=1;det=[]
    for k in range(len(a)):
        d=a[k,k]
        assert type(d) is int and d>0
        det.append(str(d))
        for i in range(k+1,len(a)):
            for j in range(i,len(a)):
                num=d*a[i,j]-a[i,k]*a[k,j]
                val,r=divmod(num,last);assert r==0
                a[i,j]=a[j,i]=val
        last=d
    return det

def verify(b,weak=False):
    cells,W,answers=channel(b,weak)
    # Current state = mode and first digit. Within either mode it stays
    # with weight s and otherwise redraws all low digits.
    T=np.kron(np.eye(2,dtype=np.int64),18*np.eye(6,dtype=np.int64)+1)
    J=W.T@T@W
    assert np.array_equal(J,J.T)
    n=int(J.sum());c=J.sum(1)
    assert n==12*24*60**2 and c.min()>0
    A=n*J-np.outer(c,c)
    vals=np.linalg.eigvalsh(A/(n*np.sqrt(np.outer(c,c))))[::-1]
    z=Q(369,1000) if b==2 else (Q(343,1000) if b==3 else Q(261,1000))
    group=np.array([any(u==0 for i,u in B) for B in cells],np.int64)
    q=Q(int(W[6:].sum(0)@group),360)
    assert np.all(W[:6]@group==60) and W[6]@group==60
    binary=Q(int(group@A@group),int((group@c)*(n-group@c)))
    lower=Q(13,10)*(1-q)/(1+q)
    assert lower<=binary and float(binary)<=vals[0]+1e-10
    out=dict(b=b,e=len(cells),eb=len(cells)*b,k=int(group.sum()),q=str(q),indicator=str(binary),
        moment_bound=str(lower),spectrum=vals.tolist(),cells=cells,integer_channel=W.tolist(),
        action_branches=answers)
    if weak:
        # Exact Rayleigh certificate for the rejected simple filling.
        C=np.sqrt(np.outer(c,c));u=np.linalg.eigh(A/(n*C))[1][:,-1]
        g=np.rint(10**5*u/np.sqrt(c)).astype(np.int64).astype(object)
        # Score centered via the numerator. Denominator is the full norm,
        # which is an upper bound on the centered variance.
        qbad=Q(int(g@A.astype(object)@g),int(n*(g**2@c)))
        assert qbad>Q(3,8)
        out.update(reject_vector=g.tolist(),lower_score=str(qbad))
    else:
        assert len(cells)==minimum(b)[0] and q>BOUND
        cert=z.numerator*n*np.diag(c.astype(object))-z.denominator*A.astype(object)
        out.update(upper=str(z),minors=leading_minors(cert))
    return out

def main():
    assert minimum(1) is None
    menu=[verify(b) for b in [2,3,4]]
    for ans in menu:
        print(*(ans[k] for k in ['b','e','eb','k','q','indicator','upper']),ans['spectrum'][0])
    rejected=verify(2,True)
    print('rejected first filling',rejected['spectrum'][0],rejected['lower_score'])
    prices=[log(63/60)/log(4/3),log(74/63)/log(3/2)]
    assert 0<prices[0]<prices[1]
    doc=dict(required_q=str(BOUND),minimum_ek={b:minimum(b) for b in range(1,7)},
             frontier=menu,rejected=rejected,premium_transitions=prices)
    (ROOT/'results'/'modes.json').write_text(json.dumps(doc,indent=2,allow_nan=False)+'\n',encoding='utf8')

if __name__=='__main__':main()
