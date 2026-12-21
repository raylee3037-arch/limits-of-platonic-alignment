"""Finite counts, incidence matrix, and scalar-height probes. No training data."""
from itertools import product,combinations
from collections import Counter,defaultdict
from pathlib import Path
from fractions import Fraction as Q
from math import prod,log2,sqrt
import json, numpy as np
if not __debug__:raise RuntimeError('Run without -O')
ROOT=Path(__file__).resolve().parents[1]


def matching(u,h,L,rotate):
    # One-factorization of K_L on {infinity} union Z/(L-1).
    assert L%2==0
    pivot=h%(L-1) if rotate else 0
    if u==L-1:v=pivot
    elif u==pivot:v=L-1
    else:v=(2*pivot-u)%(L-1)
    return (min(u,v),max(u,v))


def memory(i,u,L=6,rotate=True):
    a,b=matching(u,i,L,rotate)
    E=(i,(a,b))
    S=int(u==b)^((i//(L-1))%2)
    return E,S


def decode(E,S,L):
    i,B=E
    return i,B[S^((i//(L-1))%2)]


def hist_entropy(vals):
    hist=Counter(vals)
    n=sum(hist.values())
    # exact integer form of 2**(n*H)
    ratio=Q(n**n,prod(a**a for a in hist.values()))
    return str(ratio), sorted(hist.values()), (log2(ratio.numerator)-log2(ratio.denominator))/n


def incidence(U,R):
    vals=sorted(set(U))
    rec=sorted(set(R))
    n=np.zeros((len(vals),len(rec)),dtype=np.int64)
    i={v:k for k,v in enumerate(vals)}
    j={v:k for k,v in enumerate(rec)}
    for u,r in zip(U,R):n[i[u],j[r]]+=1
    return n


def hgr(n):
    p=n.sum(1)
    q=n.sum(0)
    b=n/np.sqrt(np.outer(p,q))
    vals,vec=np.linalg.eigh(b@b.T)
    assert abs(vals[-1]-1)<2e-12
    return vals[-2::-1],vec[:, -2:][:,0]*np.sqrt(n.sum()/p)


def binary_loss(z):
    y=.5*(1+z)
    return float(-(y*np.log2(y)+(1-y)*np.log2(1-y)).sum()) if y.ndim==0 else (
         -y*np.log2(y)-(1-y)*np.log2(1-y))


def ledger(rotate,M=10,L=6):
    rows=[]
    for i,u in product(range(M),range(L)):
        e,s=memory(i,u,L,rotate)
        assert decode(e,s,L)==(i,u)
        rows.append((i,u,e,s))
    # Unprobed price equality for every subset of I,U,E,S. Use exact counts.
    ent={}
    for mask in range(1,16):
        t=tuple(k for k in range(4) if mask>>k&1)
        key=''.join('IUES'[k] for k in t)
        num,counts,bits=hist_entropy([tuple(row[k] for k in t) for row in rows])
        ent[key]=dict(masses=counts,exp_nH=num,bits=bits)
    U=[r[1] for r in rows];R=[r[2] for r in rows]
    n=incidence(U,R)
    assert n.shape==(6,30) and (n.sum(axis=0)==2).all()
    C=n@n.T
    if rotate:np.testing.assert_array_equal(C,8*np.eye(6)+2*np.ones((6,6)))
    else:
        assert (np.sort(C,axis=1)==[0,0,0,0,10,10]).all()
    lam,f=hgr(n)
    assert abs(lam[0]-(.4 if rotate else 1))<1e-12
    # Independent of the eigenbasis, use a single fixed centered probe.
    g=np.array([1 if u in (0,5) else -1/2 for u in range(6)])*sqrt(2)
    a=g@n/n.sum(0)
    chi=[]
    for k in (2,4,6,8,10,12):
        eps=2**(-k)
        I=1-np.average(binary_loss(eps*a),weights=n.sum(0))
        approx=2*np.log(2)*I/eps**2
        assert -1e-8 < approx-lam[0] < (2*eps**2+1e-8)
        chi.append([k,float(approx)])
    # Observer asks for the fixed matching class, irrespective of the code.
    color=[matching(u,0,L,False) for u in U]
    count=incidence(color,R)
    ambiguous=int((count.max(0)==1).sum())
    cost=Q(ambiguous,30)
    assert cost==(Q(4,5) if rotate else Q(0))
    return dict(rotate=rotate,entropy=ent,counts=n.tolist(),counts_product=C.tolist(),
        centered_principal_inertias=lam.tolist(),question_bits=str(cost),weak_probe=chi,
        example_rows=[(i,u,e,s) for i,u,e,s in rows])


def double_reveal():
    # first two input symbols feed a three-stage gate, one ephemeral bit K
    rows=[]
    M,L=2,2
    for i,u,j,v,k in product(range(M),range(L),range(M),range(L),range(2)):
        E1=(i,k);S1=u
        E2=((i+j+(S1+v)//L)%M,E1[1]^S1);S2=(S1+v)%L
        assert (E1[1]^E2[1])==u
        for h,w in product(range(M),range(L)):
            assert (E2[0]+h+(S2+w)//L)%M == (i+j+h+(u+v+w)//L)%M
        rows.append(((u,v),E1,E2))
    steps=[]
    for t in ((1,),(2,),(1,2)):
        law=incidence([x[0] for x in rows],[tuple(x[j] for j in t) for x in rows])
        steps.append(float(hgr(law)[0][0]))
    np.testing.assert_allclose(steps,[0,0,1],atol=1e-12)
    return steps


def serial_check():
    # Two charged cuts, 60^2 prefixes. Average final fresh input analytically.
    for rot in (False,True):
        U=[];R=[]
        for x,y in product(range(60),repeat=2):
            e1,s1=memory(x//6,x%6,rotate=rot)
            i,u=decode(e1,s1,6)
            partial=(6*i+u+y)%60
            e2,s2=memory(partial//6,partial%6,rotate=rot)
            j,v=decode(e2,s2,6)
            assert (6*j+v)==(x+y)%60
            U.append((x%6,y%6));R.append((e1,e2))
        lam,_=hgr(incidence(U,R))
        assert abs(lam[0]-(.4 if rot else 1))<1e-12
        yield lam.tolist()


def design_grid():
    # Conditional expectation K on low levels: diag 1/b and off-diagonal
    # (b-1)/(b*(L-1)), derived here by enumerating incident subsets.
    for L in range(2,11):
        for b in range(1,L+1):
            subsets=list(combinations(range(L),b))
            inc=np.array([[int(u in B) for B in subsets] for u in range(L)])
            tr=inc@inc.T
            den=tr[0,0]*b
            assert np.all(tr.sum(1)==den)
            a=Q(L-b,b*(L-1))
            for u in range(L):
                for v in range(L):
                    assert Q(int(tr[u,v]),int(den))==a*int(u==v)+(1-a)/L
            yield [L,b,len(subsets),str(a)]


def main():
    flat=ledger(False);rot=ledger(True)
    assert flat['entropy']==rot['entropy']
    both=double_reveal()
    summary=dict(fixed=flat,rotating=rot,both_cuts=both,serial=list(serial_check()),
                 balanced_designs=list(design_grid()))
    (ROOT/'results'/'ledger.json').write_text(json.dumps(summary,indent=2,allow_nan=False)+'\n',encoding='utf8')
    for d in [flat,rot]:
        print(d['rotate'],d['question_bits'],d['centered_principal_inertias'],d['weak_probe'][-1])
    print('two cuts',both,'subset prices',len(rot['entropy']),'designs',len(summary['balanced_designs']))


if __name__=='__main__':main()
