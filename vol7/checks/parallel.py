"""Several address components, one reward. Verify the actual record fibres
before using the short tensor formula. Check collective and independent laws.
"""
from pathlib import Path
from itertools import combinations,product
from fractions import Fraction as Q
import json, numpy as np
from math import comb
if not __debug__:raise RuntimeError('Run without -O')
ROOT=Path(__file__).resolve().parents[1]
s=Q(3,4);rho=Q(3,8);eps=Q(1,1000);eta=Q(1,20000)
V=tuple(range(6))
HIGH=tuple(range(10))

def permutations(b):
    out=[]
    if b==2:
        for t in HIGH:
            k=t%5
            out.append(tuple((5 if u==k else (2*k-u)%5) if u!=5 else k for u in V))
    else:
        # Every triangle occurs once. Parity reverses its orientation.
        for pair in combinations(V[1:],2):
            a=(0,)+pair
            p=[-1]*6
            for tri in [a,tuple(sorted(set(V)-set(a)))]:
                d=(-1)**sum(tri)
                for j,u in enumerate(tri):p[u]=tri[(j+d)%3]
            out.append(tuple(p))
    assert len(out)==10
    for p in out:
        for u in V:
            v=u
            for i in range(b):
                assert (v==u)==(i==0)
                v=p[v]
            assert v==u
    A=sum(np.eye(6,dtype=int)[list(p)] for p in out)
    np.testing.assert_array_equal(A,2*(np.ones((6,6),dtype=int)-np.eye(6,dtype=int)))
    return out

def powmat(X,n):
    Z=np.array([[1]])
    for j in range(n):Z=np.kron(Z,X)
    return Z

def verify_route(n,b,perms):
    # All input states, all public cells. Slot t means the t-th member
    # of an ordered orbit. Given a public cell and the slot, the address
    # is recovered. J counts the ordered pairs colliding in a cell.
    L=list(product(V,repeat=n))
    loc=dict(zip(L,range(len(L))))
    D=6**n;H=10**n
    J=np.zeros((D,D),dtype=int)
    count=0
    for a in product(HIGH,repeat=n):
        available=set(L)
        for u in L:
            if u not in available:continue
            orbit=[]
            w=u
            for j in range(b):
                orbit.append(loc[w])
                available.remove(w)
                w=tuple(perms[h][v] for h,v in zip(a,w))
            assert w==u and orbit[0]==min(orbit)
            J[np.ix_(orbit,orbit)]+=1
            count+=1
        assert not available
    assert count*b==60**n
    Knum=H*np.eye(D,dtype=int)+(b-1)*powmat(2*(np.ones((6,6),int)-np.eye(6,dtype=int)),n)
    np.testing.assert_array_equal(J,Knum)
    K=J/(b*H)
    checks={}
    for mode in ['separate','together']:
        T=powmat((18*np.eye(6)+1)/24,n) if mode=='separate' else .75*np.eye(D)+.25/D
        # Direct eigensystem of the composed low-signal operator
        np.testing.assert_allclose(K@T,T@K,atol=2e-14)
        ev=np.linalg.eigvalsh(K@T-1/D)[::-1][:-1]
        target=[float(score(b,d,mode)) for d in range(1,n+1) for _ in range(comb(n,d)*5**d)]
        np.testing.assert_allclose(ev,sorted(target,reverse=True),atol=1e-13)
        checks[mode]=ev.tolist()
    return dict(N=n,b=b,public=count,predictive_spectra=checks)

def score(b,d,mode):
    lam=(1+(b-1)*Q(-1,5)**d)/b
    return lam*(s if mode=='together' else s**d)

def design(n):
    D=6**n;H=10**n
    q=1+(H-1)//(D-1)
    r=q*(D-1)-H
    if n<6:
        sizes=[[],[6],[72,4,2],[324,36,3],[972,96,9,2]][n-1]
    else:
        z=r;sizes=[]
        for j in reversed(range(n)):
            for a in [6,3,2]:
                d=a*6**j
                k,z=divmod(z,d-1)
                sizes+=k*[d]
        assert z==0 and len(sizes)<=3*n
    assert sum(d-1 for d in sizes)==r and all(D%d==0 for d in sizes) and len(sizes)<q
    k=len(sizes)
    upper=s*(1-Q(q-k,H))/2
    assert upper<rho
    result=dict(N=n,q=q,r=r,sizes=sizes,upper=str(upper),gap_at_least=str(rho-upper))
    if n<=3:
        A=q*(np.ones((D,D),dtype=int)-np.eye(D,dtype=int))
        for d in sizes:
            for u in range(0,D,d):
                A[u:u+d,u:u+d]-=np.ones((d,d),int)-np.eye(d,dtype=int)
        assert np.min(A)==0 and np.all(np.diag(A)==0) and np.all(A.sum(1)==H)
        if n<=2:
            # Assign the incident edges to distinct high values. No
            # globally shared edge colouring is needed.
            seen=np.zeros(D,dtype=int)
            inv={}
            for u,v in combinations(range(D),2):
                for j in range(A[u,v]):
                    E=(u,v,j)
                    for slot,x in enumerate((u,v)):
                        key=x,int(seen[x]);seen[x]+=1
                        assert key not in inv
                        inv[key]=(E,slot)
            assert np.all(seen==H)
            J=np.zeros_like(A)
            rev={es:x for x,es in inv.items()}
            assert len(rev)==D*H
            for (E,t),x in rev.items():
                assert x[0]==E[t]
                for j in (0,1):J[x[0],rev[E,j][0]]+=1
            assert np.array_equal(J,H*np.eye(D,dtype=int)+A)
            result['verified_states']=len(rev)
        val=float(s)*(1+np.linalg.eigvalsh(A)[-2]/H)/2
        assert val<=float(upper)+1e-11
        result['computed']=val
    return result

def limit(n):
    D=6**n
    z=12*eps
    b=2 if n>=2 else 1
    c=s*(D*(1-z)-b)**2/(b*(D-b)*(D-1))
    assert (n==1 and c>rho) or (n>=2 and c>Q(7,20) and 2*eps*(rho-c)<eta)
    good=(rho-Q(3,10))*(eps-eps**2/4)
    assert eta<good
    return dict(N=n,b=b,kappa_lower=str(c),near_witness_cost_at_most=str(max(0,2*eps*(rho-c))),
        sufficient_eta=str(good))

def main():
    out=dict(permutations={},actual=[],formula=[],cliques=[],tolerances=[])
    for b in [2,3]:
        p=permutations(b)
        out['permutations'][b]=p
        for n in [1,2,3]:
            out['actual'].append(verify_route(n,b,p))
        for d in range(1,31):
            x=score(b,d,'separate');y=score(b,d,'together')
            if b==2:
                assert x<=Q(3,10) and y<=Q(39,100)
            else:assert x<=y<=Q(27,100)
            out['formula'].append(dict(b=b,d=d,separate=str(x),together=str(y)))
    for n in range(1,65):
        out['cliques'].append(design(n))
        out['tolerances'].append(limit(n))
    (ROOT/'results'/'parallel.json').write_text(json.dumps(out,indent=2,allow_nan=False)+'\n',encoding='utf8')
    for t in out['actual']:
        print(t['N'],t['b'],t['public'],*(round(v[0],6) for v in t['predictive_spectra'].values()))
    print(out['cliques'][:3],out['tolerances'][:2])
if __name__=='__main__':main()
