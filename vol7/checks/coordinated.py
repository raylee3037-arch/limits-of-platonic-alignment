"""Common scheduling on a phase triangle. Verify the rational root,
reconstruct the native operator and deployment, and solve all five
deterministic partitions per station. Includes heterogeneous channels.
"""
from fractions import Fraction as F
from itertools import product,combinations
from collections import Counter
from math import log2,sqrt
from pathlib import Path
import numpy as np
import json
from rotation import EDGES,register,rot
ROOT=Path(__file__).resolve().parents[1]
OUT=ROOT/'results'/'coordinated.json'
SEED=137079
if not __debug__:raise RuntimeError('Run without -O')
P=[8,20,-3,-34,17]
B=[-20,-114,-72,173,75,-207,85]
C=[-28,236,1269,-48,-2298,972,1608,-3738,4401,-2584,578]
N=[2,2,-5,1]
def poly(p,x):return sum(t*x**i for i,t in enumerate(p))
def deriv(p):return [i*z for i,z in enumerate(p) if i]
def root():
    # The degrees on both sides are at most 12.
    for x in map(F,range(13)):
        assert poly(B,x)**2-poly(P,x)**3==4*(1+x)**2*poly(C,x)
        assert ((1+x)*poly(deriv(N),x)-poly(N,x))*poly(P,x)-(1+x)*poly(N,x)*poly(deriv(P),x)/2==poly(B,x)
    def bern(p):
        from math import comb
        ans=[sum(p[j]*comb(len(p)-1-j,i-j)*2**(i-j) for j in range(i+1)) for i in range(len(p))]
        for x in range(11):
            assert poly(p,x)==sum(v*x**j*(1-2*x)**(len(p)-1-j) for j,v in enumerate(ans))
        return ans
    coeffs=[bern(a) for a in [P,[-x for x in B],deriv(C)]]
    assert all(min(a)>0 for a in coeffs)
    k=825503754
    a=F(k,10**10);b=F(k+1,10**10)
    assert poly(C,a)<0<poly(C,b)
    for j in range(64):
        m=(a+b)/2
        if poly(C,m)>0:b=m
        else:a=m
    assert poly(C,a)<0<poly(C,b)
    return float((a+b)/2),dict(lower=str(a),upper=str(b),coefficients=coeffs)

def frontier():
    # edge t in [1/4,1/3], exact two-seed conditional choices
    rows=[]
    for j in range(151):
        t=F(1,4)+F(j,1800)
        a=4*t*t/(5*t-1)
        h=t/a
        assert F(2,3)<=a<=1 and F(1,4)<=h<=F(1,2)
        P0=[2*h,F(1,2),1-2*h]
        P1=[F(0),F(1,2),F(1)]
        both=[[(p[i]*(1-p[k])) for i,k in EDGES] for p in [P0,P1]]
        realized=[a*x+(1-a)*y for x,y in zip(*both)]
        assert realized==[t]*3
        rows.append(dict(t=str(t),heavy=str(a),h=str(h),price=hb(float(a))))
    return rows
def hb(p):
    return sum(-q*log2(q) for q in (p,1-p) if q>0)
def entropy(S):
    return -sum(a*log2(a) for a in S.values() if a>0)
def posterior(K):
    # A = forward pair, B = backward pair, C = forward alone.
    k=K.sum(0)
    assert min(k)>0
    p=K[1]/k
    a,b,c=K@p
    T=a+c
    assert abs(T-(1-b))<2e-13 and 1-2*T+3*a*c>-1e-12
    D=np.hypot(1,2*T)
    j=2*T/(1+D)
    Z=np.array([1,j])/np.hypot(1,j)
    score=(3-2*T+D)/6
    amp=((1-p)*Z[0]+p*Z[1])/np.sqrt(score)
    assert abs((amp**2)@k/3-1)<1e-12
    f,g,h=K@amp
    q=j/(1+j*j)*(1-(1-j)*a)
    assert abs(q-f*g/3)<1e-12
    return dict(a=float(a),b=float(b),c=float(c),T=float(T),value=float(q),
                score=float(score),amp=amp.tolist(),means=[float(f),float(g),float(h)])

W=np.array(list(product(range(6),repeat=3)))
S=np.arange(3)
phase=np.arange(6)*np.pi/3
H=np.sqrt(2)*np.stack([np.cos(phase),np.sin(phase)],axis=1)
P6=(1+3/8*(H@H.T))/6
def local(K,i):
    law=posterior(K)
    n=K.shape[1]
    # Sum over all nine pairs of schedule values. For each decide which
    # of the three physical oscillators was measured by the same device.
    events=[i,(i-1)%3,(i+1)%3]
    pick=[i,(i-1)%3,i]
    T=sum(np.kron(np.outer(K[c],K[b]),P6 if pick[c]==pick[b] else np.ones((6,6))/6)
          for c,b in product(range(3),repeat=2))/54
    w=np.repeat(K.sum(0),6)/18
    np.testing.assert_allclose(T.sum(0),w,atol=1e-14,rtol=0)
    assert np.min(T)>0 and abs(T-T.T).max()<1.e-15
    U=np.sqrt(w)
    val,B=np.linalg.eigh(T/np.outer(U,U)-np.outer(U,U))
    assert val[0]>-1e-11 and val[-2]-val[-3]>.09
    np.testing.assert_allclose(val[-2:],(3/8)*law['score'],atol=1e-12)
    f=B[:,-2:]/U[:,None]
    target=np.kron(np.array(law['amp'])[:,None],H)
    Q=target.T@(w[:,None]*f)
    err=abs(target@Q-f).max()
    np.testing.assert_allclose(Q@Q.T,np.eye(2),atol=1e-12)
    assert err<2e-10
    # Arbitrary head by grouping equal output rows on the exact plane.
    nxt=(T@target)/w[:,None]
    lin=target.T@T@target
    unique,inds=np.unique(np.round(target,11),axis=0,return_inverse=True)
    L=np.eye(len(unique))[inds]
    cond=(L.T@(T@target))/(L.T@w)[:,None]
    mse=1.-np.sum((L.T@w)[:,None]*cond**2)/2
    assert abs(mse-(1.-np.sum(lin**2)/2))<2e-13
    assert abs(2.-np.trace(lin)-(2.-.75*law['score']))<2e-13
    # Marginalize local independent tag draws conditional on the entire
    # schedule and all three values of the phases.
    table=np.zeros((3,len(W),2))
    for l,s in enumerate(events):
        scale=np.einsum('k,kwc->wc',K[l],f.reshape(n,6,2))
        table[s]=scale[W[:,pick[l]]]
    return table.reshape(-1,2),law,float(err)

def costs(tables):
    Z,t,q=zip(*tables)
    X=[Z[i].T@Z[j]/len(Z[i]) for i,j in EDGES]
    y,_=register(X)
    expected=2.-2*min(t[i]['means'][0]*t[j]['means'][1] for i,j in EDGES)/3
    assert abs(y['calibrated']-expected)<1.e-10
    return y['calibrated'],max(q),expected

def sensor(u):
    return np.array([[1.,0.],[u,1-u],[0.,1.]])
def books(u):
    K=sensor(u)
    def act(s,i):
        return 0 if s==i else 1 if s==(i-1)%3 else 2
    def Hc(I,joint):
        m=Counter();n=Counter()
        for s in S:
            for r in product(range(2),repeat=len(I)):
                p=np.prod([K[act(s,i),y] for i,y in zip(I,r)])/3
                if p==0:continue
                for W0 in W if joint else [None]:
                    q=p/len(W) if joint else p
                    z=r+tuple(int(W0[(i-int(act(s,i)==1))%3]) for i in I) if joint else r
                    m[s,z]+=q;n[z]+=q
        assert abs(sum(m.values())-1)<1e-12
        return entropy(m)-entropy(n)
    out=[]
    for n in [1,2,3]:
        for I in combinations(range(3),n):
            h0=Hc(I,False);h1=Hc(I,True)
            a=( (1+u)*hb(u/(1+u))+(2-u)*hb((1-u)/(2-u)) )/3
            b=hb(u)/3
            c=(1-5*u/6)*hb(u/(6-5*u))/3
            np.testing.assert_allclose([h0,h1],[[a,a],[b,c],[0.,0.]][n-1],atol=1e-11,rtol=0)
            out.append(dict(I=I,labels=h0,labels_and_response=h1))
    return out

def main():
    u,cert=root()
    optimum=(u+poly(N,u)/np.sqrt(poly(P,u)))/(2*(1+u))
    policies={'hidden':np.ones((3,1)),'branch':np.array([[1,0],[0,1],[1,0]]),
      'paired':np.array([[1,0],[1,0],[0,1]]),'pulse':sensor(0),'full':np.eye(3),
      'optimal':sensor(u),'reversed':sensor(1-u)}
    Q={k:[local(T,j) for j in range(3)] for k,T in policies.items()}
    results={}
    for k,T in Q.items():
        loss,err,expected=costs(T)
        results[k]=dict(D=loss,native_error=err,**T[0][1])
    assert abs(results['optimal']['D']-(2-2*optimum))<1e-12
    assert abs(results['full']['D']-2)<1.e-10
    assert abs(results['hidden']['D']-4/3)<1.e-10
    assert abs(results['pulse']['D']-(2-1/sqrt(2)))<1e-10
    det=list(policies)[:5]
    values=[]
    for names in product(det,repeat=3):
        val=costs([Q[k][j] for j,k in enumerate(names)])[0]
        values.append((val,names))
    best=min(values)
    assert best[1]==('pulse',)*3 and abs(best[0]-(2-1/sqrt(2)))<1e-11
    rng=np.random.default_rng(SEED)
    worst=1.;n=0;gap=0.
    for _ in range(240):
        tables=[]
        for i in range(3):
            size=rng.integers(2,7)
            T=rng.dirichlet(np.ones(size)*rng.choice([.45,1.,4.]),size=3)
            if rng.random()<.35:
                T[rng.integers(0,3),rng.integers(0,size)]=0
                T/=T.sum(1,keepdims=True)
            table=local(T,i)
            assert table[1]['value']<=optimum+1e-12
            tables.append(table)
            n+=1
        cost,err,expected=costs(tables)
        assert cost>=2-2*optimum-1e-10
        worst=max(worst,2-cost);gap=max(gap,abs(cost-expected))
    wrong=costs([Q['reversed'][0],Q['optimal'][1],Q['optimal'][2]])[0]
    data=dict(root=cert,hidden=frontier(),u=u,F=optimum,D=2-2*optimum,interfaces=results,
        entropy=books(u),all_deterministic=values,seed=SEED,random_channels=n,max_random_gap=gap,
        single_reversed=wrong)
    OUT.write_text(json.dumps(data,indent=2,allow_nan=False)+'\n',encoding='utf8')
    print(u,2.-2*optimum,'one reversed',wrong)
    print('deterministic',best,'entropy',data['entropy'])
    print(n,'channels, maximum joint discrepancy',gap)

if __name__=='__main__':main()
