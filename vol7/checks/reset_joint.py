"""State-independent resets and conditional information in one gate.
Exact arithmetic for the price envelope and integer gate. Full input
tables for the native and compressed positive pair transition laws.
"""
from pathlib import Path
from fractions import Fraction as F
from itertools import product
import json,sys,math
import numpy as np
if not __debug__:raise RuntimeError('Use Python without -O')
ROOT=Path(__file__).resolve().parents[1]
CAP=F(3,8)
K=F(3,4)
RHO=F(7,16)
TARIFF=[F(0),F(1,5),F(3,5),F(2,3),F(4,5),F(1),F(2)]
D=36


def parity(x,y):return (x&y).bit_count()%2


def rates(p):
    assert sum(p)==1 and min(p)>=0
    return tuple(K**j.bit_count()*sum((a for z,a in enumerate(p) if z&j==0),F(0))
                 for j in (1,2,3))


def cover(p):
    d=[max(0,1-CAP/l) if l else F(0) for l in rates(p)]
    m=max(max(d),sum(d)/2)
    # A mask in two dimensions separates two nonconstant characters.
    # Supply 2m by extending any slack directions, capped at m.
    a=[F(x) for x in d]
    for j in range(3):a[j]+=min(m-a[j],2*m-sum(a))
    w=[1-m,m-a[1],m-a[0],m-a[2]]
    assert min(w)>=0 and sum(w)==1
    for j,l in enumerate(rates(p),1):
        assert sum(w[t] for t in range(4) if parity(t,j)==1)==a[j-1]
        assert (1-a[j-1])*l<=CAP
    return m,w


def prop(p):return p[1]+p[2]+2*p[3]


def rectangle():
    best={b:F(6) for b in TARIFF}
    ties={b:[] for b in TARIFF}
    n=0
    for a in range(D+1):
        for b in range(D+1-a):
            for c in range(D+1-a-b):
                p=[F(k,D) for k in [D-a-b-c,a,b,c]]
                n+=1
                h,w=cover(p);x=prop(p)
                assert h>=max(0,F(2,3)-F(4,5)*x,F(3,5)*(1-x))
                for t in TARIFF:
                    v=h+t*x
                    if v<best[t]:best[t]=v;ties[t]=[]
                    if v==best[t]:ties[t].append([p,w])
    summary={}
    for t in TARIFF:
        assert best[t]==min(t,F(2,5)+t/3,F(2,3))
        if F(3,5)<t<F(4,5):
            assert len(ties[t])==1
            assert ties[t][0][1]==[F(3,5),0,0,F(2,5)]
        summary[str(t)]=dict(cost=str(best[t]),count=len(ties[t]),
            all_x=sorted({str(prop(p)) for p,w in ties[t]}))
    return n,summary


def choices(h,x,plan):
    # An index within the high, selected mask and unordered low pair.
    # Cases in which the mask is fixed at a given high use fewer tags.
    z=(0 if h<6 else 3) if plan=='middle' else None
    w=([int(j==z) for j in range(4)] if z is not None else plan)
    for j,a in enumerate(w):
        if a:
            row=min(x,x^j)
            yield (h,j,row),int(x!=row),F(a)


def field(p,plan):
    M=10
    prior=F(1,4*M)
    labels={}
    calls=0
    for h,x in product(range(M),range(4)):
        assert sum(t[2] for t in choices(h,x,plan))==1
        for tag,s,w in choices(h,x,plan):
            i,j,raw=tag
            assert (i,raw^(j if s else 0))==(h,x)
            bystate=labels.setdefault(tag,{})
            assert s not in bystate
            bystate[s]=prior*w
            for k,v in product(range(M),range(4)):
                answer=(i+k+(v+(raw^(j if s else 0)))//4)%M
                assert answer==(h+k+(v+x)//4)%M
                calls+=1
    mass=[sum(d.values()) for d in labels.values()]
    assert sum(mass)==1
    assert all(len(set(d.values()))==1 for d in labels.values())
    H=sum((m for m,d in zip(mass,labels.values()) if len(d)==2),F(0))
    # X -> learner channel after integrating independent highs.
    C=np.zeros((4,len(labels)))
    idx={q:k for k,q in enumerate(labels)}
    for h,x in product(range(M),range(4)):
        for tag,s,w in choices(h,x,plan):C[x,idx[tag]]+=float(w)/M
    np.testing.assert_allclose(C.sum(1),1)
    nu=C.mean(0)
    np.testing.assert_allclose(nu,[float(m) for m in mass])
    # A selected bit is replaced by a fair coin. Otherwise the two-state
    # chain preserves its sign in expectation with factor K.
    T=np.array([[float(sum(p[a]*math.prod([
        F(1,2) if a&i else (1+K)/2 if (x^y)&i==0 else (1-K)/2 for i in (1,2)])
        for a in range(4))) for y in range(4)] for x in range(4)])
    X=np.array([[1-2*parity(x,m) for m in [1,2,3]] for x in range(4)])
    np.testing.assert_allclose(T@X,X*np.array(rates(p),float),atol=1.e-14)
    G=(C.T@X/4)/np.sqrt(nu)[:,None]
    A=G.T@G
    np.testing.assert_allclose(A,np.diag(np.diag(A)),atol=1e-14)
    mode=np.array(rates(p),float)*np.diag(A)
    # Compare with the symmetrized transition for the *actual* tags.
    K0=(C.T@T@C/4)/np.sqrt(np.outer(nu,nu))
    score=np.linalg.eigvalsh(K0)
    np.testing.assert_allclose(score[-4:],np.sort([1.,*mode]),atol=1.e-13)
    np.testing.assert_allclose(score[:-4],0,atol=1.e-13)
    heads=[]
    for rho in (CAP,RHO):
        P=(1+2*float(rho)*np.cos(2*np.pi/6*np.subtract.outer(np.arange(6),np.arange(6))))/6
        O=np.kron(K0,P)
        constant=np.sqrt(np.repeat(nu/6,6))
        ev,U=np.linalg.eigh(O-np.outer(constant,constant))
        assert ev[0]>-1.e-12
        h=np.tile(np.stack([np.cos(np.pi*np.arange(6)/3),np.sin(np.pi*np.arange(6)/3)],1),(len(nu),1))
        plane=constant[:,None]*np.sqrt(2)*h
        np.testing.assert_allclose(O@plane,float(rho)*plane,atol=1.e-14)
        win=bool(ev[-3]<float(rho)-1.e-8 and abs(ev[-1]-float(rho))<1.e-8)
        assert win==(max(mode)<float(rho)-1.e-8)
        if win:np.testing.assert_allclose(U[:,-2:]@U[:,-2:].T,plane@plane.T,atol=2.e-13)
        heads.append(dict(phase=str(rho),scores=ev[-5:].tolist(),wins=win))
    return dict(tag_count=len(labels),private=max(map(len,labels.values())),suffix_checks=calls,
        hidden=str(H),count=str(prop(p)),detector=np.diag(A).tolist(),competitors=mode.tolist(),
        operator=heads)


def cases():
    controllers={}
    for name,p in [('retain',[1,0,0,0]),('middle',[F(2,3),F(1,6),F(1,6),0]),
                   ('reset',[0,F(1,2),F(1,2),0])]:
        m,w=cover(p)
        r=field(p,'middle' if name=='middle' else w)
        assert str(m)==r['hidden']
        assert not r['operator'][0]['wins'] and r['operator'][1]['wins']
        controllers[name]=r
    assert controllers['middle']['tag_count']==32
    # Show the strict floor is approached from feasible points.
    eps=F(1,600)
    feasible=[
        ([1,0,0,0],[F(1,3)-3*eps,F(1,6)+eps,F(1,6)+eps,F(1,3)+eps]),
        ([F(2,3)-2*eps,F(1,6)+eps,F(1,6)+eps,0],'middle'),
        ([0,F(1,2)-eps,F(1,2)-eps,2*eps],[1,0,0,0])]
    for j,(p,w) in enumerate(feasible):
        r=field(p,w)
        assert all(a['wins'] for a in r['operator'])
        controllers['strict_'+str(j)]=r
    neg=field([1,0,0,0],[0,0,0,1])
    np.testing.assert_allclose(neg['competitors'],[0,0,9/16],atol=1.e-12)
    assert not any(a['wins'] for a in neg['operator'])
    controllers['parity_failure']=neg
    return controllers


def slack():
    out={}
    x=F(7,16);l=RHO;delta=l-CAP
    for t,k in [('identity',delta*x),('linear',l*delta*x-delta**2*x*x/2),
                ('arbitrary',(l*l-CAP**2)*x/2)]:
        assert k==dict(identity=F(7,256),linear=F(1519,131072),arbitrary=F(91,8192))[t]
        out[t]=str(k)
    assert 1-x==F(3,4)**2 and CAP**2>=2*l*delta
    return out


def main():
    n,b=rectangle()
    result=dict(grid=D,reset_distributions=n,tariffs=b,cases=cases(),slack=slack())
    dest=ROOT/'results'/'reset_joint.json'
    if '--verify' in sys.argv:
        prev=json.loads(dest.read_text('utf8'))
        for name,r in result['cases'].items():
            old=prev['cases'][name]
            for k in ('detector','competitors'):
                np.testing.assert_allclose(old.pop(k),r.pop(k),atol=1.e-12)
            for a,o in zip(old['operator'],r['operator']):
                np.testing.assert_allclose(o.pop('scores'),a.pop('scores'),atol=1.e-12)
        assert prev==result
    else:dest.write_text(json.dumps(result,allow_nan=False,indent=2)+'\n',encoding='utf8')
    print(n,'rational reset laws,',len(b),'tariffs. Mixed case',b['2/3'])
    print('7 controllers, 14 native compressed laws, all three tolerance prices.')

if __name__=='__main__':main()
