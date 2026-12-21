"""Three two-bit stations. Exact arithmetic on the 16 physical states.
Check all supports, optimal reset kernels, binary reports, and native
training laws. Numerical eigenvalues are diagnostics only.
"""
from pathlib import Path
from fractions import Fraction as F
from itertools import combinations,product
import numpy as np
import json,sys,math
if not __debug__:raise RuntimeError('Run without -O')
ROOT=Path(__file__).resolve().parents[1]
N=16
I=np.eye(N,dtype=object)
P=np.full((N,N),F(1,N),dtype=object)
L=[(0,2),(0,4),(2,4)]
H=[(1,3),(1,5),(3,5)]
J=(0,2,5)
ALL=[(i,) for i in range(6)]+list(combinations(range(6),2))
D0=F(1,8)
CAP=1-D0
COST=F(3,32)
X0=F(21,62)


def semidefinite(A):
    """Nonnegative rank via exact symmetric pivots, allowing zero rows."""
    A=A.copy()
    assert np.array_equal(A,A.T)
    rank=0
    for j in range(len(A)):
        p=F(A[j,j])
        assert p>=0,(j,p)
        if not p:
            assert (A[j,j:]==0).all(),j
            continue
        rank+=1
        a=A[j+1:,j]
        A[j+1:,j+1:]-=np.outer(a,a)/p
    return rank


def field(c):
    return np.array([[a,i,b,j,a^b,i^j^(a*b*c)] for a,b,i,j in product(range(2),repeat=4)])


def mask(X,ix):
    ok=X[:,None,:]==X[None,:,:]
    ok[:,:,list(ix)]=True
    W=np.all(ok,axis=2).astype(object)
    W=W*np.array([F(1,int(r)) for r in W.sum(1)],object)[:,None]
    assert np.array_equal(W,W.T) and np.array_equal(W@W,W)
    return W


def components(M):
    todo=set(range(N));out=[]
    while todo:
        a=min(todo);todo.remove(a);comp={a};stack=[a]
        while stack:
            t=stack.pop()
            for v in np.flatnonzero(M[t]):
                if v in todo:todo.remove(v);comp.add(int(v));stack.append(int(v))
        out.append(sorted(comp))
    return out


def transition(M,pulse):
    assert sum(pulse.values())<=1 and min(pulse.values(),default=0)>=0
    K=I.copy()
    for a,t in pulse.items():K-=t*(I-M[a])
    assert min(K.flat)>=0 and np.array_equal(K,K.T)
    return K


def score(K,g):
    D=I-K
    return F(g@D@g,g@g)


def budget():
    f=np.array([1]*4+[-3]*8+[5]*4,object)
    assert f.sum()==0
    costs={}
    for c in (0,1):
        X=field(c)
        M={t:mask(X,t) for t in ALL+[J]}
        assert [t for t in ALL if np.any(M[t]!=I)]==[t for t in ALL if t in H+L]
        assert all(np.trace(I-M[t])==8 for t in H+[J])
        assert all(np.trace(I-M[t])==(4 if c else 8) for t in L)
        if c:
            assert [score(M[t],f) for t in L+[J]]==[0,F(2,11),F(2,11),F(2,11)]
        counts={}
        for plus in [False,True]:
            allowed=H+L+([J] if plus else [])
            for size in range(len(allowed)+1):
                tot=0;linked=0
                for S in combinations(allowed,size):
                    tot+=1
                    if not S:continue
                    K=sum((M[t] for t in S),np.zeros_like(I))
                    linked+=(len(components(K))==1)
                counts[f'{int(plus)}:{size}']=[tot,linked]
        free=transition(M,{t:F(1,6) for t in H+L})
        comp=components(free)
        if not c:
            assert len(comp)==1
            mix={t:F(1,6) for t in H+L};gap=F(1,3)
            small={t:F(1,4) for t in H[:2]+L[:2]};small_gap=F(1,4)
        else:
            assert comp==[list(range(12)),list(range(12,16))]
            f0=np.array([-1]*12+[3]*4,object)
            assert all(np.array_equal(M[t]@f0,f0) for t in ALL)
            assert semidefinite(I-free-F(1,4)*(I-P-np.outer(f0,f0)*F(1,48)))==12
            mix={J:F(5,14),L[1]:F(3,14),L[2]:F(3,14),**{t:F(1,14) for t in H}}
            gap=F(1,7)
            small={J:F(5,15),L[1]:F(3,15),L[2]:F(3,15),H[0]:F(2,15),H[1]:F(2,15)}
            small_gap=F(2,15)
            # A connected four-type menu has just two low operations.
            for t in L[1:]:
                vals=[2,-2,-5,5] if t==L[2] else [2,-5,-2,5]
                path=np.repeat(np.array(vals,object),4)
                assert score(M[t],path)==F(8,58) and score(M[J],path)==F(9,58)
        K=transition(M,mix)
        assert semidefinite(I-K-gap*(I-P))<15
        assert semidefinite(I-transition(M,small)-small_gap*(I-P))<15
        assert all(k[1]==0 for tag,k in counts.items() if int(tag[-1])<4)
        assert counts['1:4'][1]==(6 if c else 15)
        if c:assert sum(k[1] for tag,k in counts.items() if tag.startswith('0:'))==0
        cut=transition(M,{t:u*D0/gap for t,u in mix.items()})
        assert semidefinite(CAP*(I-P)-(cut-P))<15
        costs[str(c)]=dict(menus=counts,components=comp,full_gap=str(gap),small_gap=str(small_gap),
            activation=str(D0/gap),minimum_types=4+c)
    return costs


def raw():
    # Uniform raw histories with a whole-register hold. Group times by
    # station. Exact matrix entries are checked via the cut permutations
    # on the single-time support and their action on all ordered pairs.
    U,V=field(0),field(1)
    rows=lambda D:{tuple(r) for r in D.tolist()}
    for i in range(3):
        other=[a for a in range(6) if a//2!=i]
        assert rows(U[:,other])==rows(V[:,other]) and len(rows(U[:,other]))==16
        # Move the carry into the side of the cut with two stations.
        Z=V.copy()
        if i==2:Z[:,1]^=Z[:,0]*Z[:,2]
        elif i==0:Z[:,5]^=(Z[:,4]^Z[:,2])*Z[:,2]
        else:Z[:,5]^=Z[:,0]*(Z[:,4]^Z[:,0])
        assert np.array_equal(Z[:,2*i:2*i+2],V[:,2*i:2*i+2])
        assert rows(Z)==rows(U)
        u={tuple(r):j for j,r in enumerate(U.tolist())}
        perm=[u[tuple(r)] for r in Z.tolist()]
        T=F(3,7)*I+F(4,7)*P
        assert np.array_equal(T,T[np.ix_(perm,perm)])
    return 3*N*N


def disclosure(kind):
    x=np.arange(N)
    pairs=[]
    if kind=='uniform':
        pairs=[(i,j,F(1,512)) for i,j in combinations(range(N),2)]
    if kind in ('dense','sparse','open','damaged'):
        arrays=np.array([[3,1,0,0],[0,2,2,0],[0,0,1,3]])
        w=COST+(F(1,320) if kind=='open' else 0)
        for k in range(4):
            a=np.ones(12,dtype=int) if kind=='dense' else np.roll(arrays,k,axis=1).ravel()
            if kind=='damaged':a=arrays.ravel()
            for j,t in enumerate(a):
                if t:pairs.append((j,12+k,w*int(t)/48))
    joint=np.zeros((N,N+len(pairs)),object)
    for z,(i,j,m) in enumerate(pairs):
        joint[i,N+z]=joint[j,N+z]=m/2
    for i in x:joint[i,i]=F(1,N)-joint[i].sum()
    assert min(joint.flat)>=0 and np.all(np.diag(joint)>0)
    mass=joint.sum(0)
    post=joint/mass
    for j in range(len(mass)):
        support=np.flatnonzero(post[:,j])
        assert len(support) in (1,2) and np.all(post[support,j]==F(1,len(support)))
        for i in support:
            slot=list(support).index(i)
            for question in range(6):
                assert field(1)[support[slot],question]==field(1)[i,question]
    G=N*joint@post.T
    assert np.array_equal(G,G.T)
    return G,sum(mass[N:],F(0)),len(mass)


def deployment():
    M={t:mask(field(1),t) for t in H+L}
    out={}
    for case in ['uniform','dense','sparse','open','damaged','visible']:
        G,h,width=disclosure(case)
        rates=({} if case=='uniform' else {**{t:F(3,62) for t in H},**{t:F(2,31) for t in L}})
        K=transition(M,rates)
        D=I-G
        assert np.trace(D)==8*h
        # On the learner span Cg the centered cap is equivalent to
        # s(G-P)-G(K-P)G being PSD. Off that span the score is zero.
        B=CAP*(G-P)-G@(K-P)@G
        assert semidefinite(G)==N
        if case in ('damaged','visible'):
            v=np.array([-1]*12+[3]*4,object)
            if case=='visible':assert v@B@v<0
            else:
                ev,vec=np.linalg.eigh(B.astype(float))
                w=np.rint(1e6*vec[:,0]).astype(np.int64).astype(object)
                assert w@B@w<0
            tied=None
        else:
            tied=15-semidefinite(B)
            assert tied==dict(uniform=15,dense=6,sparse=6,open=0)[case]
        if case=='sparse':
            assert width==40 and h==COST and sum(rates.values())==X0
            assert h+X0/4==F(177,992)
        out[case]=dict(h=str(h),tags=width,activation=str(sum(rates.values())),cap_multiplicity=tied,
                       cap_feasible=tied is not None)
    return out


def main():
    data=dict(raw_entries=raw(),budgets=budget(),reports=deployment())
    dest=ROOT/'results'/'local_reset.json'
    if '--verify' in sys.argv:assert json.loads(dest.read_text('utf8'))==data
    else:dest.write_text(json.dumps(data,indent=2,allow_nan=False)+'\n',encoding='utf8')
    print(data['reports'])
    print('All masks, both fields, six release laws, rational score certificates verified.')

if __name__=='__main__':main()
