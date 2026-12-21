"""A single physical field has yes/no probes, a distributed latch,
and a sensor which influences the future phase. Exact checks on raw
column histories, then dense optimizations of observable pair laws.
"""
from pathlib import Path
from itertools import product,combinations
from math import sqrt,log2,ceil
from collections import defaultdict,Counter
import json,numpy as np
from rotation import register,EDGES,rot
from coupling import cos2
ROOT=Path(__file__).resolve().parents[1]
if not __debug__:raise RuntimeError("Run without -O")

def ch(m,x):return 1-2*((m&x).bit_count()%2)
def latch(i,x,j,v,L,M,s):
    return ((i+j+s*((x+v)//L))%M,(x+v)%L)
def records(L,M,s):
    # One of three columns. Uniform likelihood per legal high pair.
    for i,x,j,v,m in product(range(M),range(L),range(M),range(L),range(1,L)):
        yield ((i,x),(j,v),(*latch(i,x,j,v,L,M,s),m)),ch(m,x)
def raw_column(d=2,M=2):
    L=2**d
    # Coefficients on each column conditional on a pair of phase values.
    # The three-column density is a sum of four-term tensor products.
    tables=[]
    for s in [0,1]:
        tab={}
        for (a,c),(b,k) in product(records(L,M,s),repeat=2):
            t=tuple(zip(a,b))
            assert t not in tab
            tab[t]=(1,c,k,c*k)
        tables.append(tab)
    checks=0
    for side in [(0,),(1,),(0,1)]:
        alone=[j for j in [0,1] if j not in side]
        def relabel(t):
            v=[list(u) for u in t];j=side[0]
            for frame in range(2):
                a=sum(t[i][frame][1] for i in side)
                b=sum(t[i][frame][1] for i in alone)
                i,x=t[j][frame];A,Z,m=t[2][frame]
                v[j][frame]=((i+(a//L))%M,x)
                v[2][frame]=((A-((Z-b)%L+b)//L)%M,Z,m)
            return tuple(tuple(u) for u in v)
        # Verify that the maps are functions just of their own side, and
        # are injective both on the support and on complete one-frame alphabets.
        high=list(product(range(M),range(L)))
        dest=list(product(range(M),range(L),range(1,L)))
        for subset in [side,tuple(alone+[2])]:
            perm={}
            for t in product(high,high,dest):
                u=relabel(tuple(zip(t,t)))
                key=tuple(t[i] for i in subset)
                val=tuple(u[i][0] for i in subset)
                assert perm.setdefault(key,val)==val
            assert len(perm)==len(set(perm.values()))
        assert {relabel(t):v for t,v in tables[1].items()}==tables[0]
        checks+=len(tables[1])
    for j in range(3):
        group=[]
        for tab in tables:
            D=defaultdict(lambda:[0,0,0,0])
            for t,z in tab.items():
                key=t[:j]+t[j+1:]
                for m,v in enumerate(z):D[key][m]+=v
            group.append(dict(D))
        assert group[0]==group[1]
    # Conditional on W,W', the exact global density in Q(sqrt(2))
    # has denominator 192. The sign triples are sufficient to evaluate it.
    points=list(product(range(6),[-1,1],[-1,1],[-1,1]))
    lo=9999
    for t in points:
        num=rad=0
        for u in points:
            a=192+24*int(cos2[(t[0]-u[0])%6])+3*sum(x*y for x,y in zip(t[1:],u[1:]))
            b=2*(int(cos2[t[0]])*sum(u[1:])+int(cos2[u[0]])*sum(t[1:]))
            assert a>0 and a*a>2*b*b
            lo=min(lo,(a+sqrt(2)*b)/192)
            num+=a;rad+=b
        assert num==len(points)*192 and rad==0
    return dict(d=d,M=M,two_frame_column=len(tables[0]),cut_checks=checks,
        coefficient_columns=4,projected_pairs=len(points)**2,min_density=lo)
def schedule(d,p,r):
    blocks=[]
    for j in range(2**p):
        mask=sum(1<<((j*r+i)%d) for i in range(r))
        blocks.append(mask)
    return blocks
def controller(d,p,r,M,s,trial):
    L=2**d
    blocks=schedule(d,p,r)
    # An equally frequent but unrelated mode group, or probes after writing,
    # cannot steer the code. Only the intended early case uses the group.
    script={m:next((j for j,g in enumerate(blocks) if m&g),0)
        for m in range(1,L)}
    seen=defaultdict(set);live=defaultdict(set)
    q=defaultdict(Counter);issued=defaultdict(Counter)
    for row,sign in records(L,M,s):
        (i,x),(j,v),(true,z,m)=row
        h=script[m] if trial=='early' and s else 0
        mask=blocks[h] if s else L-1
        if trial=='open':mask=0
        y=(i,x & (L-1-mask));slot=x&mask if s else 0
        rec=(m,y)
        if s:address=latch(y[0],y[1]|slot,j,v,L,M,1)[0]
        else:address=(y[0]+j)%M
        assert address==true
        live[h].add(y);seen[h,y].add(slot)
        q[rec][x]+=1;issued[rec,x][address]+=1
    # The executed address is independent even conditional on (m,x,y),
    # so adding it preserves posterior moments and all nonzero scores.
    assert all(len(t)==M and len(set(t.values()))==1 for t in issued.values())
    if trial=='early' and s:
        assert all(len(t)==M*(2**(d-r)) for t in live.values())
        assert all(len(t)==2**r for t in seen.values())
    # Assign actual masses over the final (mode, public tag) record.
    raw=[(m,x) for m in range(1,L) for x in range(L)]
    B=np.zeros((len(raw),len(q)))
    ix={z:i for i,z in enumerate(raw)}
    for a,((m,y),table) in enumerate(q.items()):
        for x,k in table.items():B[ix[m,x],a]=k/(M*M*L)
    np.testing.assert_allclose(B.sum(1),1,rtol=0,atol=1e-15)
    D=np.array([ch(*t) for t in raw])
    values=(D@B)/B.sum(0)
    s2=float(B.mean(0)@(values**2))
    target=max(0,(2**max(0,d-r*2**p)-1)/(L-1))
    if trial=='early' and s:assert abs(s2-target)<1e-14
    if not s:assert s2==0
    if trial=='late':assert abs(s2-(2**(d-r)-1)/(L-1))<1e-14
    return dict(rules=len(issued)*M*L,records=len(q),s2=s2,
       full_tags=max(map(len,live.values())),slots=max(map(len,seen.values()))),B,D

def dense(h,B,D,coupled=True):
    n=len(D);w=np.repeat(np.arange(6),n);X=np.tile(D,6)
    T=1+cos2[(w[:,None]-w)%6]/8+np.outer(X,X)/64
    if coupled:T=T+(np.outer(cos2[w],X)+np.outer(X,cos2[w]))*(sqrt(2)/96)
    assert np.min(T)>0 and np.max(abs(T.mean(0)-1.))<5e-15
    W=np.kron(np.eye(6),B)
    P=W.mean(0);root=np.sqrt(P)
    K=W.T@T@W/len(w)**2
    np.testing.assert_allclose(K.sum(0),P,rtol=0,atol=5e-16)
    ev,Q=np.linalg.eigh(K/np.outer(root,root)-np.outer(root,root))
    assert ev[0]>-1e-13 and ev[-2]-ev[-3]>.09
    F=Q[:,-2:]/root[:,None]
    Z=(W@F).reshape(6,n,2).mean(axis=1)
    Fitted=[Z@rot(.19), Z@rot(.4)@np.diag([-1.,1.]),Z]
    result=register([Fitted[i].T@Fitted[j]/6 for i,j in EDGES])[0]
    s=h['s2'];t=1/8-s/64
    expect=(1-t/sqrt(t*t+4*s/48**2))/2 if coupled else 0.
    assert abs(result['calibrated']-expect)<1e-12
    return dict(D=expect,registered=result['calibrated'],states=len(P),
        leading=ev[-3:][::-1].tolist())
def rows(d,M):
    I=np.array(list(product(range(M),range(2**d))))
    z=np.arange(2**d)
    states=[]
    for s in [0,1]:
        A=(I[:,0:1]+s*((I[:,1:2]+z)//(2**d)))%M
        count=len(set(map(tuple,A)))
        assert count==(M*(2**d) if s else M)
        states.append(count)
    return states
def exact_same_entropy_control():
    # d=4, one question, one hidden coordinate. Same two branch
    # probabilities AND the same m inference, changing only the assignment.
    d=4;L=16
    # A first query asks whether coordinate 0 occurs.
    ans=[m&1 for m in range(1,L)]
    records=[]
    for label,rule in [('best',[1,0]),('reversed',[0,1]),('late',[0,0])]:
        logs=defaultdict(list)
        for m in range(1,L):
            j=rule[ans[m-1]]
            for x in range(L):
                logs[m,x & (L-1-(1<<j))].append(ch(m,x))
        numer=sum(sum(v)**2 for v in logs.values())
        assert set(map(len,logs.values()))=={2}
        records.append(dict(code=label,numer=numer,denom=2*(L-1)*L,
             s2=numer/(2*(L-1)*L),tags=len(logs)))
    assert [round(15*r['s2']) for r in records]==[3,11,7]
    # A prior independent query with the same answer entropy can be made
    # by choosing a separate uniform nonzero mode. It has the late residual.
    assert sum(1 for m in range(1,L) for a in ans if m&(1<<[1,0][a])==0)==7*15
    return records

def branch_optima():
    # Exhaust all coordinate choices and all leaves assigned to nonzero modes
    # for d <= 3, p <= 2 without expanding unneeded duplicate choices.
    tests=[]
    for d in [1,2,3,4,5]:
        L=2**d
        for p in range(3):
            for r in range(d+1):
                masks=[a for a in range(L) if a.bit_count()==r]
                left=np.array([[int(m&a==0) for m in range(1,L)] for a in masks])
                best=L;cnt=0;ways=0
                for f in product(range(len(masks)),repeat=2**p):
                    # The minimizing membership assignment is independent for each m.
                    cost=int(left[list(f)].min(axis=0).sum())
                    cnt+=1;ways+=(2**p)**(L-1);best=min(best,cost)
                assert best==2**max(0,d-r*2**p)-1
                tests.append(dict(d=d,p=p,r=r,best=best,choices=cnt,covered_assignments=ways))
    return tests
def main():
    raw=raw_column()
    trials=[]
    for d in [1,2,3,4]:
        L=2**d
        for p in range(d.bit_length()+1):
            for r in range(d+1):
                for s,trial in [(1,'early'),(1,'late'),(0,'early')]:
                    if (not s and (r or p)) or (trial=='late' and p):continue
                    h,B,D=controller(d,p,r,2,s,trial)
                    z=dict(d=d,p=p,r=r,carry=s,time=trial,**h)
                    if d<=3:
                        z.update(dense(h,B,D))
                        if s and trial=='early' and not p and not r:
                            z['uncoupled']=dense(h,B,D,False)
                    trials.append(z)
    report=dict(cuts=raw,control=exact_same_entropy_control(),cross=branch_optima(),
                rows=[dict(d=d,rows=rows(d,2)) for d in [1,2,3,4,5]],trials=trials)
    err=max(abs(t['registered']-t['D']) for t in trials if 'D' in t)
    print('Raw column',raw)
    print(len(trials),'policies,',sum('D' in t for t in trials),'pair matrices. Error',err)
    print('Control',report['control'])
    (ROOT/'results'/'parity.json').write_text(json.dumps(report,indent=2)+'\n',encoding='utf8')
if __name__=='__main__':main()
