"""Read one of two allowed phases at each of three independent devices.
All matrices come from the actual two-stage control law. The six payload
modes are integrated via their exact conditional laws given the choices.
"""
import json
from pathlib import Path
from itertools import product
from fractions import Fraction as Q
import numpy as np
from parallel import permutations
if not __debug__:raise RuntimeError('Use Python without -O')
ROOT=Path(__file__).resolve().parents[1]
L=range(6);M=range(10)
# scheduling rule, private first alphabet, whether execution is disclosed
SPECS=[
 ('v',2,False,'3/10','21/64',2),('v',2,True,'3/4','21/64',4),
 ('parity',3,False,'3/20','3/16',2),('parity',3,True,'3/20','3/16',4),
 ('last',3,False,'3/20','3/16',2),('blended',2,False,'3/10','1929/6400',2),
 ('last',2,False,'3/10','3/16',2),('extra',2,False,'3/10','3/8',2)]
# leading signal score for one blurred address: <f,Tf> = 3/8 * 0.80375

def first(i,u,p,b):
    t=u;B=[]
    for _ in range(b):B.append(t);t=p[i][t]
    assert len(set(B))==b and t==u
    B=tuple(sorted(B))
    return (i,B),B.index(u)

def queue(a,v,how):
    # yield public symbol, hidden slot, realized local index and twice its mass
    if how=='v':
        yield a,v//3,v//3,2
    elif how=='parity':
        yield a//2,a%2,a%2,2
    elif how=='blended':
        if a==9:
            for j in (0,1):yield 0,18,j,1
        else:yield 0,2*a+v//3,v//3,2
    elif how=='last':
        for j in (0,1):yield a,0,j,1
    elif how=='extra':
        yield a,0,0,2
    else:raise ValueError(how)

def route(how,b,published):
    perms=permutations(b)
    rows=[];decode={};E=set();S=set()
    for i,u,k,v in product(M,L,M,L):
        e,t=first(i,u,perms,b)
        E.add(e);S.add(t)
        a=(e[0]+k+(e[1][t]+v)//6)%10
        assert a==(i+k+(u+v)//6)%10
        for q,z,j,r in queue(a,v,how):
            assert decode.setdefault((q,z),[a,set()])[0]==a
            decode[q,z][1].add(j)
            label=(e,q,j if published else -1)
            rows.append((u*6+v,j,label,r))
    assert len(E)*len(S)==60
    E2=len({q for q,z in decode})
    S2=len({z for q,z in decode})
    assert len(decode)==E2*S2
    late=sum(len(js)>1 for a,js in decode.values())
    log=sorted({row[2] for row in rows})
    loc=dict(zip(log,range(len(log))))
    X=np.zeros((2,36,len(loc)),dtype=np.int64)
    for l,j,r,n in rows:X[j,l,loc[r]]+=n
    assert (X.sum((0,2))==200).all()
    return X,dict(step1=[len(E)*len(S),len(S)],step2=[E2*S2,S2],late_random_states=late)

def test(how,b,pub,tag,signal,mult):
    X,meta=route(how,b,pub)
    # Two-frame low process: hold both digits (3/4), else refresh both.
    T=108*np.eye(36,dtype=np.int64)+1
    B=X.sum(0)
    all_pairs=B.T@T@B
    agree=sum(x.T@T@x for x in X)
    n=int(all_pairs.sum());freq=all_pairs.sum(1)
    cc=Q(int(agree.sum()),n)
    assert cc*Q(3,8)==Q(signal)
    assert freq.min()>0 and np.ptp(freq)==0
    assert np.array_equal(all_pairs,all_pairs.T)
    assert np.ptp(agree.sum(1))==0
    tag_matrix=all_pairs/freq[:,None]-1/len(freq)
    signal_matrix=(3/8)*agree/freq[:,None]
    # Payload harmonics each see the agree operator. The remaining
    # three centered orders see zero. The constant sees the full log law.
    d=np.linalg.eigvalsh(tag_matrix)[::-1]
    e=np.linalg.eigvalsh(signal_matrix)[::-1]
    assert abs(d[0]-float(Q(tag)))<1e-11
    assert abs(e[0]-float(Q(signal)))<1e-11
    assert int(sum(e>e[0]-1.e-10))*2==mult
    assert min(d[-1],e[-1])>-1e-10
    if len(freq)<=40:
        # Reconstruct the complete native transition on (log,Y).
        g=np.array([8+3*x for x in [2,1,-1,-2,-1,1]])
        G=g[(np.arange(6)[:,None]-np.arange(6))%6]
        P=np.kron(agree,G)+np.kron(all_pairs-agree,8*np.ones((6,6),dtype=int))
        P=P/P.sum(1,keepdims=True)
        check=np.linalg.eigvalsh(P-1/len(P))
        target=np.sort(np.r_[d,e,e,np.zeros(3*len(e))])
        np.testing.assert_allclose(check,target,atol=1e-11)
    second=max(d[0],e[mult//2]) if e[0]>d[0] else d[1]
    print(how,b,pub,len(freq),cc,tag,signal,mult)
    return dict(how=how,b=b,command_published=pub,records=len(freq),**meta,
        match=str(cc),tag=str(tag),signal=str(signal),signal_multiplicity=mult,
        contrast=float(e[0]-d[0]),next_cluster_bound=float(second),
        tag_spectrum=d.tolist(),one_harmonic_spectrum=e.tolist())

def holonomy():
    # Delivery discloses the parity choice, with b1=3. The two copies
    # of the first harmonic are tied. Reflect exactly one local copy.
    vals=np.array(list(product(L,repeat=3)))
    a=np.arange(6)*np.pi/3
    F=np.sqrt(2)*np.stack([np.cos(a),np.sin(a)],1)
    cases=[]
    for flip in (False,True):
        tabs=[];orient={}
        for i in range(3):
            leg=[]
            for j in range(3):
                if i==j:continue
                Q0=np.diag([1,-1 if flip and (i,j)==(0,1) else 1])
                orient[i,j]=Q0
                leg.append(F[vals[:,j]]@Q0)
            np.testing.assert_allclose(np.vstack(leg).T@np.vstack(leg)/432,np.eye(2),atol=1e-13)
            tabs.append(np.mean(leg,axis=0))
        out=[]
        for i,k in ((0,1),(1,2),(2,0)):
            C=tabs[i].T@tabs[k]/216
            j=3-i-k
            np.testing.assert_allclose(C,orient[i,j].T@orient[k,j]/4,atol=1e-13)
            out.append(dict(pair=[i,k],cross=C.tolist(),individual=2.-np.linalg.svd(C,compute_uv=False).sum(),
                            at_identity=2.-float(np.trace(C))))
        hol=np.linalg.multi_dot([np.array(x['cross'])*4 for x in out])
        det=round(np.linalg.det(hol))
        assert det==(-1 if flip else 1)
        assert max(abs(t['individual']-1.5) for t in out)<1e-12
        assert abs(max(t['at_identity'] for t in out)-(2 if flip else 1.5))<1e-12
        cases.append(dict(reflected=flip,edges=out,det=det,best_joint=2 if flip else 1.5))
    return cases

def main():
    results=dict(local=[test(*spec) for spec in SPECS],align=holonomy())
    (ROOT/'results'/'triangle.json').write_text(json.dumps(results,indent=2,allow_nan=False)+'\n',encoding='utf8')

if __name__=='__main__':main()
