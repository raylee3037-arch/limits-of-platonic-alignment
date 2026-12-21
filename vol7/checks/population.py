"""Build small population laws from two-frame counts. Used also by the
optimizer test. The information-theoretic checks in ledger.py are independent.
"""
import json, itertools
from pathlib import Path
import numpy as np
ROOT=Path(__file__).resolve().parents[1]
if not __debug__:raise RuntimeError('Use Python without -O')
KINDS=('silent','rotating','fixed','full')
COS2=np.array([2,1,-1,-2,-1,1],dtype=np.int64)


def record(x,kind):
    i,u=divmod(x,6)
    if kind=='silent':return 0
    if kind=='full':return x
    if kind not in ('rotating','fixed'):raise ValueError(kind)
    pivot=(i%5) if kind=='rotating' else 0
    # bin 0 is the match with the distinguished sixth vertex.
    k=0 if u==5 else min((u-pivot)%5,(pivot-u)%5)
    return i*3+k


def law(kind):
    rows=np.array([record(x,kind) for x in range(60)])
    C=np.eye(int(rows.max())+1,dtype=np.int64)[rows]
    # X=(high,low). 60 possible values. (1+18 on equal lows)/240.
    x=np.arange(60)%6
    raw=1+18*(x[:,None]==x[None,:])
    assert (raw.sum(1)==240).all() and np.ptp(C.sum(0))==0
    J=C.T@raw@C
    # payload table: denominator 48; all 6 directions are in the support.
    a=np.arange(6)
    G=8+3*COS2[(a[:,None]-a[None,:])%6]
    assert (G.sum(1)==48).all() and np.min(G)>0
    counts=np.kron(G,J)
    assert np.array_equal(counts,counts.T) and np.ptp(counts.sum(0))==0
    P=counts/counts.sum(1,keepdims=True)
    return P,len(J),G,J


def harmonics(n):
    t=np.arange(6)*np.pi/3
    return np.repeat(np.sqrt(2)*np.stack([np.cos(t),np.sin(t)],axis=1),n,axis=0)


def conditional(f):
    return f.reshape(6,-1,f.shape[-1]).mean(1)


def error(a,b):
    # a,b are per-phase conditional means. Private controllers independent.
    return 2.-2*np.linalg.svd(a.T@b/6,compute_uv=False).sum()/a.shape[1]


def value(T,X,learn):
    C=X.T@T@X/len(T)
    return 1.-np.square(C).sum()/X.shape[1] if learn else 2.-2*np.trace(C)/X.shape[1]


def model(kind):
    T,n,G,J=law(kind)
    H=harmonics(n)
    target=H/np.sqrt(len(T))
    np.testing.assert_allclose(T@target,.375*target,atol=1e-13)
    vals,V=np.linalg.eigh(T-1/len(T))
    vals=vals[::-1];V=V[:,::-1]
    second=0 if n==1 else float(np.linalg.eigvalsh(J/J.sum(1,keepdims=True))[-2])
    expect={'silent':0,'rotating':.30,'fixed':.75,'full':.75}[kind]
    np.testing.assert_allclose(second,expect,atol=1e-13)
    assert np.min(vals)>-2e-12
    F=V[:,:2]*np.sqrt(len(T))
    assert abs(value(T,F,False)-(2.-2*max(.375,expect)))<2e-12
    assert abs(value(T,F,True)-(1.-max(.375,expect)**2))<2e-12
    means=conditional(F)
    # when full, every top direction (including tied) lives entirely in private space
    top=V[:,vals>vals[1]-1e-10]*np.sqrt(len(T))
    if expect>.375:
        np.testing.assert_allclose(conditional(top),0,atol=1e-12)
    else:
        assert top.shape[1]==2
        np.testing.assert_allclose(target.T@V[:,:2]@V[:,:2].T@target,np.eye(2),atol=1e-12)
    d=error(means,means)
    assert abs(d-(2. if expect>.375 else 0.))<2e-12
    return dict(record=kind,log_states=n,symbols=len(T),payload_counts=G.tolist(),
             log_counts=J.tolist(),centered_spectrum=vals[:-1].tolist(),private_lead=second,
             top_cluster=int(top.shape[1]),optimal_identity=value(T,F,False),
             optimal_learned=value(T,F,True),all_pair_error=float(d))


def near():
    # Sharp worst pairs under the identity loss and under the full current-
    # state prediction bound for a learned head. These are separate losses.
    P,n,_,J=law('rotating')
    vp,A=np.linalg.eigh(J/J.sum(1,keepdims=True))
    G=np.tile(A[:,-3:-1]*np.sqrt(n),(6,1))
    H=harmonics(n)
    assert np.max(abs(H.T@G))<1e-10
    np.testing.assert_allclose(P@G,.30*G,atol=1e-13)
    for learned in (False,True):
        c=.375**2-.30**2 if learned else 2*(.375-.30)
        metric=lambda X: 1.-np.mean((P@X)**2) if learned else value(P,X,False)
        for unit in (0.,.0001,.01,.1,.25,.49,.5,.6,.75,1.,1.2):
            eta=c*unit
            x=np.clip([2*unit,2*unit-1],0,1)
            Y=H*np.sqrt(1-x)+G*np.sqrt(x)
            Z=H*np.sqrt(1-x[::-1])+G*np.sqrt(x[::-1])
            for f in [Y,Z]:
                np.testing.assert_allclose(f.T@f/len(f),np.eye(2),atol=1e-12)
                np.testing.assert_allclose(metric(f)-metric(H),min(eta,c),atol=2e-12)
            d=error(conditional(Y),conditional(Z))
            theory=2-2*np.sqrt(max(0.,1-2*unit))
            assert abs(d-theory)<1e-11
            yield dict(learned=learned,eta=eta,gap=c,leak=x.tolist(),error=d,formula=float(theory))


def main():
    allcases=[model(x) for x in KINDS]
    for x in allcases:
        print(x['record'],x['top_cluster'],x['optimal_identity'],x['optimal_learned'],x['all_pair_error'])
    (ROOT/'results'/'population.json').write_text(json.dumps(dict(
      interfaces=allcases,pair_witnesses=list(near())),indent=2,allow_nan=False)+'\n',encoding='utf8')


if __name__=='__main__':main()
