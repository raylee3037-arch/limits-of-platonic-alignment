"""Uniform pairwise upper bounds on any re-encoding of the replay menu.
Use integer congruence plus strict diagonal dominance as a certificate.
"""
import numpy as np
from pathlib import Path
from itertools import product
import sys,json,csv,math
ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/'experiments'))
import replay
if not __debug__: raise RuntimeError('Do not disable verification')


def obs(d,sl):
    u,z,_=replay.coding(d,sl)
    for name in ('open_loop','visible'):
        for _,_,s,_ in replay.menu(name):
            a=np.take_along_axis(z,s[u][...,None],2)[...,0]
            yield 6*u+a


def table(x,y):
    wt=np.array([1,2,2,2,2,1],dtype=np.int64)
    n=np.zeros((36,36),dtype=np.int64)
    for j in range(6):np.add.at(n,(x[:,j],y[:,j]),wt[j])
    n=n[n.sum(1)>0][:,n.sum(0)>0]
    assert n.sum()==len(x)*10
    return n


def measure(n):
    r=n.sum(1);c=n.sum(0);N=int(r.sum())
    W=N*n-np.outer(r,c)
    T=W/(N*np.sqrt(np.outer(r,c)))
    rho=np.linalg.svd(T,compute_uv=False)[0]
    return float(rho)


def certify(n,top,den):
    r=n.sum(1);c=n.sum(0);N=int(r.sum())
    W=den*(N*n-np.outer(r,c))
    A=np.block([[N*top*np.diag(r),W],[W.T,N*top*np.diag(c)]])
    assert np.array_equal(A,A.T)
    # A congruent to a positive strictly diagonally dominant matrix is
    # positive definite; R nonsingular follows from positivity itself.
    B=np.linalg.inv(np.linalg.cholesky(A)).T
    cap=math.isqrt((2**63-1)//int(np.abs(A).max()))
    for scale in (cap-A.shape[0],10**7):
        R=np.rint(B*(scale/np.abs(B).sum(0).max())).astype(np.int64)
        if scale<10**7:
            assert int(np.abs(A).max())*int(np.abs(R).sum(0).max())**2<2**63
            D=R.T@A@R
        else:
            R=R.astype(object)
            D=R.T@A.astype(object)@R
        assert np.array_equal(D,D.T)
        # Cast before summing absolute values to avoid row-sum overflow.
        Z=D.astype(object)
        gap=int((2*np.diag(Z)-np.abs(Z).sum(1)).min())
        if gap>0:return gap,bool(scale>=10**7)
    raise AssertionError((top,den,n.shape,measure(n)))


def main():
    d=replay.load()
    full=[list(obs(d,z)) for z in replay.SL]
    results=[];allrows=[]
    for key,g in [('fit',d['fit']),('held',~d['fit'])]:
        for a,b in replay.PAIRS:
            name=replay.VIEWS[a]+replay.VIEWS[b]
            tab=[(i,j,table(full[a][i][g],full[b][j][g])) for i,j in product(range(18),repeat=2)]
            corr=[measure(n) for _,_,n in tab]
            k=int(np.argmax(corr))
            top=math.ceil(100*max(corr)+.1)
            verified=[]
            for (i,j,n),rho in zip(tab,corr):
                gap,big=certify(n,top,100)
                verified.append((gap,big))
                allrows.append(dict(sample=key,pair=name,first=i,second=j,rows=len(n),cols=n.shape[1],
                        maximal_correlation=rho,strict_cap_over_100=top,integer_margin=gap,bigint=int(big)))
            r=dict(sample=key,pair=name,tests=len(tab),largest=max(corr),
                   witness=list(tab[k][:2]),strict_cap=top/100,
                   minimum_diagonal_margin=min(z[0] for z in verified),
                   bigint_cases=sum(z[1] for z in verified))
            print(r,flush=True);results.append(r)
    (ROOT/'results'/'archive_bound.json').write_text(json.dumps(results,indent=2)+'\n',encoding='utf8')
    with (ROOT/'results'/'archive_bound.csv').open('w',encoding='utf8',newline='') as f:
        w=csv.DictWriter(f,list(allrows[0]));w.writeheader();w.writerows(allrows)


if __name__=='__main__':main()
