"""Can an optimal common output on the replayed events be anything
but the injected scheduler? This only uses incidence and positive mass.
Use the full training and full held pools separately, never their union.
"""
import sys,json
from pathlib import Path
ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/'experiments'))
import replay
import numpy as np
if not __debug__:raise RuntimeError('Use Python without -O')


def main():
    d=replay.load()
    fit=d['fit']
    for tagged in (False,True):
        n=18 if tagged else 6
        rows=[]
        for j,sl in enumerate(replay.SL):
            u,z,_=replay.coding(d,sl)
            ix=[5-u,u,(u+3)%6][j]
            tag=np.array([int(c) for c in ['010212','001221','012210'][j]])[u]
            a,b=np.indices(u.shape)
            col=np.stack([z[a,b,(ix+3*s)%6] for s in (0,1)],2)
            if tagged:col+=6*tag[:,:,None]
            rows.append(col)
        for s in (0,1):
            for keep in (fit,~fit):
                seen=[np.unique(x[keep,:,s]) for x in rows]
                assert all(len(seen[i])==n for i in ([0,1,2] if keep is fit else [1,2]))
                hubs=[]
                for i,j in replay.PAIRS:
                    # One row reaching every supported column, and every
                    # remaining row sharing at least one column, suffice.
                    a=np.bincount((n*rows[i][keep,:,s]+rows[j][keep,:,s]).ravel(),
                                  minlength=n*n).reshape(n,n)
                    a=a[np.ix_(seen[i],seen[j])]
                    assert np.all(a.sum(axis=1)>0) and (a>0).all(axis=1).any()
                    hubs.append(int((a>0).all(axis=1).sum()))
                    if not tagged:assert (a>0).all()
                weights=[1,2,2,2,2,1]
                match=np.isin(rows[0][fit,:,s],seen[0])
                count=int((match@weights).sum())
                assert 2*count>10*int(fit.sum())
                print('tag',int(tagged),'bank',s,'pool',int(keep.sum()),'hubs',hubs,
                      'K training mass represented',count,'/',10*int(fit.sum()))
    print('24 connected empirical pair supports. Both E and F always retain full support.')

if __name__=='__main__':main()
