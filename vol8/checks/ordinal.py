"""Construct one order attaining the sharp ordinal radius. Cross-check the
pre-specified votes and an explicitly exploratory simultaneous point bound."""
from pathlib import Path
import sys, csv, itertools, math,json
from fractions import Fraction as Q
import numpy as np
from scipy.spatial.distance import squareform, pdist
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'experiments'))
from human import read_actions, read_pics, ROOT, PAIRS, LEFT, RIGHT
if not __debug__:raise RuntimeError("use python without -O")
k=ROOT/'results'

def realize(x,y):
    """Counted swaps exchange two object pairs sharing an anchor, common strict."""
    X=x[RIGHT]-x[LEFT];Y=y[RIGHT]-y[LEFT]
    use=(X!=0)&(Y!=0)
    d=int((X*Y<0).sum())
    a=np.argsort(x,kind='stable').tolist()
    target=np.argsort(y,kind='stable')
    # Move each next target edge to its position in one jump. Count the
    # adjacent strict reversals inside the jump and stop exactly at floor(d/2).
    remain=d//2
    def shared(j,e):
        return (PAIRS[j,0]==PAIRS[e,0] or PAIRS[j,0]==PAIRS[e,1] or
                PAIRS[j,1]==PAIRS[e,0] or PAIRS[j,1]==PAIRS[e,1])
    for i,e in enumerate(target):
        if remain==0:break
        where=a.index(e,i)
        passing=np.asarray(a[i:where],dtype=int)
        if not len(passing):continue
        matches=np.any(PAIRS[passing,:,None]==PAIRS[e,None,:],axis=(1,2))
        good=(x[passing]!=x[e])&(y[passing]!=y[e])&matches
        if good.sum()>=remain:
            where2=i+int(np.flatnonzero(good)[-remain])
            assert shared(a[where2],e)
            a.insert(where2,a.pop(where))
            remain=0
            break
        remain-=int(good.sum())
        a.insert(i,a.pop(where))
    assert remain==0
    rank=np.argsort(a)
    # Positive definite by strict diagonal dominance. Unit norm vectors.
    G=np.eye(60)-squareform((rank+1)/(60*len(rank)))
    points=np.linalg.cholesky(G)
    points-=points.mean(axis=0)
    dist=pdist(points,'sqeuclidean')
    assert np.array_equal(np.argsort(dist),a)
    pred=dist[RIGHT]-dist[LEFT]
    err=[int((use&(z*pred<0)).sum())for z in (X,Y)]
    assert err==[d//2,d-d//2]
    return dict(count=int(use.sum()),opposite=d,attained=err),rank.tolist()

def votes(data,names):
    orig=json.loads((k/'norms.json').read_text(encoding='utf8'))['validation']
    discovery=orig['discovery_columns_zero_based']
    final={}
    for name,cols in data.items():
        J=[i for i in range(cols.shape[1])if i not in discovery[name]]
        final[name]=np.stack([squareform(c)for c in cols[:,J].T])
    rows=list(csv.DictReader((k/'votes.csv').open(encoding='utf8')))
    assert len(rows)==3*512
    discoveries=[]
    def binomial(s,n):
        return Q(sum(math.comb(n,r)for r in range(s,n+1)),2**n)
    for z in rows:
        u,v,w=(int(z[l])for l in ['anchor0','closer_first0','closer_second0'])
        f,g=final[z['first']],final[z['second']]
        p=int((f[:,u,v]<f[:,u,w]).sum())
        q=int((g[:,u,v]>g[:,u,w]).sum())
        assert p==int(z['val_first']) and q==int(z['val_second'])
        adj=max(binomial(p,len(f)),binomial(q,len(g)))*len(rows)
        if adj<=Q(1,20):
            discoveries.append(dict(first=z['first'],second=z['second'],rank=int(z['rank']),
                names=[names[i] for i in (u,v,w)],adjusted=str(adj),votes=[p,len(f),q,len(g)]))
    return discoveries

def main():
    X,names=read_actions()
    all_data={'actions':X,**read_pics()}
    res={'exploratory_single_contrasts':votes(X,names)}
    ranks={}
    for name,D in all_data.items():
        for i,j in itertools.combinations(D,2):
            x,y=[np.nanmean(D[t],axis=1)for t in (i,j)]
            if name!='actions':x,y=np.rint(x*360),np.rint(y*360)
            tag=name+'_'+i+'_'+j
            res[tag],ranks[tag]=realize(x,y)
            print(tag,res[tag],flush=True)
    print(res['exploratory_single_contrasts'])
    for f,d in [('ordinal',res),('orders',ranks)]:
        (k/(f+'.json')).write_text(json.dumps(d,indent=2)+'\n',encoding='utf8')
if __name__=='__main__':main()
