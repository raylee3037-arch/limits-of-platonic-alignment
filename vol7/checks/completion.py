"""Does the weakest pair extend to the third device at its exact optimum?
Do the 199 matched permutations have larger *true in-table* joint gaps?

Float searches propose vectors and prices only. Use --verify to reconstruct
all weighted tables from the archive and check witnesses using integers.
"""
import os
for k in ('OMP_NUM_THREADS','OPENBLAS_NUM_THREADS','MKL_NUM_THREADS'):os.environ[k]='1'
import argparse, json, numpy as np, time
from fractions import Fraction as F
from triad import (ROOT,replay,labels,gram,whiten,dual,ints,lower,minors,
                   SCALE,EDGES)
if not __debug__: raise RuntimeError("Use Python without -O")
PATH=ROOT/'results'/'completion.json'


def block(G,i,j,cap):
    # In concatenated coordinates this is cap*I minus the Hermitian dilation.
    return np.block([[cap*G[i][i],-SCALE*G[i][j]],
                     [-SCALE*G[j][i],cap*G[j][j]]])


def exact_total(G,stored=None):
    # y,z are approximate unit directions at F and E, x extends them at K.
    if stored is None:
        T,L=whiten(G)
        D,U,V=np.linalg.svd(T[2],full_matrices=False)
        y,z=D[:,0],V[0]
        a,b=T[0]@y,T[1]@z
        d=b-a
        x=a+np.clip(-a@d/(d@d),0,1)*d
        witnesses=ints([x,y,z],L)
    else:witnesses=stored['vectors']
    x,y,z=witnesses
    # Full strict upper, then an upper on the second root by a codimension
    # one restriction. Only the first vector's F part occurs in this penalty.
    cap=1536436; second=1360000
    up=minors(block(G,1,2,cap))
    A=block(G,1,2,second)
    vec=G[1][1]@np.array(y,dtype=object)
    A[:len(vec),:len(vec)]+=np.outer(vec,vec)
    rank=minors(A)
    r=lower(G,1,2,y,z)
    ext=min(lower(G,0,1,x,y),lower(G,0,2,x,z))
    assert r==1536435 and ext>1670000
    # For the direct sum angle, sin^2 <= (cap-r)/(cap-second).
    # The sum of the two squared unit-vector errors is <= 4 sin^2.
    assert 4*F(cap-r,cap-second)<F(7,1000)**2
    assert F(ext-cap,SCALE)>F(7,1000)
    return dict(vectors=witnesses,pair_lower=r,pair_upper=cap,second_upper=second,
                extension_lower=ext,upper_minor_bits=up,second_minor_bits=rank)


def proposal(G):
    T,L=whiten(G)
    ws,diag,_,_=dual(T,L)
    pairs=[];rho=[]
    for k,(i,j) in enumerate(EDGES):
        U,d,V=np.linalg.svd(T[k],full_matrices=False)
        pairs.append(ints([U[:,0],V[0]],[L[i],L[j]]));rho.append(d[0])
    return dict(two=pairs,weights=ws,diagonal=diag,edge=int(np.argmin(rho)))


def evaluate(G,cert,observed):
    w,d=cert['weights'],cert['diagonal']
    assert min(w)>=0 and sum(w)==SCALE
    for row in [w,d]+[a for v in cert['two'] for a in v]:
        assert all(type(a) is int for a in row)
    A=np.block([[2*d[i]*G[i][i] if i==j else -w[EDGES.index(tuple(sorted([i,j])))]*G[i][j]
        for j in range(3)] for i in range(3)])
    minors(A)
    lo=min(lower(G,i,j,*cert['two'][k]) for k,(i,j) in enumerate(EDGES))
    high=sum(d)
    bound=1206238 if observed else 1100000
    i,j=EDGES[cert['edge']]
    minors(block(G,i,j,bound))
    assert lo<bound
    if observed:
        f=cert['three']
        bot=min(lower(G,i,j,f[i],f[j]) for i,j in EDGES)
        assert lo==1206237 and bot==1140270 and high==1140276
        assert lo-high>0 and bound-bot<70000
        return dict(pair_lo=lo,pair_hi=bound,three_lo=bot,three_hi=high,
                    gap_lower=lo-high,gap_upper=bound-bot)
    assert high<lo-100000 and bound<1140270
    return dict(pair_lo=lo,pair_hi=bound,three_hi=high,gap_lower=lo-high)


def main(check):
    t=time.monotonic()
    stored=json.loads(PATH.read_text(encoding='utf8')) if check else {}
    d=replay.load();keep=~d['fit']
    ref=json.loads((ROOT/'results'/'replay.json').read_text(encoding='utf8'))
    tab=labels(d,ref['cases']['one_bit']['local_tables'])
    exact=json.loads((ROOT/'results'/'triad.json').read_text(encoding='utf8'))
    truth=exact['results']['one_bit_held_difference']
    G,_=gram(d,tab,keep,False)
    a=exact_total(G,stored.get('total'));print('total',a['extension_lower'],flush=True)
    G,meta=gram(d,tab,keep,True)
    assert meta==truth['metadata']
    orig=evaluate(G,dict(truth,edge=1),True);print('observed',orig,flush=True)
    rows=[];num=np.flatnonzero(keep)
    for k,perm in enumerate(replay.permutations(d)):
        y=[r.copy() for r in tab]
        for v,p in zip(y,perm):
            for key in ('person','kind'):assert np.array_equal(d[key][num],d[key][num[p]])
            assert np.array_equal(np.sort(p),np.arange(len(num)))
            v[num]=v[num[p]]
        G,mm=gram(d,y,keep,True)
        assert mm==meta
        c=stored['null'][k]['certificate'] if check else proposal(G)
        r=evaluate(G,c,False)
        rows.append(dict(trial=k+1,certificate=c,**r))
        if (k+1)%40==0:print(k+1,round(time.monotonic()-t,2),flush=True)
    assert len(rows)==199
    low=min(r['gap_lower'] for r in rows)
    out=dict(scale=SCALE,total=a,difference=orig,null=rows,
             seed=ref['seed'],minimum_certified_null_gap=low)
    if check:assert out==stored
    else:PATH.write_text(json.dumps(out,separators=(',',':'),allow_nan=False)+'\n',encoding='utf8')
    print('all 199 matched comparisons verified on integers',low,round(time.monotonic()-t,2))

if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--verify',action='store_true')
    main(p.parse_args().verify)
