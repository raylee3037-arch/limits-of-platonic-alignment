"""The two finite worlds. Integer checks run on the observable coordinates."""
from collections import Counter
from itertools import product, combinations, permutations
from fractions import Fraction as Q
from math import log2, fsum
from pathlib import Path
import json, os
import numpy as np

out = Path(os.environ.get('RELEASE_CHECK_OUTPUT',Path(__file__).resolve().parents[1]/'results'))
out.mkdir(exist_ok=True)
def save(name, data):
    (out/(name+'.json')).write_text(json.dumps(data, indent=2, sort_keys=True, ensure_ascii=False)+'\n', encoding='utf8')

triples = list(product(range(4), repeat=3))
edges = list(combinations(range(4), 2))
cyc = [((-a-b-c)%4,a,b,c) for a,b,c in triples]
spl = [(a^b^c,a,b,c) for a,b,c in triples]
def orient(x):
    a,b,c=x[1:]
    if len({a,b,c})!=3: return 0
    p=[a,b,c,6-a-b-c]
    return (-1)**sum(x>y for j,x in enumerate(p) for y in p[j+1:])
def view(x,e): return tuple(x[i] for i in e)
def shifted(x): return ((x[0]+2)%4,*x[1:])
def family(x,e):
    a,b=view(shifted(x),e)
    return 'U' if a==b else ('V' if (a-b)%4==2 else 'W')
def kind(x):
    if orient(x):return 'D'
    return 'A' if max(Counter(shifted(x)).values())==3 else 'B'
def split(x):
    a,b,c=x[1:]
    return a ^ [0,2,3,1][b] ^ [0,3,1,2][c]
def cyclic(x):return (x[1]+2*x[2]+3*x[3])%4//2
def flat(xs,p):
    return all(all(sum(v for x,v in zip(xs,p) if view(x,e)==ij)==sum(p)/Q(16)
                    for ij in product(range(4),repeat=2)) for e in edges)
def entropy(p):return -fsum(float(v)*log2(float(v)) for v in p if v>0)
def base_checks():
    for i in range(1,4):
        for e in combinations(range(4),i):
            assert Counter(view(x,e) for x in cyc)==Counter(view(x,e) for x in spl)
            grams=[]
            for xs in (cyc,spl):
                marg=set(view(x,e) for x in xs)
                assert len(marg)==4**i
                axis=e+tuple(j for j in range(4) if j not in e)
                p=np.zeros((4,)*4,dtype=int)
                for x in xs:p[x]=1
                A=p.transpose(axis).reshape(4**i,-1)
                g=A@A.T
                assert np.array_equal(g@g,16*g) and g.trace()==64
                grams.append(g)
    sign=np.array([orient(x) for x in cyc])
    assert list(sign)==[orient(x) for x in spl]
    assert Counter(sign)=={-1:12,0:40,1:12}
    for k in range(4):
        ys=[x for x in spl if split(x)==k]
        assert len(ys)==16 and flat(ys,[1]*16)
        assert {orient(x) for x in ys}==({0,-1} if k==0 else {0,1})
    for k in range(2):
        ys=[x for x in cyc if cyclic(x)==k]
        assert len(ys)==32 and flat(ys,[1]*32)
    K=np.array([[8,-4,-2,1],[-4,8,1,-2],[-2,1,0,0],[1,-2,0,0]],int)
    assert K.sum()==4
    for x in cyc:
        assert sum(K[view(x,e)] for e in edges)==48*int(x in [(0,)*4,(1,)*4])
    result={}
    for key,group in [('cyclic',cyc),('split',spl)]:
        # Use the actual pair matrices and enumerate half-space intersections in the six free dimensions.
        from scipy.spatial import HalfspaceIntersection
        M=np.array([[int(view(x,e)==v) for x in group] for e in edges for v in product(range(4),repeat=2)])
        T=np.array(triples)
        if key=='cyclic':
            L=T@np.array([[2,-1,1],[1,2,-1],[-1,1,2]])%4
            B=np.stack([np.array(s)[L] for s in [[1,0,-1,0],[0,1,0,-1]]],axis=2).reshape(64,6)
            assert len(set(map(tuple,L)))==32 and np.all(L.sum(1)%2==0)
            assert np.array_equal(B[:,1::2].sum(1),-2*sign)
            assert np.array_equal(B.T@B,32*np.eye(6,dtype=int))
        else:
            B=np.array([[(-1)**sum((a&b).bit_count() for a,b in zip(t,p))
                         for p in permutations([1,2,3])] for t in triples])
        assert np.linalg.matrix_rank(M)==58 and np.linalg.matrix_rank(B)==6 and not (M@B).any()
        verts=HalfspaceIntersection(np.c_[-B,-np.ones(64)],np.zeros(6)).intersections
        V=np.rint(verts*2).astype(int)
        assert np.max(abs(V-verts*2))<1e-8
        density2=2+V@B.T
        assert density2.min()==0 and not (density2%2).any()
        assert (M@density2.T==8).all()
        dist=Counter()
        for row in density2:
            assert np.linalg.matrix_rank(B[row==0])==6
            dist[sum(int(i>0) for i in row)]+=1
        if key=='cyclic':
            assert dist=={32:12,52:32}
            for s in [-1,1]:
                allowed=density2[:,sign==-s].sum(1)==0
                assert allowed.sum()==1 and np.array_equal(density2[allowed][0],2*(1+s*sign))
                assert entropy([(1+s*int(r))/64 for r in sign])==45/8
            assert all(set(row)=={0,4} or Counter(row)=={0:12,2:40,4:12} for row in density2)
        else: assert dist=={16:8}
        result[key]={'pair_operator_rank':58,'vertex_support':dict(dist)}
    result['ordered_triples_by_sign']={str(int(k)):int(n) for k,n in Counter(sign).items()}
    for s in [1,-1]:
        pts=[x for x in cyc if orient(x)!=-s]
        inc={'U':(0,2,2),'V':(1,2,0),'W':(1,0,2)}
        deg={'D':(0,2,4),'A':(3,3,0),'B':(2,0,4)}
        tall=Counter()
        for e in edges:
            for v in product(range(4),repeat=2):
                row=[x for x in pts if view(x,e)==v]
                t=family(row[0],e); tall[t]+=1
                hist=Counter(map(kind,row))
                assert tuple(hist[k] for k in 'DAB')==inc[t]
        for x in pts:
            hist=Counter(family(x,e) for e in edges)
            assert tuple(hist[k] for k in 'UVW')==deg[kind(x)]
        assert tall=={'U':24,'V':24,'W':48}
    result['pair_messages_per_sign']=dict(tall)
    save('geometry',result)
    print('64-word geometry, 14 cuts, 52 vertices across both laws and 192 signed rows validated.')

if __name__=='__main__': base_checks()
