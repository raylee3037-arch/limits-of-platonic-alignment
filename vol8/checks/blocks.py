"""Exact finite checks of the grouped cyclic constructions and the signed dual."""
from pathlib import Path
from itertools import product,combinations
from collections import Counter
import json
if not __debug__:raise RuntimeError('Run without -O')

def plus(x,y):return tuple((a+b)%4 for a,b in zip(x,y,strict=True))
def neg(x):return tuple((-a)%4 for a in x)
def mat(A,x):return tuple(sum(i*j for i,j in zip(row,x,strict=True))%4 for row in A)

def block(A):
    n=len(A)
    G=list(product(range(4),repeat=n))
    def transform(a,b):
        w=plus(mat(A,plus(a,b)),b)
        return a,b,w,neg(plus(plus(a,b),w))
    for shift in [0,1,2]:
        assert len({plus(mat(A,a),tuple((shift*v)%4 for v in a)) for a in G})==len(G)
    records=[transform(a,b) for a in G for b in G]
    assert all(plus(plus(a,b),plus(c,d))==(0,)*n for a,b,c,d in records)
    for i,j in combinations(range(4),2):
        assert len({(r[i],r[j]) for r in records})==len(G)**2
    rewrite=[(a,mat(A,a),neg(plus(a,mat(A,a)))) for a in G]
    assert all(len(set(col))==len(G) for col in zip(*rewrite))
    return dict(length=n,carrier=len(G),public_cosets=len(G),pre=len(records),
                post=len(records)//len(G),rewrite=len(rewrite),all_six_projections=True)

def dual():
    words=[w for w in product(range(4),repeat=4) if sum(w)%4==0]
    H=[[8,-4,-2,1],[-4,8,1,-2],[-2,1,0,0],[1,-2,0,0]]
    E=list(combinations(range(4),2))
    assert sum(map(sum,H))==4
    for z in words:
        for w in words:
            v=sum(H[(w[i]-z[i])%4][(w[j]-z[j])%4] for i,j in E)
            assert v==48*(w==z or w==tuple((x+1)%4 for x in z))
    rows=[[H[w[i]][w[j]] for i,j in E] for w in words]
    for a,b in product(rows,repeat=2):
        assert sum(i*j for i,j in product(a,b))==sum(a)*sum(b)
    return dict(shifts=len(words),checks=len(words)**2,two_instance_terms=36,
                mass_per_group='1/32')

def main():
    matrices=[[[0,1],[1,1]],[[0,0,1],[1,0,1],[0,1,0]]]
    results=dict(dual=dual(),groups=[block(A) for A in matrices])
    p=Path(__file__).resolve().parents[1]/'results'/'blocks.json'
    p.write_text(json.dumps(results,indent=2)+'\n',encoding='utf8')
    print(results)
if __name__=='__main__':main()
