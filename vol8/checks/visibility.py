"""Exact writer constructions for all four-site prices. Rational posterior rows.
A cell is a dict from whole words to positive integer multiplicities.
No library LP solver. Private code is the position of the word within the cell.
"""
from collections import Counter,defaultdict
from fractions import Fraction as Q
from itertools import product,permutations,combinations
from math import log2
from pathlib import Path
import json
from latin import V
if not __debug__:raise RuntimeError("use python without -O")
ROOT=Path(__file__).resolve().parents[1]
def group(split):
    return (lambda x,y:x^y)if split else(lambda x,y:(x+y)%4)

def words(split):
    op=group(split)
    return [w for w in product(V,repeat=4) if op(op(w[0],w[1]),op(w[2],w[3]))==0]

def perm(s):
    return sorted(set(permutations(map(int,s))))

def visible_triples(split,det):
    if split:
        f=(0,2,3,1)
        D={(a,f[a],a^f[a]):1 for a in V}
    elif det:
        W=[w[1:]for w in words(False)if w[0]==0]
        D=next({w:1 for w in v}for v in combinations(W,8)
               if all(len(set(Counter(w[j] for w in v).values()))==1
                      and len(set(w[j] for w in v))==4 for j in range(3)))
        return [D,{w:1 for w in W if w not in D}],[Q(1,2)]*2
    else:
        D={w:1 for w in ((0,0,0),(0,1,3),(1,0,3),(1,2,1),(2,1,1),(2,2,0))}
        D[3,3,2]=2
    op=group(split)
    return [{(x,op(y,t),op(z,t if split else -t)):v for (x,y,z),v in D.items()}for t in V],[Q(1,4)]*4

def hidden_triples(split,det):
    if split:
        C=perm("123")
        B=[perm(s)for s in ('011','022','033')]
        rows=[{B[0][i]:1,B[1][i]:1,B[2][i]:1,C[i]:1}for i in range(3)]
        if det:return rows+[{(0,0,0):1,**{w:1 for w in C[3:]}}],[Q(1,4)]*4
        return rows+[{(0,0,0):1,w:3}for w in C[3:]],[Q(1,4)]*3+[Q(1,12)]*3
    B,C,D,E=map(perm,('013','022','112','233'))
    if det:return visible_triples(False,True)
    rows=[{B[i]:4,C[i//2]:2,D[1+(i>=2)]:1,E[1+(i>=2)]:1}for i in range(6)]
    rows+=[{(0,0,0):2,D[i]:3,E[i]:3}for i in range(2)]
    return rows,[Q(1,8)]*6+[Q(1,6),Q(1,12)]

def rewrite(split,visible,det):
    # Cells for an arbitrary current label follow by translating all coordinates.
    # The remaining factors retain their physical order.
    r,t=(visible_triples if visible else hidden_triples)(split,det)
    op=group(split)
    G=[]
    for i in V:
        cells=[]
        for a in V:
            for u,r0 in zip(t,r,strict=True):
                c={}
                for v,m in r0.items():
                    w=list(v);w.insert(i,0)
                    c[tuple(op(l,a)for l in w)]=m
                cells.append((u/4,c))
        G.append(cells)
    return G

def visible_bank(split):
    W=words(split)
    if split:
        f=(0,2,3,1)
        D=[(f[a],b,f[f[a^b]],a^f[b]) for a,b in product(V,repeat=2)]
        return [(Q(1,4),{(a,b,c^t,d^t):1 for a,b,c,d in D})for t in V]
    return [(Q(1,2),{w:1 for w in W if ((w[1]+2*w[2]+3*w[3])%4)//2==t})for t in (0,1)]

def c_groups(a,b):
    # The six permutations of aabb split into three complementary pairs.
    P=[w for w in sorted(set(permutations((a,a,b,b)))) if w[0]==a]
    return [[w,tuple(b if i==a else a for i in w)] for w in P]

def b_groups(a):
    # The 12 permutations of a a (a-1) (a+1) split into three derangements.
    def make(i,d):
        w=[a]*4;w[i]=(a-1)%4;w[(i+d)%4]=(a+1)%4
        return tuple(w)
    return [[make(i,d)for i in V] for d in (1,2,3)]

def hidden_bank(split,det=False):
    if split:
        if det:return visible_bank(True)
        # Split the 24 all-distinct words into six sets of four.
        L=[tuple((w[j:]+w[:j]) for j in V) for w in permutations(V) if w[0]==0]
        A={tuple([i]*4):1 for i in V}
        out=[]
        for t in range(3):
            D={w:1 for a,b in combinations(V,2)for w in c_groups(a,b)[t]}
            out.append((Q(1,4),{**D,**{w:1 for w in L[t]}}))
            out.append((Q(1,12),{**A,**{w:3 for w in L[t+3]}}))
        return out
    out=[]
    for low in (0,1):
        for t in (0,1):
            # b_a=1/4 for parity 'low', otherwise 1/2.
            D={}
            for a in V:
                small=a%2==low
                if small:D[tuple([a]*4)]=1
                for G in ([b_groups(a),c_groups(a,a+2)]if a<2 else [b_groups(a)]):
                    D.update({w:1 if small else 2 for w in G[2 if small else t]})
            out.append((Q(1,4),D))
    if not det:return out
    # Take the low cells once and the high cells in two disjoint copies.
    return [(Q(1,2),{w:1 for _,c in out[2*t:2*t+2] for w in c})for t in (0,1)]

def entropy(p):
    return -sum(float(x)*log2(float(x)) for x in p if x)

def flat(c,i,known):
    for a in V:
        f={w:r for w,r in c.items() if w[i]==a}
        N=sum(f.values())
        if not N:continue
        tests=[Counter() for j in V]
        for w,p in f.items():
            for j in V:
                if i!=j:tests[j][w[j]]+=p
        for b in V:
            assert 4*sum(s[b]for s in tests)==3*N
            if known:assert all(4*tests[j][b]==N for j in V if j!=i)

def verify(split,vis,bank,det,cells,i=None):
    W=words(split)
    total=Counter()
    pre=post=0;H=0;probs=[];enc=defaultdict(dict)
    for k,(t,c)in enumerate(cells):
        assert min(c.values())>0 and t>0
        N=sum(c.values())
        pre=max(pre,len(c));probs.append(t)
        for j in (V if bank else [i]):
            flat(c,j,vis)
            counts=[sum(w[j]==a for w in c)for a in V]
            if bank:assert all(4*sum(p for w,p in c.items() if w[j]==a)==N for a in V)
            else:assert max(counts)==len(c)
            post=max(post,max(counts))
        H+=float(t)*entropy([Q(v,N)for v in c.values()])
        for w,v in c.items():
            total[w]+=t*v/N
            enc[''.join(map(str,w))][k]=str(64*t*v/N)
    assert set(total)==set(W)and set(total.values())=={Q(1,64)}
    assert all(sum(map(Q,c.values()))==1 for c in enc.values())
    if det:assert all(len(c)==1 for c in enc.values())
    M= (16 if split else 32 if (vis or det) else 22)if bank else(
          4 if split else 8 if det else 7 if vis else 4)
    assert pre==M
    assert post== (4 if split else 8 if vis or det else 6) if bank else post==pre
    exp=(4 if split else 5 if vis or det else 35/8) if bank else (
        2 if split else 3 if det else 11/4) if (vis or det)else 2-3/16*log2(3)
    if bank and split and not(vis or det):exp=4-3/16*log2(3)
    assert abs(H-exp)<1e-10,(exp,H)
    hpub=entropy(probs)
    rand=sum(entropy(list(map(Q,c.values()))) for c in enc.values())/64
    assert abs(hpub+H-6-rand)<1e-10
    return dict(peak=pre,post_peak=post,H=H,H_after=H-(2 if bank else 0),
                public_symbols=len(cells),H_public=hpub,H_write=rand,
                masses=list(map(str,probs)),writer=enc)

def capacity_witness():
    # Check a short dual certificate, distinct from elimination in latin.py.
    v=((8,-4,-2,1),(-4,8,1,-2),(-2,1,0,0),(1,-2,0,0))
    assert sum(map(sum,v))==4
    for w in words(False):
        assert sum(v[a][b] for a,b in combinations(w,2))==48*int(w in [(0,)*4,(1,)*4])
    A=[w[1:]for w in words(False)if w[0]==0]
    def separate(s,t):return all(x!=y for x,y in zip(s,t))
    D=[(a,b)for a,b in combinations(A,2) if separate(a,b)]
    def gaps(a,b):
        r=[v for v in A if separate(a,v)and separate(b,v)]
        return [(i,s)for i in range(3)for s in V if s not in (a[i],b[i]) and all(v[i]!=s for v in r)]
    assert len(D)==48 and all(len(gaps(a,b))==1 for a,b in D)

def main():
    capacity_witness()
    out={}
    for split,vis,bank,det in product((0,1),repeat=4):
        name='-'.join(['split'if split else'cyclic','hint'if vis else'blind',
                      'bank'if bank else'rewrite','det'if det else'rand'])
        if bank:
            c=visible_bank(split) if vis else hidden_bank(split,det)
            ans=verify(split,vis,bank,det,c)
        else:
            r=rewrite(split,vis,det)
            ans=verify(split,vis,bank,det,r[0],0)
            for i in (1,2,3):
                other=verify(split,vis,bank,det,r[i],i)
                assert all(other[k]==ans[k]for k in ans if k!='writer')
        out[name]=ans
        print(name,ans['peak'],ans['post_peak'],*[round(ans[k],7)for k in ('H','H_write')])
    (ROOT/'results'/'visibility.json').write_text(json.dumps(out,indent=1)+'\n',encoding='utf8')
if __name__=='__main__':main()
