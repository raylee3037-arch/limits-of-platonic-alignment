"""Exact table counts for disjoint odd-one-out triples, using only test annotations.
Certificates use anonymous first-occurrence indices. Deterministic search replay.
"""
import sys,json,heapq
from pathlib import Path
from itertools import combinations
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'experiments'))
from triplets import read,SOURCES,ROOT
if not __debug__:raise RuntimeError('Run without -O')

def edges(rows,q,full,allnames):
    ids={};g=[]
    for _,d in rows:
        lab={}
        for a,p in d.items():
            if not allnames and a.strip().lower()=='overall':continue
            if 2*max(p)<=q or (full and max(p)<q):continue
            if a not in ids:
                ids[a]=len(g);g.append(set())
            lab[ids[a]]=p.index(max(p))
        for i,j in combinations(lab,2):
            if lab[i]!=lab[j]:
                g[i].add(j)
                g[j].add(i)
    return g

def peel(g,k):
    left=set(range(len(g)))
    deg=list(map(len,g))
    queue=[x for x in range(len(g)) if deg[x]<k]
    for v in queue:
        left.remove(v)
        for w in sorted(g[v]&left):
            deg[w]-=1
            if deg[w]==k-1:queue.append(w)
    return left,queue

def clique(g):
    # A certified lower bound suffices. Branch on the candidates using a
    # simple greedy independent-set bound for the size of any extension.
    best=()
    def rec(part,left):
        nonlocal best
        if len(part)>len(best):best=part
        if len(part)+len(left)<=len(best):return
        layers=[]
        for x in sorted(left,key=lambda x:(-len(g[x]),x)):
            for layer in layers:
                if not layer&g[x]:
                    layer.add(x)
                    break
            else:layers.append({x})
        for k in range(len(layers)-1,-1,-1):
            if len(part)+k+1<=len(best):return
            for x in sorted(layers[k]):
                left.remove(x)
                rec(part+(x,),left&g[x])
    # A clique of size at least four survives peeling vertices of degree <3.
    rec((),peel(g,3)[0])
    assert len(best)>=4 and all(i in g[j] for i,j in combinations(best,2))
    return best

def colour(g,lower,k):
    # Vertices outside the k-core can always be reinserted in reverse order.
    left,order=peel(g,k)
    col={}
    checks=0
    def rec(m):
        nonlocal checks
        checks+=1
        if checks>200000:raise RuntimeError('work bound exceeded')
        if not left:return True
        def key(v):
            return (len({col[x] for x in g[v] if x in col}),len(g[v]&left),len(g[v]),-v)
        v=max(left,key=key)
        used={col[x] for x in g[v] if x in col}
        if len(used)>=k:return False
        left.remove(v)
        # Colours not yet used are exchangeable. Try just the least new name.
        for a in range(min(m+1,k)):
            if a in used:continue
            col[v]=a
            if rec(max(m,a+1)):return True
            del col[v]
        left.add(v)
        return False
    frozen=[v for v in lower if v in left]
    for j,v in enumerate(frozen):
        col[v]=j
        left.remove(v)
    if not rec(len(frozen)):return None,checks
    for v in reversed(order):
        seen={col[x] for x in g[v] if x in col}
        col[v]=min(set(range(k))-seen)
    assert len(col)==len(g) and all(0<=col[i]<k for i in col)
    assert all(col[x]!=col[y] for x in col for y in g[x])
    return col,checks

def main():
    rows,q,_=read(*SOURCES[0][:2],3)
    out=[]
    for full in (False,True):
        for allnames in (True,False):
            g=edges(rows,q,full,allnames)
            c=clique(g)
            r=dict(unanimous=full,include_overall=allnames,n=len(g),edges=sum(map(len,g))//2,
                   clique=c,tries=[])
            for j in range(len(c),len(c)+5):
                ans,n=colour(g,c,j)
                r['tries'].append(dict(k=j,calls=n,feasible=ans is not None))
                if ans is not None:
                    r['tables']=j
                    r['sizes']=[sum(x==k for x in ans.values()) for k in range(j)]
                    break
            assert 'tables' in r
            print(r,flush=True)
            out.append(r)
    (ROOT/'results'/'tables.json').write_text(json.dumps(out,indent=2)+'\n',encoding='utf8')
if __name__=='__main__':main()
