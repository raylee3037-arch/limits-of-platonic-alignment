"""One distance table, factor-specific tables and a request-conditioned response.
Run get_triplets.py once for academic use. No images, networks or model weights.
"""
from collections import Counter,defaultdict
from fractions import Fraction
from itertools import combinations,permutations
from math import fsum,log2
import json
from get_triplets import ROOT,SOURCES
if not __debug__:raise RuntimeError('Do not use -O')

def as_int(x,q):
    y=Fraction(str(x))
    if q==840:y=y.limit_denominator(8)
    assert abs(x-float(y))<1e-12 and (y*q).denominator==1
    return int(y*q)

def read(name,file,n):
    rows=[]
    q=840 if n==3 else 10000
    ids=set()
    for s in (ROOT/'data'/('tpips-'+name)/file).read_text(encoding='utf8').splitlines():
        d=json.loads(s)
        a,b,c=[d['p%d_path'%i] for i in range(3)]
        assert len({a,b,c})==3
        ids.update([a,b,c])
        # Choose the SHORTEST distance. The odd image indexes its complement.
        pairs=(((b,c),(a,c),(a,b)) if n==3 else ((a,b),(a,c)))
        edges=tuple(tuple(sorted(x)) for x in pairs)
        questions={}
        for z in d['factors']:
            label=z['name']
            assert label not in questions
            p=tuple(as_int(x,q) for x in z['probs'])
            assert len(p)==n and min(p)>=0 and sum(p)==q
            questions[label]=p
        assert questions
        rows.append((edges,questions))
    assert len(rows)==(2000 if n==3 else 1127)
    if n==3:assert len(ids)==3*len(rows)
    return rows,q,len(ids)

def optimum(tasks):
    # Components on PAIRS. A total order is Euclidean after an arbitrarily
    # small perturbation of the squared distances of a regular simplex.
    adj=defaultdict(set)
    for edges,p in tasks:
        for e in edges:adj[e].update(edges)
    owner={}
    parts=[]
    for e in adj:
        if e in owner:continue
        stack=[e]
        block=set()
        while stack:
            z=stack.pop()
            if z in block:continue
            block.add(z)
            owner[z]=len(parts)
            stack.extend(adj[z]-block)
        assert 2<=len(block)<=3
        parts.append((sorted(block),[]))
    for edges,p in tasks:parts[owner[edges[0]]][1].append((edges,p))
    score=local=0
    frustrated=0
    by_size=Counter()
    for links,items in parts:
        by_size[len(links)]+=1
        def value(order):
            return sum(p[edges.index(min(edges,key=order.index))] for edges,p in items)
        best=max(value(perm) for perm in permutations(links))
        bound=sum(max(p) for edges,p in items)
        assert best<=bound
        local+=bound
        score+=best
        frustrated+=best<bound
    return score,local,frustrated,dict(sorted(by_size.items()))

def accuracy(rows,q):
    blind=[]
    by_name=defaultdict(list)
    oracle=n=0
    for edges,d in rows:
        if not d:continue
        blind.append((edges,tuple(map(sum,zip(*d.values())))))
        for t,p in d.items():
            by_name[t].append((edges,p))
            oracle+=max(p)
            n+=1
    fixed,per,cycles,sizes=optimum(blind)
    aware=issues=0
    for vals in by_name.values():
        score,_,fr,_=optimum(vals)
        aware+=score
        issues+=fr
    assert fixed<=aware<=oracle and fixed<=per<=oracle
    den=q*n
    return dict(questions=n,factors=len(by_name),components=sizes,static_frustrated=cycles,
        conditional_frustrated=issues,units=[fixed,per,aware,oracle,den],
        static=fixed/den,independent_per_triple=per/den,named=aware/den,oracle=oracle/den,
        gap=(aware-fixed)/den)

def rd_point(hist,w):
    # w = 2^(-s). Solve the test-channel KKT conditions on its active set.
    p=[v/sum(hist) for v in hist if v>0]
    if w==1 or len(p)==1:return 0.,1.-p[0]
    if w==0:return -fsum(a*log2(a) for a in p),0.
    for k in range(1,len(p)+1):
        theta=sum(p[:k])/(1+(k-1)*w)
        if k==len(p) or p[k]<=theta*w+1e-14:break
    q=[max((a/theta-w)/(1-w),0.) if j<k else 0. for j,a in enumerate(p)]
    z=[w+(1-w)*a for a in q]
    v=[[q[j]*(1. if i==j else w)/z[i] for j in range(len(p))] for i in range(len(p))]
    assert abs(sum(q)-1)<1e-11 and all(abs(sum(r)-1)<1e-11 for r in v)
    for j,a in enumerate(q):
        assert abs(a-sum(p[i]*v[i][j] for i in range(len(p))))<1e-11
        assert sum(b*(1 if i==j else w)/z[i] for i,b in enumerate(p))<1+1e-11
    d=1-sum(a*v[i][i] for i,a in enumerate(p))
    rate=d*log2(w)-fsum(a*log2(b) for a,b in zip(p,z))
    assert abs(d-(1-theta))<1e-12 and rate>=-1e-12
    return max(rate,0.),max(d,0.)

def hard(rows,q,need):
    hist=Counter()
    diff=pairs=multi=0
    for edges,d in rows:
        m=[0]*len(edges)
        for p in d.values():
            if need(max(p),q):m[p.index(max(p))]+=1
        if not sum(m):continue
        hist[tuple(sorted(m,reverse=True))]+=1
        diff+=sum(x*y for x,y in combinations(m,2))
        pairs+=sum(m)*(sum(m)-1)//2
        multi+=sum(x>0 for x in m)>1
    n=sum(sum(t)*m for t,m in hist.items())
    curve=[]
    for w in [1.,.875,.75,.625,.5,.375,.25,.125,.0625,.03125,.015625,.00390625,0.]:
        R,D=zip(*(tuple(sum(t)*m*x/n for x in rd_point(t,w)) for t,m in hist.items()))
        curve.append([w,fsum(R),fsum(D)])
    assert all(x[1]<=y[1]+1e-12 and x[2]>=y[2]-1e-12 for x,y in zip(curve,curve[1:]))
    mistakes=sum((sum(t)-max(t))*m for t,m in hist.items())
    assert abs(mistakes/n-curve[0][2])<1e-12
    return dict(questions=n,triples=sum(hist.values()),two_or_more=sum(m for t,m in hist.items() if sum(t)>=2),
        disagreeing=multi,all_answers=sum(m for t,m in hist.items() if min(t)>0),
        pairs=pairs,diff=diff,errors=mistakes,bits=curve[-1][1],curve=curve,
        hist={','.join(map(str,t)):m for t,m in sorted(hist.items())})

def main():
    out={}
    for kind,file,_ in SOURCES:
        n=3 if kind=='odd-one-out' else 2
        rows,q,paths=read(kind,file,n)
        for only in ([False,True] if n==3 else [False]):
            a=[(e,{k:v for k,v in d.items() if not only or k.strip().lower()!='overall'}) for e,d in rows]
            s=kind+('-specific' if only else '')
            r=dict(paths=paths,scale=q,soft=accuracy(a,q),
                   majority=hard(a,q,lambda x,u:2*x>u),unanimous=hard(a,q,lambda x,u:x==u))
            if n==2:
                for key in ['majority','unanimous']:
                    u=[(e,{k:tuple(int(2*x>q) for x in z) for k,z in d.items()
                           if key=='majority' or max(z)==q}) for e,d in a]
                    exact=accuracy(u,1)
                    assert exact['units'][0]==r[key]['questions']-r[key]['errors']
                    r[key]['table_check']=exact['units']
            out[s]=r
            print(s,r['soft'])
            for t in ['majority','unanimous']:
                print(t,{k:v for k,v in r[t].items() if k not in ('curve','hist')})
    (ROOT/'results'/'triplets.json').write_text(json.dumps(out,indent=2)+'\n',encoding='utf8')
if __name__=='__main__':main()
