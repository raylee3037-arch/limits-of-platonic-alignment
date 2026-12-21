"""Finite nondeterministic apparatus. Minimize the worst total integer price
at a fixed maximum number of interventions. Each state carries its original
deployment label. Usage: python -B control.py examples/shutter.json"""
from functools import lru_cache
from collections import defaultdict
import sys,json
from pathlib import Path

def solve(z,check=True):
    b=z['label'];p=z['price'];step=z['step'];n=z['horizon'];start=frozenset(z['initial'])
    if type(n) is not int or n<0 or not start or not start<=b.keys():raise ValueError('initial/horizon')
    if any(type(v) is not int or v<0 for v in p.values()):raise ValueError('nonnegative integer prices')
    if any(type(v) is not bool for v in b.values()):raise ValueError('boolean labels')
    for u,actions in step.items():
        if u not in b or not actions.keys()<=p.keys():raise ValueError('unknown state or action')
        for a,outputs in actions.items():
            for y,targets in outputs.items():
                if not isinstance(targets,list) or not targets:raise ValueError('empty transitions')
                if any(b[v]!=b[u] for v in targets):raise ValueError('action changed deployment label')
    def follow(U,a):
        branches=defaultdict(set)
        for x in U:
            d=step.get(x,{}).get(a,{})
            if not d:return {}
            for y,targets in d.items():branches[y].update(targets)
        return {k:frozenset(t) for k,t in sorted(branches.items())}
    @lru_cache(None)
    def dp(U,n):
        truth={b[x] for x in U}
        if len(truth)==1:return dict(answer=next(iter(truth)),cost=0)
        if n==0:return None
        best=None
        for a in sorted(p,key=lambda k:(p[k],k)):
            if best and p[a]>=best['cost']:continue
            choices=follow(U,a)
            if not choices:continue
            tree={}
            for y,V in choices.items():
                sub=dp(V,n-1)
                if not sub:break
                tree[y]=sub
            else:
                value=p[a]+max(k['cost'] for k in tree.values())
                if not best or value<best['cost']:best=dict(action=a,cost=value,outcomes=tree)
        return best
    plan=dp(start,n)
    if check and plan:
        @lru_cache(None)
        def walk(x,path,k):
            u=plan
            for y in path:u=u['outcomes'][y]
            if 'answer' in u:
                assert u['answer']==b[x];return 0
            assert k>0
            a=u['action'];assert step[x][a]
            val=p[a]+max(walk(v,path+(y,),k-1) for y,vs in step[x][a].items() for v in vs)
            assert val<=u['cost']
            return val
        assert max(walk(x,(),n) for x in start)==plan['cost']
    return dict(horizon=n,winning=bool(plan),min_worst_cost=plan['cost'] if plan else None,policy=plan)
if __name__=='__main__':
    if len(sys.argv)!=2:raise SystemExit(__doc__)
    print(json.dumps(solve(json.loads(Path(sys.argv[1]).read_text(encoding='utf-8-sig'))),
              ensure_ascii=False,indent=2))
