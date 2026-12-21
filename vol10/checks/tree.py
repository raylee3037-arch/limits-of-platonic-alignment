"""Independent integer dynamic programming, plus a finite policy with a leaf codec."""
from math import comb, log2
from fractions import Fraction as Q
from functools import lru_cache
import csv
from model import cyc, cyclic, orient, save, out, edges, view

@lru_cache(None)
def knots(n):
    # Each mass below has denominator 8**n. The formulas otherwise use no floats.
    mass=[comb(n,i)*5**i*3**(n-i) for i in range(n+1)]
    return [(4**n*sum(2**min(i,k)*w for i,w in enumerate(mass)),
             Q(8*sum(min(i,k)*w for i,w in enumerate(mass)),5*8**n)) for k in range(n+1)]
def frontier(n,b):
    if b<32**n: raise ValueError('Infeasible')
    if b>=52**n:return Q(n)
    j=(b-32**n)//20
    for k,((B,A),(C,_)) in enumerate(zip(knots(n),knots(n)[1:])):
        if b<C:
            return A+Q(8,5)*Q(32**n+20*j-B,32**n*2**k)
    raise AssertionError('missing segment')

def convolute(a,b):
    # max-plus convolution. Coefficients scaled by 64**depth, using Python integers.
    v=[-1]*(len(a)+len(b)-1)
    for j,y in enumerate(b):
        for i,x in enumerate(a):
            if x+y>v[j+i]:v[j+i]=x+y
    return v
def independent_dp():
    v=[0];tot=0
    for n in range(1,4):
        wait=[0];act=[64**n]
        for j in range(52):
            vs=[(2 if j<12 else 1)*z for z in v]
            if j<32:wait=convolute(wait,[2*z for z in v])
            act=convolute(act,vs)
        k=32**(n-1); v=wait+[-1]*(k+len(act)-len(wait))
        for j,z in enumerate(act):v[j+k]=max(v[j+k],z)
        assert len(v)==1+(52**n-32**n)//20
        for j,z in enumerate(v):
            assert Q(z,64**n)==frontier(n,32**n+20*j), (n,j)
            tot+=1
    return tot

def extra(n):return (32**n-12**n)//20
def cost(n,k):return (knots(n)[min(k,n)][0]-32**n)//20
def distribute(num,lo,hi,u):
    assert num*lo<=u<=num*hi
    rest=u-num*lo
    res=[]
    for _ in range(num):
        q=min(rest,hi-lo);rest-=q;res.append(lo+q)
    return res
@lru_cache(None)
def decide(n,u):
    assert n>=1 and 0<=u<=(52**n-32**n)//20
    par=32**(n-1)
    if u<=32*extra(n-1):
        return False,distribute(32,0,extra(n-1),u)
    k=next(j for j in range(n) if u<=cost(n,j+1))
    if k==0:return True,distribute(12,0,extra(n-1),u-par)+[0]*40
    low=cost(n-1,k); hi=cost(n-1,k+1)
    left=max(12*low,u-par-40*low)
    return True,distribute(12,low,hi,left)+distribute(40,cost(n-1,k-1),low,u-par-left)

@lru_cache(None)
def child_list(early,sign):
    if early:return [x for x in cyc if orient(x)==sign]+[x for x in cyc if orient(x)==0]
    return [x for x in cyc if cyclic(x)==int(sign>0)]
def path_index(words,signs,u):
    """Encode a compatible physical input after signs were sampled by Bayes."""
    addr=0; trace=[]
    for n,x,s in zip(range(len(words),0,-1),words,signs):
        on,costs=decide(n,u);opts=child_list(on,s)
        j=opts.index(x)
        addr+=j*32**(n-1)+20*sum(costs[:j]); u=costs[j]
        trace.append(on)
    return addr,tuple(trace)
def decode(signs,u,addr):
    """Only the public signs and private leaf index enter the decoder."""
    xs=[]; trace=[]
    for n,s in zip(range(len(signs),0,-1),signs):
        on,costs=decide(n,u)
        for j,v in enumerate(costs):
            length=32**(n-1)+20*v
            if addr<length:
                xs.append(child_list(on,s)[j]);u=v;trace.append(on);break
            addr-=length
        else:raise ValueError('Address out of bounds')
    assert addr==0
    return tuple(xs),tuple(trace)
def policy_roundtrips():
    from itertools import product
    results=[]
    for b in [1024,1036,1385,1664,1904,2013,2704]:
        n=2;u=(b-32**n)//20;leaves=32**n+20*u
        counts={p:0 for p in product(cyc,repeat=n)}
        reward=0
        from collections import Counter, defaultdict
        conditional=defaultdict(Counter)
        for signs in product([-1,1],repeat=n):
            for addr in range(leaves):
                xs,trace=decode(signs,u,addr)
                assert path_index(xs,signs,u)==(addr,trace)
                prob=1
                for x,s,on in zip(xs,signs,trace):
                    if on:
                        assert orient(x) in [0,s]
                        prob*=1+s*orient(x)
                    else:prob*=2
                counts[xs]+=prob;reward+=sum(trace)*prob
                for stage in range(n):
                    conditional[signs,xs[:stage],trace[:stage+1]][xs[stage]]+=prob
        assert set(counts.values())=={2**n} and Q(reward,(2*64)**n)==frontier(n,b)
        for table in conditional.values():
            for edge in edges:
                a=Counter()
                for x,mass in table.items():a[view(x,edge)]+=mass
                assert len(a)==16 and len(set(a.values()))==1
        results.append(dict(budget=b,leaves=leaves,expectation=str(frontier(n,b)),
           tested_history_cells=len(conditional)))
    return results

def check_controller():
    import policy
    # Give the writer the independent fair outcomes by enumeration. Verify the
    # pre-probe action from the prefix alone, without asking the decoder for x.
    assert policy.peak(2,1904,[])['next_action']=='early'
    assert policy.peak(2,1904,[(1,0,1,2)])['next_action']=='early'
    assert policy.peak(2,1904,[(3,0,0,1)])['next_action']=='wait'
    n_replayed=0
    for budget in [1385,1904,2013]:
        u=policy.units(2,budget)
        for a in (-1,1):
            for b in (-1,1):
                for addr in range(1024+20*u):
                    words,acts=decode((a,b),u,addr)
                    coins=iter(s for x,s,on in zip(words,(a,b),acts) if on and not orient(x))
                    signs,k=policy.write(budget,words,lambda:next(coins))
                    assert signs==''.join('+' if h==1 else '-' for h in (a,b)) and k==addr
                    replay=policy.read(budget,signs,k)
                    for i,r in enumerate(replay):
                        assert r['after_probe']==''.join(map(str,words[i]))
                        assert r['before_probe']==(signs[i] if acts[i] else 'wait')
                    n_replayed+=1
    # Check action and value at integral budgets without enumerating leaves.
    plans=0
    for n in range(1,11):
        grid=[cost(n,k) for k in range(n+1)]
        if n<=3:values=range(grid[-1]+1)
        else:
            values=sorted({v for lo,hi in zip(grid,grid[1:])
                    for v in [lo,lo+1,(2*lo+hi)//3,(lo+hi)//2,hi-1,hi]})
        for u in values:
            act,c=decide(n,u)
            assert 20*u+32**n==sum(32**(n-1)+20*v for v in c)
            assert all(0<=v<=cost(n-1,n-1) for v in c)
            reward=lambda v:frontier(n-1,32**(n-1)+20*v)
            ans=sum((2 if not act or j<12 else 1)*reward(v) for j,v in enumerate(c))/64+act
            assert ans==frontier(n,32**n+20*u)
            plans+=1
    for a,t in [(Q(0),Q(0)),(Q(1),Q(1,2)),(Q(2,3),Q(5,8)),(Q(1,10),Q(1))]:
        d=policy.prices(a,t)
        w=Q(d['active_completion_if_waiting'] or 0)
        r=Q(d['active_completion_if_early'] or 0)
        assert (1-a)*w+a*r==t
    print('Policy writer/replay checked',n_replayed,'addresses and',plans,'Bellman steps.')
    return dict(replayed=n_replayed,local_steps=plans)

def run():
    checked=independent_dp()
    demos=policy_roundtrips()
    save('finite_peak',dict(integer_budgets=checked,all_words_per_case=4096,codecs=demos,policy=check_controller()))
    with (out/'thresholds.csv').open('w',newline='',encoding='utf8') as f:
        w=csv.writer(f);w.writerow(['n','tie_limit','states','private_bits_per_item','expected_early_fraction'])
        for n in [1,2,3,8,16,64,256]:
            for k,(b,a) in enumerate(knots(n)):
                w.writerow([n,k,b,log2(b)/n,float(a/n)])
    print('Exact DP checked',checked,'grid budgets (n=1,2,3). Codec and uniform source verified at seven n=2 budgets.')

if __name__=='__main__':run()
