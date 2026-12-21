"""Query a finite cyclic policy or compare the three asymptotic disclosure prices."""
import argparse, json, sys
from pathlib import Path
from fractions import Fraction as Q
from random import SystemRandom
from functools import lru_cache

sys.path.insert(0,str(Path(__file__).resolve().parent/'checks'))
from model import cyc, orient, cyclic
from tree import frontier, decide, child_list, path_index, decode
from frontier import free_gap, time_gap, overall

def word(s):
    if len(s)!=4 or any(t not in '0123' for t in s) or tuple(map(int,s)) not in cyc:
        raise argparse.ArgumentTypeError('Use four digits x0abc with sum zero modulo four.')
    return tuple(map(int,s))

def units(n,b):
    if n<1:raise ValueError('At least one object is required.')
    if b<32**n:raise ValueError(f'Exact alignment requires at least {32**n} states.')
    return (min(52**n,b)-32**n)//20

def next_node(n,u,x,coin):
    """Choose the public symbol at writing and return the next subtree.
    The action depends on the current node alone, before x is made public.
    """
    early,children=decide(n,u)
    if early:
        g=orient(x)
        s=g if g else coin()
    else:s=2*cyclic(x)-1
    if s not in (-1,1):raise ValueError('A tie needs a fair sign.')
    return s,children[child_list(early,s).index(x)]

def write(b,words,coin=None):
    """Each tie on an early path requires an independent public sign."""
    if coin is None:
        rng=SystemRandom()
        coin=lambda:rng.choice((-1,1))
    n=len(words); u=start=units(n,b)
    signs=[]
    for i,x in enumerate(words):
        s,u=next_node(n-i,u,x,coin)
        signs.append(s)
    address,_=path_index(words,signs,start)
    return ''.join('+' if s==1 else '-' for s in signs),address

def read(b,public,address):
    """Offline replay after writing. Each row separates its pre- and post-probe outputs."""
    n=len(public);u=units(n,b)
    if any(c not in '+-' for c in public): raise ValueError('Public symbols must be + or -.')
    if not 0<=address<32**n+20*u: raise ValueError('Private state outside the active support.')
    words,trace=decode([1 if c=='+' else -1 for c in public],u,address)
    return [{'before_probe':s if on else 'wait','after_probe':''.join(map(str,x))}
            for x,s,on in zip(words,public,trace,strict=True)]

def peak(n,b,past):
    if len(past)>n:raise ValueError('History longer than the experiment.')
    u=units(n,b)
    info={'states_used':32**n+20*u,'optimal_mean_early':str(frontier(n,b)),
          'optimal_mean_fraction':str(frontier(n,b)/n)}
    # The two sign choices have the same ordinal on a tie and hence the
    # same continuation. The replay never uses the next object's value.
    for i,x in enumerate(past):
        _,u=next_node(n-i,u,x,lambda:1)
    j=n-len(past)
    info['next_action']='done' if not j else ('early' if decide(j,u)[0] else 'wait')
    info['remaining_states']=32**j+20*u
    return info

def prices(alpha,theta):
    if not 0<=alpha<=1 or not 0<=theta<=1:raise ValueError('Both fractions must lie in [0,1].')
    first=min(theta,1-alpha)
    w=first/(1-alpha) if alpha!=1 else None
    r=(theta-first)/alpha if alpha else None
    a,t=float(alpha),float(theta)
    costs=[t*(1+5*a/8),overall(a,t,time_gap),overall(a,t,free_gap)]
    return {'split_bits_per_item':4,
        'cyclic_extra_bits_per_item':dict(zip(['independent','time_only','time_and_pair'],costs)),
        'active_completion_if_waiting':str(w) if w is not None else None,
        'active_completion_if_early':str(r) if r is not None else None}

@lru_cache(None)
def late_cells(b):
    from context import all_vertices,special,profiles,uniform
    if b<32:raise ValueError('Every admissible root needs 32 or more states.')
    if b<52:v=all_vertices()[0]
    elif b<62:v=profiles[0,1]
    elif b<64:v=special()
    else:v=uniform
    cells=[v,tuple(Q(1,32)-p for p in v)] if v!=uniform else [v]
    return tuple(cells)

@lru_cache(None)
def late_plan(b,j):
    from context import max_mass,branches
    return [branches(v,j,max_mass(v,j)[0]) for v in late_cells(b)]

def late(b,j,word_value=None):
    """Optimal one-item strategy for an independent, uniform late question.
    The cell distribution is chosen before j. The response is issued after j.
    """
    from context import profiles,max_mass,task
    if j not in (0,1):raise ValueError('Question must be 0 or 1.')
    cells=late_cells(b)
    v=cells[0]
    info={'private_states':sum(p>0 for p in v),
          'mean_early_before_question':str((max_mass(v,0)[0]+max_mass(v,1)[0])/2),
          'question':j,'cells':[]}
    for k,v in enumerate(cells):
        plus,minus,w,_=late_plan(b,j)[k]
        r=plus+minus
        d={'public_cell':k,'conditional_service_quota':str(r)}
        if word_value is not None:
            i=cyc.index(word_value)
            d['write_probability_given_word']=str(64*v[i]/len(cells))
            if v[i]:
                d['private_ordinal']=sum(t>0 for t in v[:i])
                values=[plus*profiles[j,1][i]/v[i],minus*profiles[j,-1][i]/v[i],w[i]/v[i]]
                assert min(values)>=0 and sum(values)==1
                truth=task(j,word_value)
                assert truth==0 or values[int(truth==1)]==0
                d['action_given_stored_word']=dict(zip(['positive','negative','wait'],map(str,values)))
        info['cells'].append(d)
    return info

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    sub=parser.add_subparsers(dest='action',required=True)
    s=sub.add_parser('peak',help='Exact alignment and full release after each probe.')
    s.add_argument('n',type=int);s.add_argument('b',type=int)
    s.add_argument('--past',nargs='*',type=word,default=[])
    s=sub.add_parser('write',help='Write true cyclic words to public signs and a private ordinal.')
    s.add_argument('b',type=int);s.add_argument('words',nargs='+',type=word)
    s=sub.add_parser('read',help='Replay the public before/after sequence from the stored state.')
    s.add_argument('b',type=int);s.add_argument('public');s.add_argument('address',type=int)
    s=sub.add_parser('rates',help='Fixed positive whole-sequence tolerance and expected quotas.')
    s.add_argument('alpha',type=Q);s.add_argument('theta',type=Q)
    s=sub.add_parser('late',help='Single cyclic object, two equally likely questions after writing.')
    s.add_argument('b',type=int);s.add_argument('question',type=int,choices=[0,1])
    s.add_argument('--word',type=word)
    a=parser.parse_args()
    try:
        if a.action=='peak':ans=peak(a.n,a.b,a.past)
        elif a.action=='write':
            public,k=write(a.b,a.words)
            ans={'public':public,'private':k}
        elif a.action=='read':ans=read(a.b,a.public,a.address)
        elif a.action=='late':ans=late(a.b,a.question,a.word)
        else:ans=prices(a.alpha,a.theta)
    except ValueError as exc:parser.error(str(exc))
    print(json.dumps(ans,indent=2))

if __name__=='__main__':main()
