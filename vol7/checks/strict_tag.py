"""Three public tags at strictly subcritical register score.
The random integer is a fresh input, independent across calls. No stored
seed or access to previous training frames. Run directly for certificates.
"""
from fractions import Fraction as Q
from math import ceil, floor
from itertools import product
from pulses import logpoint, root_certificate

# Number of low half-open integer bins for the first choice in each row:
#  A -> 1 (else 2), B/C -> 2 (else 3), D -> 1 (else 3).
# Values at 12 and 24 bits reduce the nearest D threshold by one.
BINS={8:(113,221,196),
      12:(1808,3537,3137),
      16:(28931,56591,50208),
      24:(7406318,14487344,12853223),
      32:(1896017493,3708760000,3290425330)}


def write_tag(state,coin,bits=16):
    """Return public tag and single private slot. A false slot at tag 1
    or 2 is constant. Only tag 3 needs a distinction."""
    a,n,d=BINS[bits]
    if state not in ('A','B','C','D') or not isinstance(coin,int) or not 0<=coin<2**bits:
        raise ValueError("Invalid low state or random integer")
    if state=='A':tag=1 if coin<a else 2
    elif state=='D':tag=1 if coin<d else 3
    else:tag=2 if coin<n else 3
    return tag,tag==3 and state=='D'


def next_block(first,current,tag,private):
    """Low state at the current decision; first is a Boolean.
    After the first two calls always use AC as the third move."""
    plus=(tag==1 or (tag==3 and private))
    if first:
        return 'J' if plus else ('AC' if current=='C' else 'AB')
    if plus:return 'J' if current=='D' else 'AB'
    return 'J' if current=='A' else 'BC'


def toss(state,block,head):
    if not head:return state
    pairs={'J':['AD','BC'],'AB':['AB'],'AC':['AC'],'BC':['BC']}[block]
    for u,v in pairs:
        if state==u:return v
        if state==v:return u
    return state


def channels(bits,override=None):
    states='ABCD'
    w=2**bits
    if override is not None:
        a,n,d=override
        return [[Q(a,w),Q(w-a,w),0],[0,Q(n,w),Q(w-n,w)],
                [0,Q(n,w),Q(w-n,w)],[Q(d,w),0,Q(w-d,w)]]
    ans=[]
    for x in states:
        row=[Q(0)]*3
        borders=sorted({0,*BINS[bits],w})
        for start,end in zip(borders,borders[1:]):
            tag,s=write_tag(x,start,bits)
            assert (tag,s)==write_tag(x,end-1,bits)
            assert tag==3 or not s
            row[tag-1]+=Q(end-start,w)
            counts=[0]*4
            for e,f,h in product((0,1),repeat=3):
                y=toss(x,next_block(True,x,tag,s),e)
                z=toss(y,next_block(False,y,tag,s),f)
                t=toss(z,'AC',h)
                counts[states.index(t)]+=1
            assert counts==[2]*4
        ans.append(row)
    assert ans==channels(bits,BINS[bits])
    return ans


def test(U,score):
    # tau^2 < 4 * score^2 iff both principal minors here are positive.
    t=4*score**2
    dd=(3*t+1)/16
    nn=(t+1)/4
    dn=(1-t)/8
    assert U[1]==U[2]
    for y in range(3):
        d,n=U[3][y]/Q(4),U[1][y]/Q(2)
        mass=d+n+U[0][y]/Q(4)
        dd-=d*d/mass
        nn-=n*n/mass
        dn-=d*n/mass
    return dd,dd*nn-dn**2


def bound(bits,opt):
    U=channels(bits)
    dd,det=test(U,Q(3,8))
    assert dd>0 and det>0
    left,right=Q(0),Q(3,8)
    for i in range(65):
        mid=(left+right)/2
        if min(test(U,mid))>0:right=mid
        else:left=mid
    mass=U[3][2]/4+U[1][2]/2
    p=U[3][2]/(4*mass)
    # Binary entropy in bits using ln(1+z), |z| small enough for logpoint.
    h=mass*(1-(p*logpoint(2*p)+(1-p)*logpoint(2*(1-p)))/logpoint(Q(2)))
    assert h.l>opt.r
    if bits==32:
        assert h.r<Q('0.1261714652') and h.r-opt.l<Q(1,10**10)
    # All displayed end points are directed outwards by integer arithmetic.
    sc=10**15
    def enclose(a,b):
        def fixed(n):return f'{n//sc}.{n%sc:015d}'
        return '['+fixed(floor(a*sc))+', '+fixed(ceil(b*sc))+']'
    return (bits,enclose(h.l,h.r),enclose(Q(3,8)-right,Q(3,8)-left),enclose(h.l-opt.r,h.r-opt.l))


def main():
    if not __debug__:raise RuntimeError('Use Python without -O')
    _,Z=root_certificate()
    print('bits | H(S|Y) in bits | log score margin | price above infimum')
    for bits in BINS:print(*bound(bits,Z[-1]))
    for bits in (12,24):
        a,n,d=BINS[bits]
        assert test(channels(bits,(a,n,d+1)),Q(3,8))[1]<0
    print('Five strictly feasible dyadic rules, three moves and two failed roundings certified.')

if __name__=='__main__':main()
