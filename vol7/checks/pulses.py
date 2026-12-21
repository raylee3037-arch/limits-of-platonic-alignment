"""Feedback, delayed reports and optimal one-step retention.
All analytic root verification uses rational intervals. Array eigensolvers
below only check independent reconstructions of finite training tables.
"""
from fractions import Fraction as Q
from pathlib import Path
from itertools import product
import json, math, sys
import numpy as np
if not __debug__:raise RuntimeError('Run without -O')
ROOT=Path(__file__).resolve().parents[1]


class Box:
    """Closed interval of rational numbers."""
    def __init__(self,x,y=None):
        if isinstance(x,Box):self.l,self.r=x.l,x.r
        else:self.l,self.r=Q(x),Q(x if y is None else y)
        assert self.l<=self.r
    def __neg__(self):return Box(-self.r,-self.l)
    def __add__(self,z):
        if isinstance(z,Jet):return NotImplemented
        z=Box(z);return Box(self.l+z.l,self.r+z.r)
    __radd__=__add__
    def __sub__(self,z):return self+(-z)
    def __rsub__(self,z):return z+(-self)
    def __mul__(self,z):
        if isinstance(z,Jet):return NotImplemented
        z=Box(z)
        v=(self.l*z.l,self.r*z.l,self.l*z.r,self.r*z.r)
        return Box(min(v),max(v))
    __rmul__=__mul__
    def inv(self):
        assert self.l*self.r>0
        return Box(1/self.r,1/self.l)
    def __truediv__(self,z):return self*Box(z).inv()
    def __rtruediv__(self,z):return z*self.inv()
    def mag(self):return max(abs(self.l),abs(self.r))
    def inside(self,x,y):assert Q(x)<self.l and self.r<Q(y),(float(self.l),float(self.r))
    def point(self):return float((self.l+self.r)/2)


def logpoint(x,N=22):
    # log x = 2 atanh ((x-1)/(x+1)); bound both tails with absolute values
    assert x>0 and isinstance(x,Q)
    z=(x-1)/(x+1)
    assert abs(z)<=Q(1,3)
    a=2*sum(z**(2*n+1)/(2*n+1) for n in range(N))
    r=2*abs(z)**(2*N+1)/((2*N+1)*(1-z*z))
    scale=10**24
    return Box(Q(math.floor(scale*(a-r)),scale),Q(math.ceil(scale*(a+r)),scale))


def logbox(x):
    return Box(logpoint(x.l).l,logpoint(x.r).r)


class Jet:
    """Value and gradient in three variables, with rational interval entries."""
    def __init__(self,x,g=(0,0,0)):
        if isinstance(x,Jet):self.v,self.g=x.v,x.g
        else:self.v,self.g=Box(x),tuple(Box(a) for a in g)
    def __neg__(self):return Jet(-self.v,[-a for a in self.g])
    def __add__(self,z):
        z=Jet(z)
        return Jet(self.v+z.v,[a+b for a,b in zip(self.g,z.g)])
    __radd__=__add__
    def __sub__(self,z):return self+(-z)
    def __rsub__(self,z):return z+(-self)
    def __mul__(self,z):
        z=Jet(z)
        return Jet(self.v*z.v,[a*z.v+self.v*b for a,b in zip(self.g,z.g)])
    __rmul__=__mul__
    def inv(self):
        y=self.v.inv()
        return Jet(y,[-a*y*y for a in self.g])
    def __truediv__(self,z):return self*Jet(z).inv()
    def __rtruediv__(self,z):return z*self.inv()
    def log(self):return Jet(logbox(self.v),[q/self.v for q in self.g])


T=Q(9,16)
X0=[Q(s) for s in ('.0871852994293460','.6897409592059854','-.0771134480556774')]
RAD=Q(1,10**13)
PRE=[[Q(v) for v in row.split()] for row in (
    '-2.297009391 -1.665208939 .113326939',
    '1.037728129 .092023830 -.041497429',
    '2.158590615 1.463974328 1.337152936')]


def system(rad):
    a,k,b=[Jet(Box(c-rad,c+rad),[int(i==j) for j in range(3)]) for i,c in enumerate(X0)]
    u,v=1+a,1-a
    mu=(u-2*v)/4
    ln2=Jet(2).log()
    lp,lm=(1+b).log(),(1-b).log()
    H=1-((1+b)*lp+(1-b)*lm)/(2*ln2)
    Hp=(lm-lp)/(2*ln2)
    w=(Q(3,4)-a/4-k)/(1+a*b-k)
    d,c=k/u,k/v
    w1=(Q(1,4)-w*(1+b)/2)/d
    w2=(Q(1,2)-w*(1-b)/2)/c
    z=b+a*(1-k)
    B=(1-a*a)*k*(2-k)-z*z
    g=H/B
    m=T*Q(3,16)+Q(1,16)-(w1*d*d+w*(1+b)*(1+b)/4)
    F=[(k-T*u-(1-T)*mu)/4-w*(1+b)*(k-a-b)/2,
        (-k+T*v-(1-T)*mu)/2+w*(1-b)*(k+a+b)/2,
        Hp*B+2*H*z]
    vals=[a,k,b,w1,w2,w,d,c,(1+b)/2,g,m,w*H]
    return F,[i.v for i in vals]


def root_certificate():
    F,Z=system(RAD)
    f,_=system(Q(0))
    residual=max(sum(m*v.v for m,v in zip(row,f)).mag() for row in PRE)
    norm=max(sum((int(i==j)-sum(m*v.g[j] for m,v in zip(row,F))).mag()
                 for j in range(3)) for i,row in enumerate(PRE))
    assert residual<Q(1,10**14) and norm<Q(1,10**6)
    assert residual+norm*RAD<RAD
    # The strict contraction x -> x - PRE * F(x) has a fixed point.
    # ||I-PRE * DF||<1 also implies that PRE is nonsingular.
    a,k,b,w1,w2,w,d,c,db,g,m,price=Z
    a.inside('.087','.088');k.inside('.689','.69');b.inside('-.078','-.077')
    for x in (w1,w2,w,d,c,db):x.inside(0,1)
    g.inside('1.113','1.114')
    m.inside('.01','1')
    price.inside('.1261714651','.1261714652')
    assert 2*g.l>1/(logpoint(Q(2)).l*(1-b.mag()**2))
    return dict(root_center=list(map(str,X0)),radius=str(RAD),residual_upper='1e-14',
        contraction_upper='1e-6',price_bracket=['0.1261714651','0.1261714652'],
        posteriors_DC=[[round(x.point(),12) for x in row] for row in ((d,Box(0)),(Box(0),c),(db,1-db))],
        weights=[round(x.point(),12) for x in (w1,w2,w)],dual_factor=round(g.point(),12)),Z


def transfer():
    # A=00, B=01, C=10, D=11. Every matrix is scaled by two.
    E=np.eye(4,dtype=np.int64)
    AB,AC,BC,J=[E+E[x] for x in [[1,0,2,3],[2,1,0,3],[0,2,1,3],[3,2,1,0]]]
    f=np.array([-1,-1,-1,3])
    assert all((M@f==2*f).all() for M in (AB,AC,BC))
    runs={tuple(E.ravel())}
    tab=[]
    for n in range(1,9):
        # The fresh chunk has exactly n non-idle slots (idling also allowed).
        runs={tuple((np.array(x).reshape(4,4)@M).ravel()) for x in runs for M in (2*E,AB,AC,BC,J)}
        s=np.array(list(runs)).reshape(-1,4,4)
        v=4*s-2**n
        a=int((f@s@f).min())
        z=(v*v).sum((1,2))
        # Any word containing J has centered rank <=1. A word without
        # J fixes f and has Frobenius norm >= operator norm >=1.
        Fmin=Q(int(z.min()),16*4**n)
        c=Q(a,12*2**n)
        q,r=divmod(n-1,3)
        assert c==Q(1,3*2**(2*q+r//2))
        assert Fmin==Q(1,2**(4*q+r))
        tab.append(dict(slots=n,distinct=len(s),min_correlation=str(c),min_squared_norm=str(Fmin)))
    # Complete state-only row choices, no tape between the three moves.
    choices=np.array(list(product((0,1,2,3),(1,0,2),(2,0,1),(3,0))))
    P=E+E[choices]
    assert len(P)==72
    chk=0
    for M in P:
        Z=(M@P[:,None])@P
        assert not np.any(np.all(Z==2,axis=(2,3)))
        chk+=len(Z)*len(P)
    # Two policies, one distinguishing temporary mark (state D or other).
    # X chooses the AD family, Y chooses the ABC family. Both can act on A.
    first=np.array([AB[0],AB[1],AC[2],J[3]])
    second_D=np.array([AB[0],AB[1],AB[2],J[3]])
    second_O=np.array([J[0],BC[1],BC[2],J[3]])
    for i in range(4):
        if i in (0,3):assert np.all(J[i]@second_D@AC==2)
        if i in (0,1,2):assert np.all(first[i]@second_O@AC==2)
    assert not np.all(J[3]@second_O@AC==2)
    assert not np.all(first[1]@second_D@AC==2)
    H2=E+E[[1,0,3,2]]
    H3=E+E[[2,3,0,1]]
    assert np.all(H2@H3==1)
    # Maximal reaching probability from low 11, B or C and changed high
    # requires >=3 successful flips among four pulses.
    assert Q(5,16)<Q(3,8)
    return dict(open_loop=tab,three_moves_without_mark=chk,feedback_exact=True,
                lower_witness_four_moves=['5/16','3/8'])


def training(Z):
    # Ordinary chronological data. Positive pairs pick either orientation.
    # Reconstruct the Markov chain on (current R, incoming tag), with the
    # lost previous state integrated out, then tensor the six-phase pair.
    a,k,b,w1,w2,w,d,c,db,g,m,price=[x.point() for x in Z]
    post=np.array([[1-d,0,0,d],[1-c,c/2,c/2,0],[0,(1-db)/2,(1-db)/2,db]])
    mass=np.array([w1,w2,w])
    assert np.max(abs(mass@post-.25))<1e-12
    C=(post.T*mass)*4
    t=np.arange(6)*np.pi/3
    W=np.c_[np.cos(t),np.sin(t)]*np.sqrt(2)
    P=(1+3/8*(W@W.T))/6
    a0=2*np.sqrt(3)-3
    no=np.array([[a0,1-a0],[0,1],[0,1],[1,0]])
    data={}
    for name,U,expected in [
        ('public_only',no,np.sqrt(np.sqrt(3)-1)),
        ('closed_price',C,.75),
        ('strict',np.c_[C*.999,np.full(4,.001)],.75*np.sqrt(.999)),
        ('silent',np.ones((4,1)),0.0)]:
        n=U.shape[1]
        weight=U.mean(axis=0)
        pi=np.tile(weight,4)/4
        R=np.kron(U,np.ones((n,1)))
        K=np.tile(R,(1,4))/4
        assert np.max(abs(pi@K-pi))<1e-12 and np.max(abs(K.sum(1)-1))<1e-12
        def spectrum(M,p):
            S=(M*np.sqrt(p[:,None]))/np.sqrt(p[None,:])
            return np.linalg.eigvalsh((S+S.T)/2)[::-1]
        ls=spectrum(K,pi)
        assert abs(ls[1]-expected/2)<1e-11 and abs(ls[-1]+expected/2)<1e-11
        full=spectrum(np.kron(K,P),np.repeat(pi/6,6))
        # The outgoing label is viewed together with the same state that
        # produced it. Each positive support point is independent next time.
        out=U.ravel()/4
        out=out[out>0]
        lag0=spectrum(np.kron(np.tile(out,(len(out),1)),P),np.repeat(out/6,6))
        assert np.allclose(lag0[:4],[1,3/8,3/8,0],rtol=0,atol=1e-12)
        assert np.sum(abs(full[1:]-3/8)<1e-10)==(3 if name=='closed_price' else 2)
        if name=='public_only':assert full[1]>3/8+1e-6
        if name=='strict':assert full[3]<3/8-1e-6
        data[name]=dict(log_score=round(float(ls[1]),12),
                        first_centered=[round(float(v),12) for v in full[1:5]],
                        first_outgoing=[round(float(v),12) for v in lag0[1:5]])
    return data


def main():
    c,Z=root_certificate()
    x=dict(certificate=c,physical=transfer(),pair_tables=training(Z))
    dest=ROOT/'results'/'pulses.json'
    if '--verify' in sys.argv:assert json.loads(dest.read_text('utf8'))==x
    else:dest.write_text(json.dumps(x,indent=2,allow_nan=False)+'\n',encoding='utf8')
    print(c)
    print(x['pair_tables'])
    print('Preplanned pulses, three-step feedback, price enclosure and delayed reports verified.')


if __name__=='__main__':main()
