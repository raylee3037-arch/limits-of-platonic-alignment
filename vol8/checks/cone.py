"""Finite proof check for the unrestricted predictor without label availability.

No arrays or floating point. The analytic reduction is in the appendix of 014.
The terminal counts are informational. Successful exit means both initial sign
boxes were entirely eliminated by necessary conditions. Any unresolved box or
overrun is an error. Run with Python 3.10+.
"""
from collections import Counter
from math import isqrt
from pathlib import Path
import json

# A pair of integers (l,h) represents the closed interval [l/D,h/D].
D = 1 << 28
class Empty(Exception):
    """One box violates a necessary condition."""

class I:
    __slots__=('l','h')
    def __init__(self,l,h):
        if l>h:raise Empty('intersection')
        self.l=l
        self.h=h
    def __and__(self,y):return I(max(self.l,y.l),min(self.h,y.h))
    def __neg__(self):return I(-self.h,-self.l)
    def __add__(self,y):
        if isinstance(y,int):return I(self.l+y*D,self.h+y*D)
        return I(self.l+y.l,self.h+y.h)
    __radd__=__add__
    def __sub__(self,y):return self+(-y)
    def __rsub__(self,y):return (-self)+y
    def __mul__(self,y):
        if isinstance(y,int):return I(min(y*self.l,y*self.h),max(y*self.l,y*self.h))
        ends=(self.l*y.l,self.l*y.h,self.h*y.l,self.h*y.h)
        return I(min(ends)//D,-((-max(ends))//D))
    __rmul__=__mul__
    def __truediv__(self,y):
        if isinstance(y,int):
            if y<=0:raise ValueError('nonpositive divisor')
            return I(self.l//y,-((-self.h)//y))
        if y.l<=0:raise ValueError('uncertain denominator')
        return I(self.l*D//(y.h if self.l>=0 else y.l),
                 -((-self.h*D)//(y.l if self.h>=0 else y.h)))
    def __rtruediv__(self,x):return I(x*D,x*D)/self
    def abs(self):return I(max(self.l,0,-self.h),max(self.h,-self.l))
    def sq(self):
        v=self.abs()
        return I(v.l*v.l//D,-((-v.h*v.h)//D))
    def sqrt(self):
        if self.l<0:raise ValueError('uncertain square root')
        return I(isqrt(self.l*D),isqrt(self.h*D)+1)
    def __repr__(self):return f'[{self.l},{self.h}]/{D}'

def zero(x,why):
    if x.l>0 or x.h<0:raise Empty(why)
def ge(x,why):
    if x.h<0:raise Empty(why)

one=I(D,D)
pm=I(-D,D)
unit=I(0,D)
root3=(3*one).sqrt()
c,t=one/2,root3/2

def p2(r,s):
    """sin(Delta)^2, decreasing in r=alpha/beta and increasing in s."""
    z=r+(1+s.sq())/2
    return (1-z/(z.sq()+3*s.sq()).sqrt())/2

def local(box,i,s,p):
    # a label basis. h = ||Hhat||^2, d = <Hhat,Ghat>/h.
    # x is the tangent of the angle from Hhat to the positively signed output.
    l,x,d,k=box[2+i],box[4+i],box[6+i],box[8+i]
    l=l & I(0,p.h)
    x=x & (pm*((p-l)/(1-p) & unit).sqrt())
    l=l & I(0,(p-(1-p)*x.sq()).h)
    h=1-l
    d=d & (pm*l/(root3*h))
    l=l & I((root3*h*d.abs()).l,p.h)
    h=1-l
    # k is the nonnegative orthogonal part of Ghat. The first side has s_1=s.
    lo=0 if i else I(max(0,(s.sq()-l/(3*h)).l),D).sqrt().l
    k=k & I(lo,s.h)
    box[2+i],box[4+i],box[6+i],box[8+i]=l,x,d,k
    a2=h/(1+x.sq()) & I(D-p.h,D)
    a=a2.sqrt()
    e=a2*x.sq() & (h-a2)
    co=1/(1+x.sq()).sqrt()
    # inner products of f,e with G. e is a positive quarter-turn from f.
    z=(a*d+co*x*k) & (pm*s*(1-a2).sqrt())
    w=(co*k-a*d*x) & (pm*s)
    if i==0:
        w=w & I(isqrt(max(0,(s.sq()*a2-l/3).l)*D),s.h)
    return h,d,k,x,co,a2,e,z,w

def necessary(box,sg):
    r,s=box[:2]
    # Use monotonicity for the extrema over each box.
    p=I(p2(I(r.h,r.h),I(s.l,s.l)).l,
        min(D//4,p2(I(r.l,r.l),I(s.h,s.h)).h))
    P=p.sqrt()
    h,d1,k,x,co,A,C,z,w=local(box,0,s,p)
    g,d2,l,y,cs,B,E,z2,w2=local(box,1,s,p)
    # f1 and e2 as above. Multiply e1 and f2 by sg.
    X=sg*A*x
    Y=sg*B*y
    da=(A-B) & (box[3]-box[2]+E-C)
    a,b=A.sqrt(),B.sqrt()
    # K in bases along the observed current conditional means.
    V=h.sqrt()*(t-c*d1)*l
    W=g.sqrt()*(t-c*d2)*k
    U=(h*g).sqrt()*(c+t*(d1+d2)-c*d1*d2)
    L=c*k*l
    uv=co*cs
    # K in the output bases = [[m,b12],[b21,d]].
    # Evaluate also via the object Gram coordinates and intersect enclosures.
    m=(sg*(a*(c*b+t*z2)+z*(t*b-c*z2))) & pm
    b12=(w2*(t*a-c*z)-b*y*(c*a+t*z)) & pm
    b21=(w*(t*b-c*z2)-a*x*(c*b+t*z2)) & unit
    d=(sg*(a*x*(c*b*y-t*w2)-w*(t*b*y+c*w2))) & pm
    m=m & (sg*uv*(U+V*y+W*x-L*x*y))
    b12=b12 & (uv*(V-L*x-y*(U+W*x)))
    b21=b21 & (uv*(W-L*y-x*(U+V*y)))
    d=d & (sg*uv*(U*x*y-V*x-W*y-L))
    # Sign and row dominance.
    H=sg*uv*((h+g)*U+h*V*y+g*W*x) & ((A+B)*m-X*b21-Y*b12)
    H=H & I(0,2*D)
    plus=(m+d) & (sg*uv*((U-L)*(1+x*y)+(W-V)*(x-y)))
    minus=(m-d) & (sg*uv*((U+L)*(1-x*y)+(W+V)*(x+y)))
    if min(plus.l,minus.l)+(r*(c-p)).l>0:raise Empty('diagonal dominance')
    m=m & ((plus+minus)/2)
    d=d & ((plus-minus)/2)
    # Residuals and the stationary equations.
    u=(b21-r*X) & I(0,2*D)
    v=b12-r*Y
    if (u-2*r*P*da.abs()).h<=0:raise Empty('angle')
    r2=r.sq()
    left=(m+r*(B+C)) & (m+r*(h-da))
    right=(m+r*(A+E)) & (m+r*(g+da))
    zero(left*u+d*v-r2*da*X,'first gradient')
    zero(d*u+right*v+r2*da*Y,'second gradient')
    # tau = (A-B)/u is uniformly bounded, including near u=0.
    tau=I((-2/(t*s)).l,(4*P).h)
    if u.l>0:tau=tau & (da/u)
    zero(tau*u-da,'ratio')
    det=(left*right-d.sq()) & (plus*minus+r*(m*(h+g)+r*(B+C)*(A+E)))
    zero(det-r2*tau*(right*X+d*Y),'determinant')
    # Dual slack on Tf, then on Jf and JTf. Only necessary inequalities.
    coef=m+r*(A+B)
    R=coef*da-X*u+Y*v
    diff=r2*(h*A-g*B)+b12.sq()-b21.sq()
    ge(diff*(r*R-diff),'dual')
    D0=16*h*g*V*W
    ge(r*H*R.sq()-D0*u*v,'exterior')
    # Apply the same homogeneous test on two scalar multiples of (u,v).
    for i,j in [(d,-left+r2*tau*X),(right,-d-r2*tau*Y)]:
        ge(r*H*((coef*tau-X)*i+Y*j).sq()-D0*i*j,'scaled exterior')

def verify(sign,limit=400000):
    weights=(54,70,200,200,60,60,22,22,20,78)
    stack=[(0,[I(i*D,(i+1)*D),I(D//8,D)]+[I(0,D//4)]*2+
            [I(-3*D//5,3*D//5)]*2+[I(-D//5,D//5)]*2+[unit]*2) for i in range(8)]
    reasons=Counter()
    total=depth=0
    while stack:
        level,box=stack.pop()
        depth=max(depth,level)
        total+=1
        if total>limit:raise RuntimeError('node cap, proof incomplete')
        try:necessary(box,sign)
        except Empty as err:
            reasons[str(err)]+=1
            continue
        k=max(range(10),key=lambda j:(box[j].h-box[j].l)*weights[j] if box[j].h-box[j].l>1 else 0)
        l,h=box[k].l,box[k].h
        if h-l<2 or level>120:raise RuntimeError('unresolved',sign,box)
        mid=(l+h)//2
        for v in (I(l,mid),I(mid,h)):
            child=box[:]
            child[k]=v
            stack.append((level+1,child))
    leaves=sum(reasons.values())
    if 2*leaves!=total+8:raise ArithmeticError('incomplete forest')
    return dict(sign=sign,roots=8,nodes=total,leaves=leaves,depth=depth,excluded=dict(sorted(reasons.items())))

def main():
    out=[]
    for sign in (-1,1):
        out.append(verify(sign))
        print(out[-1],flush=True)
    folder=Path(__file__).resolve().parents[1]/'results'
    folder.mkdir(exist_ok=True)
    (folder/'cone.json').write_text(json.dumps(dict(denominator=D,proof=out),indent=2)+'\n',encoding='utf8')

if __name__=='__main__':main()
