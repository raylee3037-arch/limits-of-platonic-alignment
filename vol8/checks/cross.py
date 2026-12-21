"""Check the rotations, signs and symmetric binary writers from raw joint laws.

Independent numerical diagnostic. It does not replace the integer proof in cone.py.
"""
from pathlib import Path
import sys
import numpy as np
from scipy.linalg import block_diag
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'experiments'))
from population import H,dump,lift_channel,six

seed=14039
rng=np.random.default_rng(seed)
c,t=0.5,np.sqrt(3)/2
G=(H[::-1]-c*H)/t
worst={}

def check(name,a,b):
    e=float(np.max(np.abs(np.asarray(a)-np.asarray(b))))
    if not e<1e-10:raise ArithmeticError((name,a,b,e))
    worst[name]=max(worst.get(name,0),e)

def record(i,n):
    W=rng.dirichlet(np.full(n,0.7),3)
    L=np.eye(3,n)
    p=rng.uniform(.001,.79)
    Y=(1-p)*L+p*W
    prob=Y.sum(0)/3
    H0,G0=(Y.T@np.column_stack((H[i],G[i]))/3/np.sqrt(prob[:,None])).T
    return Y,H0,G0

def axis(i,n):
    Y,hh,gg=record(i,n)
    h=hh@hh
    d=hh@gg/h
    v=gg-d*hh
    k=np.linalg.norm(v)
    x=rng.uniform(-.58,.58)
    cs=1/np.hypot(1,x)
    U=np.column_stack((hh/np.sqrt(h),v/k))
    V=U@np.array([[1,-x],[x,1]])*cs
    check('orthonormal',V.T@V,np.eye(2))
    return Y,h,d,k,x,cs,V,V.T@hh,V.T@gg

def general(beta,sg,n1,n2):
    r=(1-beta)/beta
    Y,h,d1,k,x,o,F,a0,g0=axis(0,n1)
    Z,g,d2,l,y,p,Q,b0,g1=axis(1,n2)
    # Raw conditional expectation, conjugated by the square root of the mass.
    T=lift_channel(beta,block_diag(Y,Z))[2]/beta
    B0=block_diag(F,Q)[:,[0,2,1,3]]*np.array([1,sg,sg,1])
    D=B0.T@T@B0
    # Independent trigonometric expansion in the local conditional-mean bases.
    U=np.sqrt(h*g)*(c+t*(d1+d2)-c*d1*d2)
    V=np.sqrt(h)*(t-c*d1)*l
    W=np.sqrt(g)*(t-c*d2)*k
    L=c*k*l
    m=sg*o*p*(U+V*y+W*x-L*x*y)
    b=o*p*(V-L*x-y*(U+W*x))
    n=o*p*(W-L*y-x*(U+V*y))
    d=sg*o*p*(U*x*y-V*x-W*y-L)
    A,B=h*o**2,g*p**2
    C,E=h-A,g-B
    X,Y2=sg*A*x,sg*B*y
    check('rotated operator',D,[[r*A,m,-r*X,b],[m,r*B,n,-r*Y2],
                                  [-r*X,n,r*C,d],[b,-r*Y2,d,r*E]])
    a,aa=np.sqrt(A),np.sqrt(B)
    z,w=g0
    zz,ww=g1
    check('signals',[*a0,*b0,z,w,zz,ww],
          [a,-a*x,aa,-aa*y,a*d1+o*x*k,o*k-a*d1*x,aa*d2+p*y*l,p*l-aa*d2*y])
    check('alternative K',[m,b,n,d],
          [sg*(a*(c*aa+t*zz)+z*(t*aa-c*zz)),ww*(t*a-c*z)-aa*y*(c*a+t*z),
           w*(t*aa-c*zz)-a*x*(c*aa+t*zz),sg*(a*x*(c*aa*y-t*ww)-w*(t*aa*y+c*ww))])
    check('traces',[m+d,m-d],
          [sg*o*p*((U-L)*(1+x*y)+(W-V)*(x-y)),
           sg*o*p*((U+L)*(1-x*y)+(W+V)*(x+y))])
    # Square the raw operator before compression.
    T2=B0.T@T@T@B0
    N=T2[np.ix_([0,2],[1,3])]/r
    check('dual cross term',N[0,0],[(A+B)*m-X*n-Y2*b,sg*o*p*((h+g)*U+h*V*y+g*W*x)])
    check('exterior coefficient',-np.linalg.det(N),h*g*V*W)
    left=m+r*(B+C)
    right=m+r*(A+E)
    gap=A-B
    u=n-r*X
    v=b-r*Y2
    lam1,lam2,grad1,grad2=T2@np.array([1,1,0,0])
    check('two gradients',[grad1,grad2],[left*u+d*v-r*r*gap*X,d*u+right*v+r*r*gap*Y2])
    check('dual difference',lam1-lam2,r*r*(h*A-g*B)+b*b-n*n)
    R=(m+r*(A+B))*gap-X*u+Y2*v
    check('dual levels',[lam1,lam2],[(r*B+m)**2+v*v+r*R,(r*A+m)**2+u*u-r*R])
    check('determinant',left*right-d*d,(m+d)*(m-d)+r*(m*(h+g)+r*(B+C)*(A+E)))

def binary(beta,s):
    p=np.array([0.,1.,s-1])
    Y=np.column_stack((1-p,p))
    Z=Y[[1,0,2]]
    write=block_diag(Y,Z)
    joint=write.T@six(beta)@write
    mass,T,_=lift_channel(beta,write)
    f=(np.arange(2)-s/3)/np.sqrt(s/3*(1-s/3))
    scores=[]
    for sg in [1,-1]:
        out=np.r_[f,sg*f]
        # Full conditional optimum on the actually delivered scalar.
        vals,idx=np.unique(out,return_inverse=True)
        atoms=np.eye(len(vals))[idx]
        opt=np.sum((atoms.T@joint@out)**2/(mass@atoms))
        corr=out@joint@out
        stay=s/(2*(3-s))
        change=(3*(s-1)**2-s*s)/(s*(3-s))
        check('binary correlation',corr,(1-beta)*stay+sg*beta*change)
        check('binary eigenfunction',T@out,corr*out)
        check('binary true energy',opt,corr**2)
        scores.append([corr,corr**2,opt])
    if not np.all(np.array(scores[1])>np.array(scores[0])):raise ArithmeticError(scores)
    for i,L in enumerate((Y,Z)):
        check('binary angle',abs(H[i]@L@f/3),np.sqrt(stay))
        check('binary replica',np.sum((L@f**2-(L@f)**2)*2/3),6*(s-1)*(2-s)/(s*(3-s)))
        P=np.stack([L[j].sum(0) for j in (np.arange(3)==1-i,np.arange(3)!=1-i)])
        check('binary future',np.min(P,axis=0).sum()/3,(s-1)/3)

if __name__=='__main__':
    betas=[.07,.2,.5,.6,2/3,.8,.94]
    n=n2=0
    for beta in betas:
        for s in np.linspace(1,2,41):
            binary(beta,s)
            n2+=1
        for sg in (-1,1):
            for nL,nR in [(3,3),(4,7),(8,3),(6,5)]:
                for _ in range(20):
                    general(beta,sg,nL,nR)
                    n+=1
    o=dict(seed=seed,betas=betas,asymmetric_cases=n,binary_cases=n2,max_abs=max(worst.values()),errors=worst)
    dump('cross.json',o)
    print(o)
