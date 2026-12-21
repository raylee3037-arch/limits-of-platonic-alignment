"""Exact four-state comparison from math/同谱同间隙.md. No floating-point eigensolver."""
from sympy import rem, Matrix, Rational, eye, ones, diag, symbols, sqrt, simplify, expand, zeros
import json

if not __debug__:raise RuntimeError("Run without -O")


def same(M,N):
    assert M.shape==N.shape and (M-N).applyfunc(expand)==zeros(*M.shape),(M,N)


def check():
    c=symbols("c",positive=True)
    e=ones(4,1)
    z=Matrix([1,1,-1,-1])
    a=Matrix([1,-1,-1,1])
    w=z.multiply_elementwise(a)
    Q=e.row_join(z).row_join(w).row_join(a)/2
    same(Q.T*Q,eye(4));same(Q*Q.T,eye(4))
    def op(h,g):return (e*e.T+2*c*h*h.T+c*g*g.T)/4
    T0,TA,TB=op(z,w),op(z,a),op(w,z)
    # D=I/4, J=T/4. Entries are (1 + integer*c)/16 with integer >=-3.
    for T,L in ((T0,[1,2*c,c,0]),(TA,[1,2*c,0,c]),(TB,[1,c,2*c,0])):
        same(T,T.T);same(T*e,e);same(Q.T*T*Q,diag(*L))
        assert all(expand(4*t).subs(c,0)==1 and abs(expand(4*t).coeff(c))<=3 for t in T)
    for d,L in ((T0-TA,[0,0,c,-c]),(T0-TB,[0,c,-c,0])):
        same(Q.T*d*Q,diag(*L))
        same(Q.T*d.T*d*Q,diag(*(x*x for x in L)))
    law=e/4
    def mse(x,y,p):return expand(sum(p[i]*(x[i]-y[i])**2 for i in range(4)))
    def two(x,y,p):return [mse(x,k*y,p) for k in [1,-1]]
    assert two(z,z,law)==[0,4]
    assert two(z,w,law)==[2,2]
    groups=[(e+h*a)/4 for h in [1,-1]]
    risks=[two(z,w,p) for p in groups]
    assert risks==[[0,4],[4,0]]
    assert max(map(min,risks))==0 and min(map(max,zip(*risks)))==4
    assert (z*z.T)[0,1]==1 and (w*w.T)[0,1]==-1
    # One near-optimal second end and the exact reference.
    x,y,r=symbols("x y r",real=True)
    f=x*z+y*w+r*a
    energy=expand((f.T*f)[0]/4)
    assert energy==x**2+y**2+r**2
    assert expand(4*c*energy-(f.T*TA*f)[0]/2-2*c*(2*y**2+r**2))==0
    t=symbols("t",nonnegative=True)
    g=sqrt(1-t)*z+sqrt(t)*a
    assert simplify((g.T*g)[0]/4-1)==0
    assert simplify(4*c-(g.T*TA*g)[0]/2-2*c*t)==0
    assert simplify(mse(z,g,law)-(2-2*sqrt(1-t)))==0
    # Rational specialization checks the input for the example at c=1/8.
    assert all(t.subs(c,Rational(1,8))>0 for T in [T0,TA,TB] for t in T)
    # Continuous family. Reduction b^2=1+2t(1-t) avoids floating square roots.
    p,b=symbols("p b",real=True)
    def scalar(v):
        poly=expand(v)
        assert rem(poly,b**2-1-2*p*(1-p),b).expand()==0, v
    def vanishes(M):
        for x in M:scalar(x)
    n=Matrix([p,b,1-p]);R=eye(3)-n*n.T;B=diag(1,0,-1)
    k=2*B*n-(n.T*B*n)[0]*n
    vanishes(R.T*R-eye(3))
    scalar((k.T*k)[0]-2);scalar((n.T*n)[0]-2);scalar((k.T*n)[0])
    vanishes(B-R*B*R-(n*k.T+k*n.T)/2)
    Qc=Q[:,1:]
    T=ones(4,4)/4+c*Qc*(eye(3)+R*B*R)*Qc.T
    vanishes(T*e-e);vanishes(T-T.T)
    vanishes(T*Qc*R-Qc*R*diag(2*c,c,0))
    same(T.subs({p:0,b:1}),TA);same(T.subs({p:1,b:1}),TB)
    d=T0-T
    # The nonconstant eigenvalues of the difference are c, -c and 0.
    vanishes(d*Qc*(n+k)-c*Qc*(n+k))
    vanishes(d*Qc*(n-k)+c*Qc*(n-k))
    zhat=2*Qc*R[:,0]
    scalar(mse(z,zhat,law)-2*p*p)
    scalar(mse(z,-zhat,law)-(4-2*p*p))
    # For 0<c<1/6 the coefficient of c in each entry of 4T has modulus <= 6.
    # This bound is from Cauchy-Schwarz, also checked by the Lean file.
    return {"c_endpoints":"0 < c < 1/3","c_full_family":"0 < c < 1/6",
        "pooled_range":"2*p^2, with 0<=p<=1","spectra":["1","2c","c","0"],"gap":"c",
        "singular_values_of_each_difference":["c","c","0","0"],
        "A":{"pooled":0,"separate":0,"simultaneous":0},
        "B":{"pooled":2,"separate":0,"simultaneous":4},
        "A_excess":"2c*(2y^2+r^2)","A_example_threshold":"2c"}

if __name__=="__main__":
    print(json.dumps(check(),ensure_ascii=True,indent=2))
