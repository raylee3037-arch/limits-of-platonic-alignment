"""Protocols 08 and 09. Evaluate the controller and the genuinely unlabelled pair law."""
from itertools import product
from fractions import Fraction as Q
from math import log,atanh,sqrt
import numpy as np
from scipy.optimize import brentq
from scipy.special import xlogy
from population import H,six,centered_spectrum,eq,dump

def k(u):
    a=np.sqrt(u)
    return (xlogy(1+a,1+a)+xlogy(1-a,1-a))/(2*log(2))
def pk(u):
    return atanh(sqrt(u))/sqrt(u) if u else 1.
def root(f,x,y):
    return brentq(f,x,y,xtol=1e-15,rtol=1e-15)
def inv(b):
    if b>=1-1e-15:return 1.
    return root(lambda u:k(u)-b,0,1)
def pos(v):
    if v in (0,1):return v
    return root(lambda u:4*u**2*pk(u)-v**2*pk(v),0,v)
def cross(v):
    u=pos(v)
    w=2/3+u*v/(2*u+v)
    return 2*k(w)-2*k(u)-k(v)

def controller(uv,relative):
    a=np.sqrt(uv)
    f=np.array([1.,-1.])
    # Joint probability (real request, object, output of binary channel).
    P=(1.+np.einsum('i,j,k->ijk',f,a,f))/12
    eq(P.sum(2),1/6)
    M=P.sum(0)
    target=H.copy()
    target[1]*=relative
    mean=(P*target[:,:,None]).sum(0)/M
    bias=(P*f[:,None,None]).sum(0)/M
    if a.max():
        mean=mean-bias*((P[0]-P[1])*mean).sum()/(M*bias**2).sum()
    F=mean/np.sqrt((M*mean**2).sum())
    eq((P*F).sum((1,2)),0)
    eq((P*F**2).sum((1,2)),.5)
    per=np.sum(2*P*(F-target[:,:,None])**2,axis=(1,2))
    eq(per[0],per[1])
    info=xlogy(P,2*P/M).sum()/log(2)
    return info,per.max()

def frontier():
    vstar=root(cross,.85,.93)
    out=[]
    for v in sorted([*np.linspace(0,1,201),vstar,.9999,.9999999,.999999999999]):
        u=pos(v)
        b=(2*k(u)+k(v))/3
        w=inv(min(1,3*b/2));a=inv(b)
        B1,R1=controller([u,u,v],1)
        B2,R2=controller([w,w,0],-1)
        B0,R0=controller([a,a,a],1)
        eq([B1,B2,B0],[b,min(b,2/3),b])
        eq([R1,R2,R0],[2-2*sqrt(.75+.75*(u*v/(2*u+v) if u else 0)),
                         2-2*sqrt(.25+.75*w),2-2*sqrt(.75+.25*a)])
        assert min(R1,R2)<=R0+2e-11
        if v==vstar:
            eq(R1,R2)
            intersect=dict(budget=b,u=u,v=v,w=w,mse=R1)
        else:assert (R2-R1)*(vstar-v)>=-1e-13
        out.append(dict(B=b,u=u,v=v,negative_w=w,positive=R1,negative=R2,blind=R0))
    return intersect,out

def code(z):
    # A, E and P. In the non-singleton class the two remaining letters
    # each admit the mouse and one other object. Mouse sign means -z,+z.
    return np.array([[1,0,0],[0,1,0],[0,(1-z)/2,(1+z)/2],
                     [0,0,1],[1,0,0],[0,(1+z)/2,(1-z)/2]],dtype=float)

def initial():
    # Grouped moments. Search every deterministic merger of the 5
    # non-redundant inputs into up to 3 public states at I=2/3.
    W=[(x,int(c==x))for c in (0,1)for x in (0,1,2)]
    nonredundant=sorted(set(W));assert len(nonredundant)==5
    good=[]
    for a in product(range(3),repeat=5):
        if a[0]!=0 or set(a)!=set(range(3))or a.index(1)>a.index(2):continue
        D=dict(zip(nonredundant,a))
        if any(len({x[1]for x in D if D[x]==j})>1 for j in range(3)):continue
        if any(len({x[0]for x in D if D[x]==j})>2 for j in range(3)):continue
        X=np.eye(3)[[D[w]for w in W]]
        C=X.reshape(2,3,-1).sum(1)
        tar=np.array([2 if u else -1 for x,u in W])
        s=np.linalg.lstsq(X,tar,rcond=None)[0]
        eq(X@s,tar);eq(C@s,0);eq(C@(s*s),6)
        good.append(dict(input=W,labels=X.argmax(1),rank=np.linalg.matrix_rank(C)))
    assert len(good)==3 and sorted(x['rank'] for x in good)==[1,2,2]
    return good

def unlabelled():
    plus=np.eye(4)[[0,1,1,2,3,2]]
    base=H.ravel().copy()
    minus=base.copy();minus[3:]*=-1
    answer=[0,1,1,1,0,1]
    rows=[]
    for b in (Q(1,4),Q(59,100),Q(3,5),Q(61,100),Q(2,3),Q(5,7),Q(18,25),Q(4,5),Q(9,10)):
        beta=float(b);alpha=1-beta
        l=1-b-b/2
        eplus=1-b/2
        bare=1-2*b
        E,U=centered_spectrum(plus.T@six(beta)@plus)
        eq(E,sorted(map(float,(l,eplus,bare))))
        eq(centered_spectrum(np.eye(2)[answer].T@six(beta)@np.eye(2)[answer])[0],[float(l)])
        assert (eplus>abs(bare))==(b<Q(4,5))
        out=[]
        for t0 in range(0,33):
            t=Q(t0,32);z=float(t)
            d=(1-b)*(1-t)**2/4-b*t*t/2
            if not t:
                assert (d<l)==(b<Q(3,5))
                assert (abs(d)<abs(l))==((b<Q(3,5))or(b>Q(5,7)))
            Y=code(z);P=Y.T@six(beta)@Y
            p=P.sum(1);T=P/p[:,None]
            E,U=centered_spectrum(P);eq(E,sorted([float(l),float(d)]))
            X=np.stack(([2,-1,-1],[0,sqrt(3),-sqrt(3)]),axis=1)/sqrt(2)
            eq(X.T@(p[:,None]*X),np.eye(2));eq(T@X,X*np.array([float(l),float(d)]))
            eq(Y@X[:,0],minus)
            info=(xlogy(Y,2*Y/np.tile(np.maximum(Y[:3]+Y[3:],1e-60),(2,1)))).sum()/(6*log(2))
            eq(info,2/3+k(z*z)/3)
            for y in range(3):
                seen=set(np.where(Y[:,y]>0)[0]%3)
                assert len(seen)==2
            out.append(dict(t=str(t),d=str(d),information=info,id_win=d<l,sq_win=abs(d)<abs(l)))
        rows.append(dict(beta=str(b),ell=str(l),plus=str(eplus),role=str(bare),
                         positive_global_sq=eplus>abs(bare),negative=out))
    return rows

def main():
    r,z=frontier();c=initial();u=unlabelled()
    dump('request.json',dict(crossing=r,controller=z,grouped=c,unlabelled=u))
    print('Interior crossing:',r)
    print('Frontier samples, grouped codes and unlabelled laws:',len(z),len(c),sum(len(x['negative'])for x in u))
if __name__=='__main__':main()
