"""Checks for private/phase coupling at nonzero training slack.
Loss units h are dimensionless after dividing T by the phase rate.
Use small exact matrices, plus random graphs over the optimal plane.
"""
from math import sin,cos,tan,atan2,sqrt,asin,hypot
from pathlib import Path
from fractions import Fraction
import json
import numpy as np
from rotation import register,EDGES,rot
if not __debug__:raise RuntimeError("Use Python without -O")
ROOT=Path(__file__).resolve().parents[1]
SEED=1310481
HEADS=('id','linear','free')

def proof_constants():
    a,b,c,d,e,f,g,h,i=map(Fraction,['1.94','.37','.506','.65','.05','.056','.016','.303','.730'])
    u=a*b-c*d*d-f-g-Fraction('.40')
    v=2*c*d*e+h
    w=a-c*e*e-i
    assert u>0 and w>0 and 4*u*w>v*v
    assert Fraction('.505')**2+Fraction(1,4)<c
    return [str(k) for k in [u,v,w,4*u*w-v*v]]

def model(z):
    b=sqrt(2*z/9);theta=atan2(2*b,1-z)/2
    g=hypot(1-z,2*b)
    top=(1+z+g)/2
    T=np.zeros((11,11));T[0,0]=T[1,1]=1;T[5,0]=T[0,5]=b;T[5,5]=z
    return T,theta,g,top

def angle(z,h,head):
    T,theta,g,top=model(z)
    if head=='linear':h=h/(top+sqrt(top*top-h))
    if head=='free':g*=1+z
    return theta+asin(sqrt(h/g))
def tilt(z,h,head):
    T,theta,g,top=model(z)
    T1=T@T if head=='free' else T
    limit=angle(z,h,head)
    if h==0:return theta,0.,0.
    if head!='linear':
        t=atan2(2*T1[0,5],T1[0,0]-T1[5,5]-.5)/2
        a=min(t,limit)
        hp=g*(1+z if head=='free' else 1)*sin(a-theta)**2
        return a,max(h-hp,0.),hp
    if z==0:return 0.,1-sqrt(1-h),0.
    def details(a):
        penalty=g*sin(a-theta)**2
        m=top-penalty
        hp=penalty*(top+m)
        u=1-sqrt(1-h+hp)
        # The derivative changes sign when this vanishes.
        return 2*m*(1-z-2*T[0,5]/tan(2*a))-(1-u),max(u,0.),hp
    hi=limit;lo=theta
    if details(hi)[0]<=0:return hi,0.,h
    for _ in range(70):
        a=(hi+lo)*.5
        if details(a)[0]>0:hi=a
        else:lo=a
    a=(hi+lo)/2;d,j,hp=details(a)
    assert abs(d)<4e-10
    return a,j,hp

def loss(T,F,head):
    top=np.linalg.eigvalsh(T)[-2:]
    t=T@F
    M=np.swapaxes(F,-1,-2)@t
    if head=='id':return top.sum()-np.trace(M,axis1=-2,axis2=-1)
    g=M if head=='linear' else t
    return top@top-np.sum(g*g,axis=(-2,-1))
def construct(a,j,sign=1,axis=1):
    F=np.eye(11,2);F[0,0]=cos(a);F[5,0]=sin(a)
    F[:,axis]*=sqrt(1-j);F[2,axis]=sign*sqrt(j)
    return F
def exact_cases(z,h,head):
    T,theta,g,top=model(z);a,y,hp=tilt(z,h,head);value=sin(a)**2+2*y
    F=[construct(a,y),construct(a,y,-1)@rot(.23),construct(theta,0)@np.diag([1.,-1.])]
    for i,f in enumerate(F):
        assert abs(loss(T,f,head)-(h if i<2 else 0))<3e-14
    C=[F[i][:5].T@F[j][:5] for i,j in EDGES]
    got=register(C)[0]['calibrated']
    assert abs(got-value)<1e-11
    for more in [z,(z+.125)/2,.125]:
        t=angle(more,hp,head)
        assert t>=a-3.e-13 and abs(loss(model(more)[0],construct(t,y),head)-h)<4.e-14
    # Concentrate private and shared tilts in one column. No optimization
    # over the other coordinate. Evaluate the actual matrix score.
    B=np.linspace(theta,angle(z,h,head),33)
    v=top-g*np.sin(B-theta)**2
    if head=='linear':J=1-np.sqrt(np.maximum(0.,top**2-h))/v
    elif head=='free':J=1-(top**2-h)/(top**2-(1+z)*g*np.sin(B-theta)**2)
    else:J=1-(top-h)/v
    J=np.maximum(0.,J)
    test=np.stack([construct(t,j,1,0) for t,j in zip(B,J)])
    assert np.max(abs(loss(T,test,head)-h))<2e-13
    concentrated=float(np.max(np.sin(B)**2*(1-J)+2*J))
    assert concentrated<=value+3e-13
    return dict(z=z,h=h,head=head,x=sin(a)**2,j=y,h_first=hp,
        value=value,registered=got,concentrated=concentrated)

def graph_samples(z,h,head,rng,n):
    T,theta,g,top=model(z)
    U=np.eye(11)
    U[np.ix_([0,5],[0,5])]=rot(theta)
    V=U[:,[0,1]];W=U[:,2:]
    Z=rng.normal(size=(2*n,9,2))
    # Include directional and differently oriented attacks.
    Z[0::4,3:,1]=0;Z[1::4,3:,:]*=.015;Z[2::4,3,:]*=80
    Z/=np.linalg.norm(Z,axis=(1,2),keepdims=True)
    G=np.swapaxes(Z,-1,-2)@Z
    eig,P=np.linalg.eigh(G)
    def graph(t):
        w=1/np.sqrt(1+t[:,None]**2*np.maximum(0,eig))
        return ((V+t[:,None,None]*(W@Z))@P*w[:,None,:])@np.swapaxes(P,-1,-2)
    lo=np.zeros(2*n);hi=np.full(2*n,.5)
    for _ in range(40):
        mid=(lo+hi)/2
        feas=loss(T,graph(mid),head)<=h
        lo=np.where(feas,mid,lo);hi=np.where(feas,hi,mid)
    F=graph(lo)
    assert np.max(abs(loss(T,F,head)-h))<1e-11
    left,_,right=np.linalg.svd(F[:,:2,:])
    F=F@np.swapaxes(left@right,-1,-2)
    err=2-np.sum(F[:n,:5,:]*F[n:,:5,:],axis=(1,2))
    a,y,_=tilt(z,h,head)
    bound=sin(a)**2+2*y
    x=np.sum(F[:,5,:]**2,axis=1)
    j=np.sum(F[:,2:5,:]**2,axis=(1,2))
    if head=='linear':
        r=F[:,5,:]-tan(a)*F[:,0,:]
        assert np.max(x+2*j+.38*np.sum(r*r,axis=1))<=bound+5e-13
    assert float(err.max())<=bound+5e-13
    return float(err.max()),float(bound-err.max())
def main():
    rng=np.random.default_rng(SEED)
    cases=[];tests=[];n=512
    for head in HEADS:
        lim=1/64 if head=='linear' else 1/32
        for z in [0.,1.e-9,1.e-6,.0001,.001,.004,.01,.02,.03,.05,.09,.125]:
            for ratio in [0.,.0001,.01,.125,.5,.9999,1.]:
                h=lim*ratio
                cases.append(exact_cases(z,h,head))
            hi,gap=graph_samples(z,lim,head,rng,n)
            tests.append(dict(z=z,head=head,h=lim,edge=hi,margin=gap))
    for head in HEADS:
        a=[x for x in cases if x['head']==head and x['z']==.05]
        print(head,a[-1]['x'],a[-1]['j'],a[-1]['value'])
    print(len(cases),'witnesses,',len(cases)*33,'one-axis alternatives,',len(tests)*n,'boundary pairs')
    report=dict(seed=SEED,quadratic=proof_constants(),cases=cases,boundary=tests,pairs_per_batch=n)
    (ROOT/'results'/'sensor_slack.json').write_text(json.dumps(report,indent=2)+'\n',encoding='utf8')
if __name__=='__main__':main()
