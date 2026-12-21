"""Five-task calibration with actual 150-state Markov laws and fits on O(2)^5."""
from itertools import product
from math import pi
import numpy as np
from scipy.optimize import minimize
from population import eq,components,centered,dump

lam=1/8;rho=1/4;gam=rho/40
A=np.arange(30)%6*pi/3
H=np.sqrt(2)*np.stack([np.cos(A),np.sin(A)],axis=1)
eq(H.T@H,30*np.eye(2))
V=range(5)
def wrap(t):
    return (t+pi)%(2*pi)-pi

def experiment(k):
    n=np.stack([np.cos(k),np.sin(k)],axis=1)
    a=n@H.T
    G=np.zeros((10,10))
    T=np.zeros((150,150));S=np.zeros_like(T)
    go=np.repeat(np.arange(5),30)
    p2=[]
    for i in V:
        j=(i+1)%5
        L=slice(i*30,i*30+30);R=slice(j*30,j*30+30)
        D=np.outer(n[i],n[i])+np.outer(n[i-1],n[i-1])
        local=(1+H@((lam*np.eye(2)-gam*D)*4/3)@H.T)/30
        pair=(1+rho/5*np.outer(a[i],a[i]))/30
        eq(local.sum(1),1);eq(pair.sum(1),1)
        p2.append(pair)
        assert local.min()>=2/90-2e-14 and pair.min()>0
        T[L,L]=.75*local
        T[L,R]=T[R,L]=pair/8
        S[L,R]=S[R,L]=pair/2
        r=np.zeros((5,2));r[i]=n[i];r[j]=-n[i]
        G+=np.outer(r.ravel(),r.ravel())
    eq(np.linalg.eigvalsh(G)[:5],0);assert np.linalg.eigvalsh(G)[5]>1e-6
    p,T,B=components(T/150)
    _,S,C=components(S/150)
    E=np.kron(np.eye(5),H/np.sqrt(30))
    eq(E.T@B@E,lam*np.eye(10)-gam*G)
    _,M=centered(B,p,go);_,M0=centered(C,p,go)
    eig=np.linalg.eigvalsh(M)
    eq(eig[-5:],lam);eq(eig[:-10],0)
    assert 0<eig[-10] and eig[-6]<lam-1e-5
    eq(np.linalg.eigvalsh(M0)[:-5][-1],0)
    return E.T@B@E,E.T@C@E,eig[-10:],np.linalg.eigvalsh(M0)[-5:],T,S

def matrices(s,phi):
    a=np.cos(phi);b=np.sin(phi)
    return np.stack((a,-s*b,b,s*a),axis=-1).reshape((-1,2,2))

def stats(Q,B,C):
    F=Q.transpose(0,2,1).reshape(10,2)
    eq(F.T@F,5*np.eye(2))
    W=F.T@B@F/5
    trace=W.trace()/2
    own=(W*W).sum()/2
    top=np.linalg.norm(B@F)**2/10
    common=2-np.linalg.svd(Q.mean(0),compute_uv=False).sum()
    assert own<=top+1e-13 and top<=lam*trace+1e-13
    return dict(raw=trace,squared=own,energy=top,plain=np.sum(F*(C@F))/10,shared_loss=common)

def branches(k,B,C,T,S,rng):
    out=[];runs=[]
    for signs in product((1.,-1.),repeat=5):
        s=np.array(signs)
        e=(s-np.roll(s,-1))*k
        hole=wrap(e.sum())
        a=np.r_[0.,np.cumsum(e-hole/5)[:-1]]
        Q=matrices(s,a)
        measured=stats(Q,B,C)
        X=np.vstack([H@q.T for q in Q])
        num=np.sum(X*(T@X))/300
        eq(num,measured['raw'])
        eq(np.sum(X*(S@X))/300,measured['plain'])
        eq(X.T@X/150,np.eye(2))
        low=1-np.cos(hole/5)
        eq([lam-num,rho/10-measured['plain']],[gam*low,rho/10*low])
        if abs(hole)<1e-8:
            eq(T@X,lam*X)
            eq([measured['squared'],measured['energy']],[lam*lam,lam*lam])
        if s.min()!=s.max():
            # Both determinant components present: for either sign of fixed Q
            # one local component has trace zero against it at every angle.
            for d in (1.,-1.):
                R=matrices(np.array([d]),np.array([.784]))[0]
                z=(R-Q)**2
                eq(z.sum((1,2))[s!=d]/2,2.)
        out.append(dict(signs=s,solution=wrap(a),hole=hole,barrier=gam*low,**measured))
        def fun(x):
            y=np.r_[0.,x]
            d=y+e-np.roll(y,-1)
            return 1-np.cos(d).mean(),((np.sin(d)-np.roll(np.sin(d),1))/5)[1:]
        x0=rng.uniform(-pi,pi,4)
        eq(fun(x0)[1],[(fun(x0+y)[0]-fun(x0-y)[0])*5e5 for y in np.eye(4)*1e-6],1e-8)
        for idx in range(24):
            x=rng.uniform(-pi,pi,4)
            m=minimize(fun,x,jac=True,method='BFGS',options=dict(maxiter=500,gtol=1e-10))
            loss=m.fun
            assert loss>low-1e-11
            v=stats(matrices(s,np.r_[0.,m.x]),B,C)
            eq([v['raw'],v['plain']],[lam-gam*loss,rho/10*(1-loss)])
            runs.append(dict(signs=s,seed_index=idx,start=x,end=wrap(m.x),loss=loss,target=low,
                        deficit=(loss-low),hit=(loss-low<=1e-8),steps=m.nit,scipy_status=m.status,
                        gradient=np.linalg.norm(m.jac),**v))
    return out,runs

def main():
    rng=np.random.default_rng(14035)
    result=[]
    for name,angles in (('locked',[0,1,2,3,4]),('mixed',[0,1,2,3,2])):
        k=np.array(angles)*pi/6
        B,C,ev,base,T,S=experiment(k)
        points,runs=branches(k,B,C,T,S,rng)
        cnt=sum(abs(p['hole'])<1e-9 for p in points)
        mix=min(p['barrier']for p in points if p['signs'].min()<p['signs'].max())
        assert cnt==(2 if name=='locked'else 8)
        eq(mix,gam*(1-np.cos(pi/15))if name=='locked'else 0.)
        print(name,'branches',cnt,'barrier',mix,'fits',sum(r['hit']for r in runs),len(runs))
        print('positive spectrum',ev.round(7),'plain',base.round(7))
        result.append(dict(name=name,k=angles,valid=cnt,mixed_barrier=mix,spectrum=ev,
                           plain=base,profiles=points))
        dump('angles-'+name+'.json',runs)
    dump('rings.json',result)
if __name__=='__main__':main()
