"""Build the entire four-cue experiment before any conditional projection.
Sampling is the same across both laws. No report-dependent pairing rule.
"""
from pathlib import Path
from itertools import product
import sys
import numpy as np
from population import dump,components,centered,eq
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'checks'))
from visibility import words,rewrite,hidden_bank,visible_bank,V

p0=1/64;lam=1-p0
grid=(0.,.01,.10,.5,1.)
h=np.array([[1.,1.,1.],[1.,-1.,-1.],[-1.,1.,-1.],[-1.,-1.,1.]])
eq(h@h.T,4*np.eye(4)-1)

def reports(W,rows,i):
    # Compute P(Y|object) from t_y and actual weights in its support.
    # For a permanent bank append current label to the public bank.
    labels=[];obs=[]
    for t,cell in rows:
        tot=sum(cell.values())
        for a in sorted(set(w[i]for w in cell)):
            labels.append(a)
            obs.append([float(t*64*cell.get(w,0)/tot)if w[i]==a else 0. for w in W])
    Y=np.array(obs).T
    eq(Y.sum(1),1)
    lab=np.array(labels,dtype=int)
    eq(Y@h[lab],h[np.array(W)[:,i]])
    return Y,lab

def design(split,kind):
    W=words(split)
    if kind.startswith('rewrite'):G=rewrite(split,kind.endswith('full'),False)
    elif kind.startswith('bank'):
        c=visible_bank(split) if kind.endswith('full') else hidden_bank(split)
        G=[c]*4
    elif kind=='raw':G=[[(1/64,{x:1})for x in W]]*4
    elif kind=='class':G=[[(1.,dict.fromkeys(W,1))]]*4
    else:raise ValueError(kind)
    z=[reports(W,G[i],i)for i in V]
    return np.array(W),[a for a,b in z],[b for a,b in z]

def create(des,rho,match):
    W,Y,L=des
    n=np.array(list(map(len,L)))
    Z=np.repeat(np.concatenate(L),3)
    U=np.repeat(np.arange(4),n*3)
    ranges=np.split(np.arange(len(U)),np.cumsum(n*3)[:-1])
    prob=np.repeat(np.concatenate([v.mean(0) for v in Y]),3)/12
    T0=np.zeros((len(Z),len(Z)))
    P=np.zeros_like(T0)
    J=[[j for j in V if j!=i]for i in V]
    hint=rho*np.eye(3)+(1-rho)/3
    for i,j in product(V,repeat=2):
        if i==j:continue
        a=Y[i];b=Y[j]
        alpha=p0*(1+match*(W[:,i]==W[:,j]))
        pair=np.outer(hint[J[i].index(j)],hint[J[j].index(i)])
        left=np.ix_(ranges[i],ranges[j])
        T0[left]=np.kron(a.T@b,pair)/(12*64)
        P[left]=np.kron(a.T@(alpha[:,None]*b),pair)/(12*64)
    eq(T0.sum(1),prob);eq(T0,T0.T)
    stay=prob-P.sum(1)
    for i,a in product(V,repeat=2):
        A=np.where((U==i)&(Z==a))[0]
        eq(stay[A].sum(),(1-p0*(1+.25*match))/16)
        P[np.ix_(A,A)]+=np.outer(stay[A],stay[A])/stay[A].sum()
    p,T,A=components(P)
    eq(p,prob)
    H=h[Z]
    D=(T0@H)/p[:,None]
    eq(T@H,lam*H+p0*D)
    return U,p,T,A,H,D

def polar(F,p):
    e,V=np.linalg.eigh(F.T@(p[:,None]*F))
    assert e.min()>1e-7
    return F@(V/np.sqrt(e))@V.T
def norm2(F,p):
    return p@(F*F).sum(1)/3
def score(F,T,p):
    return p@(F*(T@F)).sum(1)/3

def test(des,rho,match):
    U,p,T,A,H,D=create(des,rho,match)
    Y=H+p0*D
    F=[];Q=H.copy()
    for i in V:
        L=(U==i);z=p[L]*4
        eq(z@H[L],0)
        eq(H[L].T@(z[:,None]*H[L]),np.eye(3))
        eq(z@D[L],0)
        eq(H[L].T@(z[:,None]*D[L]),0)
        G=polar(Y[L],z)
        eq(z@G,0);eq(G.T@(z[:,None]*G),np.eye(3))
        F.append(G)
    F=np.vstack(F)
    Q[U==1,0]*=-1
    comp=score(F,T,p);upper=norm2(T@F,p)
    eq(score(H,T,p),lam)
    alt=score(Q,T,p)
    leak=norm2(D,p)
    R=F-H
    assert comp>=lam+.96*p0*p0*leak-1e-13
    assert comp**2>=lam**2+1.8*p0*p0*leak-1e-13
    assert upper>=comp*comp-1e-13
    assert norm2(R,p)<=p0**2*leak+1e-13
    if not match:eq(alt,lam)
    else:assert alt<lam-1e-8
    B,G=centered(A,p,U)
    top=np.linalg.eigvalsh(G)
    sig=np.linalg.eigvalsh(B.T@(A@A)@B)
    if leak<1e-22 and match:
        eq(top[-3:],lam);eq(sig[-3:],lam**2)
        assert top[-4]<lam-1e-6 and sig[-4]<lam**2-1e-6
    if leak>1e-8:assert top[-1]>lam and sig[-1]>lam**2
    assert top[-1]>=comp-1e-12
    assert np.linalg.eigvalsh(A).min()>=-2*p0-1e-10
    return dict(rho=rho,bonus=bool(match),n=len(A),sigma2=leak,honest=lam,flipped=alt,
                tilted=comp,extra=comp-lam,tilted_transfer=upper,
                score_upper=top[-5:],energy_upper=sig[-5:])

def main():
    result=[]
    for split in (0,1):
        for kind in ('class','raw','rewrite-mean','rewrite-full','bank-mean','bank-full'):
            des=design(split,kind)
            g=grid if kind!='raw' else [0.,.01,1.]
            r=[test(des,r,b)for b in (1,0)for r in (g if b else (0.,1.))]
            low=r[0]['sigma2'];high=r[len(g)-1]['sigma2']
            for v in r:
                t=v['rho'];eq(v['sigma2'],low*(1-t*t)+high*t*t)
                if kind=='class'or kind.endswith('full'):eq(v['sigma2'],0)
                if kind=='raw':eq(v['sigma2'],(1+2*t*t)/3)
            print('split'if split else 'cyclic',kind,low,high,r[len(g)-1]['extra'],flush=True)
            result.append(dict(world='split'if split else'cyclic',kind=kind,rows=r))
    dump('traffic.json',result)

if __name__=='__main__':main()
