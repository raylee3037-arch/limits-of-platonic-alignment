"""Direct operator tests of the one-bit bound at two scales and both rates.
Work on the simultaneous-permutation invariant sector. The orthogonal
complement is excluded by the strict bound in the text, independently of
these computations. U averages independent writes on the SAME underlying X.
"""
from itertools import permutations,product
from pathlib import Path
import sys
import numpy as np
from scipy.sparse import csr_matrix
from scipy.linalg import helmert
from population import eq,dump
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'checks'))
from onebit import tag,sign,words

def catalogue():
    # Index 0 and 1 are the representative ordered edge. sigma maps original
    # positions into recorded positions, including the known cue and its hint.
    sigma=list(permutations(range(4)))
    ed=list(permutations(range(4),2))
    slots=np.empty((64,24),int)
    for i,x in enumerate(words):
        for j,s in enumerate(sigma):
            y=tuple(x[s.index(t)] for t in range(4))
            slots[i,j]=4*ed.index(s[:2])+2*tag(y)+(sign(y)<0)
    return slots

def one_bit(n):
    assert n in (1,2)
    S=catalogue()
    if n==1:code=S
    else:
        a=S[:,None,:,None]
        b=S[None,:,None,:]
        code=(((a//2)*24+b//2)*2+(a+b)%2).reshape(64**2,24**2)
    return code,24**n*2

def observable(n,mode):
    q=4**n
    # Same group conventions as product(words,repeat=n).
    x=np.asarray(list(product(words,repeat=n)))
    first=np.sum(x[:,:,0]*4**np.arange(n-1,-1,-1),axis=1)
    second=np.sum(x[:,:,1]*4**np.arange(n-1,-1,-1),axis=1)
    sw=[words.index((z[1],z[0],z[2],z[3])) for z in words]
    swap=np.ravel_multi_index(tuple(np.asarray(sw)[b] for b in np.indices((64,)*n).reshape(n,-1)),(64,)*n)
    eq(first[swap],second);eq(swap[swap],np.arange(len(first)))
    if mode=='bit':
        codes,count=one_bit(n)
        ids=q*codes+first[:,None]
    elif mode=='class':
        ids=first[:,None];count=1
    elif mode=='public':
        # Pair coordinates suffice for the invariant cyclic subspace generated
        # by H in the completely disclosed world.
        count=q
        ids=(first+q*second)[:,None]
    else:raise ValueError(mode)
    size=q*count
    rr=np.repeat(np.arange(len(x)),ids.shape[1])
    U=csr_matrix((np.full(rr.size,1./ids.shape[1]),(rr,ids.ravel())),shape=(len(x),size))
    eq(np.asarray(U.sum(axis=1)).ravel(),1)
    eq(np.asarray(U.sum(axis=0)).ravel()/len(x),1/size)
    eq(U@(np.arange(size)%q),first)
    return U,first==second,swap

def compute(n,mode,observed,constant):
    q=4**n;m=q-1
    p=1/64 if constant else 1/(16*q)
    lam=1-p
    U,match,swap=observed
    nw,size=U.shape
    rate=p*(1+(0 if constant else match.astype(float)))
    Uadj=U.T.tocsr()*(size/nw)
    H=helmert(q).T*np.sqrt(q)
    Z=np.arange(size)%q
    H=H[Z]
    def exposure(f):
        return Uadj@((U@f)[swap])
    leak=exposure(H)
    # In the fixed rate control both the iid same-label and the matched
    # reorienting branch reduce to the class projection IN THIS SECTOR.
    keep=np.full(size,lam) if constant else Uadj@(1-rate)
    def T(f):
        part=(keep[:,None]*f).reshape(-1,q,f.shape[1]).mean(axis=0)
        cross=(U@f)[swap]
        crossed=(cross*p if constant else rate[:,None]*cross)
        return Uadj@crossed+keep[:,None]*part[Z]/np.mean(keep)
    eq(T(np.ones((size,1))),1)
    eq(T(H),lam*H+p*leak)
    eq(H.T@leak/size,0)
    C=np.sum(leak**2)/size
    eq(C,{'class':0.,'public':m,'bit':(1/6)**n}[mode])
    # The mean-zero invariant directions orthogonal to H transmit with
    # norm at most 4p. Iterate a complete m-frame. Stop on actual residual.
    F=H.copy()
    for it in range(30):
        Y=T(F)
        coeff=F.T@Y/size
        res=np.linalg.norm(Y-F@coeff)/np.sqrt(size)
        if res<5e-13:break
        Y-=Y.mean(axis=0)
        F=np.linalg.qr(Y,mode='reduced')[0]*np.sqrt(size)
    eq(F.T@F/size,np.eye(m));eq(F.mean(axis=0),0)
    eq(coeff,coeff.T)
    evals=np.linalg.eigvalsh(coeff)
    assert res<5e-13 and evals[0]>lam-5e-13
    M=H.T@F/size
    left,_,right=np.linalg.svd(M)
    E=np.linalg.norm(F-H@(left@right))/np.sqrt(size)
    r=np.linalg.norm(F-H@M)/np.sqrt(m*size)
    y=p*np.sqrt(C/m)
    assert (r-y)**2<=80*p*y**2+1e-22
    assert 3*y/32<=r+2e-12
    assert np.sqrt(m)*r<=E+1e-13
    return dict(n=n,mode=mode,control=constant,q=q,raw_worlds=len(swap),
                states_in_sector=size,p=p,pearson=C,steps=it,residual=res,
                spectrum_min=evals[0],spectrum_max=evals[-1],r=r,frame_error=E,
                first_order=y,ratio=r/y if y>1e-11 else None)

def main():
    rows=[]
    for n,mode in product((1,2),('class','bit','public')):
        law=observable(n,mode)
        for constant in (False,True):
            z=compute(n,mode,law,constant)
            rows.append(z)
            print(n,mode,'fixed' if constant else 'base','r',z['r'],'ratio',z['ratio'],
                  'res',z['residual'],flush=True)
        del law
    dump('bit_cost.json',rows)
if __name__=='__main__':main()
