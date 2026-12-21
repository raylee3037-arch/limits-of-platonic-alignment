"""All functions on a finite local alphabet. Exact, discrete, no random draws.
Environment e shares all S bits except S=e; every pair has one stable bit.
The normalized sum of the S bits attains the global sharp bound.
"""
from fractions import Fraction as F
from itertools import combinations
import numpy as np
def cube(m):
    return 1-2*((np.arange(2**m,dtype=np.int64)[:,None]>>np.arange(m))&1)
def walsh(X):
    w=np.ones((len(X),1),dtype=np.int64)
    for k in range(X.shape[1]):w=np.hstack([w,w*X[:,k,None]])
    return w[:,1:]
def verify(n):
    assert n in (3,4)
    k=3
    pairs=list(combinations(range(3),2))
    raw=cube(n-1+3+3)
    local=cube(n+2)
    U=walsh(local)
    assert np.array_equal(U.T@U,len(local)*np.eye(len(local)-1,dtype=np.int64))
    assert np.all(U.sum(0)==0)
    C=[];grams=[];m=U.shape[1]
    for e in range(n):
        cols=[]
        for i in range(k):
            # Each shared bit is dropped only in its own environment.
            ids=[j if j<e else (n-1+i if j==e else j-1) for j in range(n)]
            ids+=[n+2+j for j,p in enumerate(pairs) if i in p]
            X=raw[:,ids]
            W=walsh(X)
            assert np.array_equal(W.T@W,len(raw)*np.eye(m,dtype=np.int64))
            assert np.all(W.sum(0)==0)
            cols.append(X)
        C.append(cols)
        B=np.column_stack([walsh(x) for x in cols])
        M=B.T@B
        assert (M%len(raw)==0).all()
        grams.append(M//len(raw))
        # Matching upper witness, target formula is the sum of all raw scores.
        Z=np.column_stack([X[:,:n].sum(1) for X in cols])
        T=Z.sum(1)
        assert np.all(Z.sum(0)==0)
        assert np.all(np.diag(Z.T@Z)==n*len(raw))
        for z in Z.T:
            cross=int(z@T)
            assert cross>0 and F(cross**2,int(z@z)*int(T@T))==F(3*n-2,3*n)
    # Every n-1 environments, and every pair of sensors on all n environments.
    for omitted in range(n):
        for e in range(n):
            if e!=omitted:
                assert all(np.array_equal(x[:,omitted],C[e][0][:,omitted]) for x in C[e])
    for pair in pairs:
        i,j=pair
        a,b=[n+[p for p in pairs if r in p].index(pair) for r in pair]
        assert all(np.array_equal(x[i][:,a],x[j][:,b]) for x in C)
    # Full average Gram operator on three complete centered function spaces.
    # Symmetric nonnegative entries and row sums bound its largest eigenvalue.
    T=sum(grams)
    assert np.array_equal(T,T.T) and T.min()==0
    assert int(T.sum(1).max())==3*n-2
    f=F(3*n-2,3*n)
    print('PASS sign world',n,'environments',len(raw),'states per environment',
       len(local),'local observations','Gram order',len(T),'best squared cosine',f,flush=True)
    return f
if __name__=='__main__':
    for n in (3,4):verify(n)
