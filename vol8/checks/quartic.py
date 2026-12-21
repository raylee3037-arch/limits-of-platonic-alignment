"""An explicit infinitesimal flex at the minimum row count. Read the
t^4 coefficient from the generators and compare to the actual orthogonals."""
from itertools import product
import sys
from pathlib import Path
import numpy as np
from scipy.linalg import expm
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'experiments'))
from population import eq,dump

def main():
    t=np.arange(4)*np.pi/4
    U=np.stack((np.cos(t),np.sin(t)),axis=1)
    V=U[:,::-1]*[-1,1]
    B=np.zeros((2,2))
    A=[];H=[]
    for i in range(4):
        A.append(np.kron([[0,-1],[1,0]],B))
        B=B+(-1)**i*np.outer(V[i],V[i])
        H.append(np.kron(np.eye(2),U[i,:,None]))
    eq(B,0)
    terms=[]
    for i,h in enumerate(H):
        a,b=A[i],A[(i+1)%4]
        eq((a-b)@h,0)
        terms.append(np.sum(((a@a-b@b)@h)**2)/64)
    eq(sum(terms),1/64)
    out=[]
    for t in [2.**(-j) for j in range(1,10)]:
        Q=np.array([expm(t*a) for a in A])
        for a in Q:eq(a.T@a,np.eye(4))
        d=sum(np.sum(((Q[i]-Q[(i+1)%4])@h)**2)for i,h in enumerate(H))/16
        pair=np.sum((Q[1]-Q[0])**2)/4
        eq(pair,1-np.cos(t))
        L,_,R=np.linalg.svd(Q.mean(axis=0))
        error=np.linalg.norm(Q-L@R)/4
        assert error>=np.sqrt(pair/8)-1e-12
        out.append(dict(t=t,deficit_over_gamma=d,frame_error=error,coeff=d/t**4))
    assert abs(out[-1]['coeff']-1/64)<1e-7
    print(out[0],out[-1])
    dump('quartic.json',dict(terms=terms,observations=out))
if __name__=='__main__':main()
