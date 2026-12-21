"""Finite tests of partially revealed histories. No sampling."""
from itertools import product, combinations
from fractions import Fraction as Q
import numpy as np
from archive import words, close

def weighted():
    # Three independent candidate records. Each discloses a binary prefix
    # through a binary asymmetric channel. Each current label pair is fair.
    W=[[Q(4,5),Q(1,5)],[Q(2,5),Q(3,5)]]
    po=[sum(W[x][o] for x in range(2))/2 for o in range(2)]
    M=3
    exact=guess=ref=tail=Q(0)
    threshold=Q(7,5)
    for past in product(range(2),repeat=M):
        for o in range(2):
            likelihood=[W[x][o] for x in past]
            prob=sum(likelihood)/(M*2**M)
            w=[z/sum(likelihood) for z in likelihood]
            guess+=prob*max(w)
            ref+=po[o]/(M*2**M)
            tail+=sum((z for z in likelihood if z>=threshold*po[o]),Q(0))/(M*2**M)
            by_row=direct=Q(0)
            for a in product(range(2),repeat=M):
                split=[[i for i,v in enumerate(a) if v==j] for j in range(2)]
                row=sum(sum(w[i]**2 for i in T)/sum(w[i] for i in T)
                        for T in split if T)
                assert row<=2*max(w)
                by_row+=row/2**M
                for b in product(range(2),repeat=M):
                    val=Q(-1)
                    for T in split:
                        if not T:continue
                        masses=[sum(w[i] for i in T if b[i]==j) for j in range(2)]
                        val+=2*sum(z*z for z in masses)/sum(masses)
                    direct+=val/4**M
            assert by_row==direct
            exact+=prob*direct
    assert ref==Q(1,M) and guess<=tail+threshold*ref
    assert exact<=2*guess
    return dict(events=2**(3*M+1),pearson=str(exact),guess=str(guess),
                reference_guess=str(ref),threshold=str(threshold),upper=str(tail+threshold*ref))

def rates():
    x=words(False)
    v=np.array([0,2,3,1])
    a=np.array([(v[i],j,v[v[i^j]],i^v[j]) for i,j in product(range(4),repeat=2)])
    assert set(map(tuple,a))<=set(map(tuple,x))
    z=words(True)
    b=z[(z[:,1]+2*z[:,2]+3*z[:,3])%4<2]
    out={}
    for lab,cell in [('split',a),('cyclic',b)]:
        ent=[]
        for l in range(1,4):
            values=[]
            for I in combinations(range(4),l):
                _,counts=np.unique(cell[:,I],axis=0,return_counts=True)
                p=counts/len(cell)
                values.append(float(-p@np.log2(p)))
            close(values,values[0])
            ent.append(values[0])
        close(ent,[2,4,4+(lab=='cyclic')])
        out[lab]=dict(prefix_bits=ent,rate_at_quarters=[
            ((4-t)*ent[1]+t*ent[2])/4 for t in range(5)])
    return out

def run():return dict(weighted=weighted(),prefix=rates())
if __name__=='__main__':print(run())
