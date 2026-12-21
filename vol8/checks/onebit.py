"""Exact checks of the product dual and one-bit partition. No floating-point FFT."""
from itertools import product,combinations
from collections import Counter
from fractions import Fraction as Q
from pathlib import Path
import json
from blocks import plus
if not __debug__:raise RuntimeError("Run without -O")
V=range(4)
pairs=list(combinations(V,2))
H=((8,-4,-2,1),(-4,8,1,-2),(-2,1,0,0),(1,-2,0,0))
words=[z for z in product(V,repeat=4) if sum(z)%4==0]
ones=set(tuple(map(int,s)) for s in (
"0000 0112 0121 0233 1133 1201 1210 1322 "
"2011 2222 2303 2330 3023 3032 3100 3311").split())
def tag(w):return ((w[1]+2*w[2]+3*w[3])%4)//2
def sign(w):return 1 if plus(w,(tag(w),)*4) in ones else -1

def verify_fourier():
    # Real, imaginary parts of the unnormalized Fourier transform of the EVEN part.
    def hs(i,j):return Q(H[i][j]+H[-i][-j],2)
    def d(a,b,pos):
        return sum(hs(i,j)*((1,0),(0,-1),(-1,0),(0,1))[(i*a+j*b)%4][pos]
                   for i,j in product(V,repeat=2))
    assert all(d(i,j,1)==0 for i,j in product(V,repeat=2))
    D=[[d(i,j,0) for j in V] for i in V]
    assert D==[[4,4,0,4],[4,0,12,24],[0,12,12,12],[4,24,12,0]]
    sq=max(sum((row[j]/24)**2 for row in D) for j in V)
    assert sq==Q(23,18)
    for z in words:
        w=sum(hs(z[i],z[j]) for i,j in pairs)/48
        val=int(z==(0,)*4)+Q(int(z in [(1,)*4,(3,)*4]),2)
        assert w==val
    return dict(D=[[int(x)for x in r]for r in D],worst_column=str(sq))

def verify_cell(cell):
    w=[z for z in words if tag(z)==cell]
    assert len(w)==32 and sum(map(sign,w))==0
    for i,j in pairs:
        cells=Counter((z[i],z[j]) for z in w)
        assert len(cells)==16 and set(cells.values())=={2}
    assert all(sum(sign(z) for z in w if z[i]==a)==0 for i in V for a in V)
    values=[]
    levels=Counter()
    for i,j in pairs:
        s=0
        for a,b in product(V,repeat=2):
            members=[z for z in w if (z[i],z[j])==(a,b)]
            t=sum(map(sign,members))
            s+=t*t
            for z in members:levels[z]+=t
        values.append(Q(s,64))
    assert values==[Q(1,2),0,0,0,0,Q(1,2)]
    assert all(levels[z]==2*sign(z) for z in w)
    return [str(x) for x in values]

def verify_two():
    # Do not factor the conditional distributions. Test all 8 posterior cells
    # and all 36 projected pair choices directly from the 4096-word support.
    rows=list(product(words,repeat=2))
    table={}
    for u,v in rows:
        table.setdefault((tag(u),tag(v),sign(u)*sign(v)),[]).append((u,v))
    assert len(table)==8
    peak=0
    for block in table.values():
        assert len(block)==512
        for i,j in product(V,repeat=2):
            s=Counter((x[i],y[j]) for x,y in block)
            assert len(s)==16 and set(s.values())=={32}
        C=[]
        for (i,j),(a,b) in product(pairs,repeat=2):
            joint=Counter((x[i],x[j],y[a],y[b]) for x,y in block)
            C.append(Q(256*sum(z*z for z in joint.values()),len(block)**2)-1)
        assert sum(C)/len(C)==Q(1,36)
        peak=max(peak,max(C))
    return dict(cells=len(table),maximum=str(peak),average='1/36',size=512)

def main():
    assert len(ones)==16 and all(z in words and tag(z)==0 for z in ones)
    results=dict(fourier=verify_fourier(),both_cells=[verify_cell(x)for x in [0,1]],
                 independent_two=verify_two())
    p=Path(__file__).resolve().parents[1]/'results'/'onebit.json'
    p.write_text(json.dumps(results,indent=2)+'\n',encoding='utf8')
    print(results)
if __name__=='__main__':main()
