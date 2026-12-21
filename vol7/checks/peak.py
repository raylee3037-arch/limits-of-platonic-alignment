"""Full trajectory enumeration for the minimum peak-capacity switch.
No factorization of the posterior law across successive switching decisions.
"""
from pathlib import Path
from collections import defaultdict,Counter
from itertools import product,combinations
from math import log2
from fractions import Fraction as F
import numpy as np,json
from ledger import matching
if not __debug__:raise RuntimeError('Do not disable assertions.')
ROOT=Path(__file__).resolve().parents[1]

def catalog():
    table=[]
    for x in range(60):
        i,u=divmod(x,6)
        B=matching(u,i,6,True);z=B.index(u)
        table.append((i,B,z,i//5,u))
    return table

def histories(kind,d,audit):
    rows=catalog()
    # Each public label includes the accumulated high and the matching.
    # Integer label 6*i+2*b+c uses a local pair number b in [0,3).
    ranks=[sorted({B for a,B,*_ in rows if a==i}) for i in range(10)]
    labels=[i*6+ranks[i].index(B)*2 for i,B,*_ in rows]
    traj=defaultdict(list)
    steps=[{} for _ in range(d)]
    for arrivals in product(range(60),repeat=d):
        x=0;h=0;t=0;seq=[]
        for raw in arrivals:
            x=(x+raw)%60
            i,B,z,v,u=rows[x]
            seq.append((x,z,v))
            h=h*6+u;t=t*2+z
        for c0,w in ([(0,3)] if seq[0][2]==0 else [(0,1),(1,2)]):
            c=c0;addr=0
            for j,(x,z,v) in enumerate(seq):
                if j:
                    if kind=='off':c=0
                    elif kind=='on':c=z^seq[j-1][1]^v
                    elif c:c=0
                    else:c=z^seq[j-1][1]^(v if kind=='masked' else 0)
                E=labels[x]+c
                assert steps[j].setdefault((E,z),x)==x
                addr=60*addr+E
            traj[addr].append((h,t,w))
    # Every stored state decodes the true accumulated address.
    # The last fresh suffix ranges over all 60 values.
    for dec in steps:
        for x in dec.values():
            i,u=divmod(x,6)
            for y in range(60):
                assert (x+y)%60//6==(i+y//6+(u+y%6)//6)%10
    D=6**d
    matrix=np.zeros((D,D),dtype=np.int64)
    counts=Counter();breaks=Counter();switch=Counter()
    for group in traj.values():
        n=len(group)
        assert n in (2,4,8) and len(set(z for _,z,_ in group))==n
        assert len({h for h,_,_ in group})==n
        w=group[0][2]
        assert all(w==p for _,_,p in group)
        counts[n]+=w*n
        parity={((t>>(d-1))^(t>>(d-2)))&1 for _,t,_ in group}
        breaks[len(parity)]+=w*n
        if d==2 and len(parity)==2:
            C=tuple(sorted({h%6 for h,_,_ in group}))
            assert len(C)==2
            switch[C]+=n*w
        for x,_,_ in group:
            for y,_,_ in group:matrix[x,y]+=w*(8//n)
    weight=3*60**d
    assert sum(counts.values())==weight and int(matrix.sum())==8*weight
    den=8*weight//D
    assert np.ptp(matrix.sum(1))==0
    K=matrix/den
    lead=float(np.linalg.eigvalsh(K-1/D)[-1])
    bill=sum(v*log2(k) for k,v in counts.items())/weight
    out=dict(d=d,mode=kind,paid=[len(q) for q in steps],reachable_logs=len(traj),
             hidden=bill,lambda_top=lead,posterior_masses=dict(counts))
    if kind=='masked':
        assert out['paid']==[90]+[120]*(d-1)
        assert abs(bill-(1+(d-1)/3))<1.e-12 and abs(lead-.4)<1.e-12
        if d==2:
            assert len(switch)==15 and set(switch.values())=={weight//45}
            assert np.array_equal(60*matrix,den*(np.eye(D,dtype=np.int64)*24+1))
        if d==3:
            # Check all interactions using product contrasts for arbitrary
            # locations. Compare direct counts with the switching calculation.
            B=np.eye(6)-1/6;const=np.ones((6,6))/6
            out['powers']=[]
            expect=np.zeros_like(K)
            for bits in product((0,1),repeat=d):
                act=[i for i,b in enumerate(bits) if b]
                Z=np.ones((1,1))
                for b in bits:Z=np.kron(Z,B if b else const)
                def block(w):return .5*(1+(-.2)**w)
                val=0.
                # two active links, just the first or just the second
                for cuts in ([0,0],[0,1],[1,0]):
                    g=Counter(sum(cuts[:j]) for j in act)
                    val+=float(np.prod([block(k) for k in g.values()]))/3
                expect+=val*Z
                out['powers'].append([bits,val])
            np.testing.assert_allclose(K,expect,atol=1.e-13)
    if d==3 and kind in ('bare','masked'):
        # Integral comparison of the two independent posterior draws on
        # every proper set of cumulative digits. Mixed contrasts are separate.
        xyz=np.array(list(product(range(6),repeat=3)))
        masks=[]
        for subset in list(combinations(range(3),2))+[(0,),(1,),(2,)]:
            m=6**len(subset)
            idx=xyz[:,subset]@(6**np.arange(len(subset)-1,-1,-1))
            A=np.eye(m,dtype=np.int64)[idx]
            num=A.T@matrix@A
            assert np.array_equal(num,audit.setdefault(subset,num))
            masks.append(''.join(str(x+1) for x in subset))
        x,y,z=(5-2*xyz).T
        f,g=y*z,x*z
        norm=(f@f)*den
        assert norm==g@g*den and f@g==0
        cf=F(int(f@matrix@f),int(norm))
        cg=F(int(g@matrix@g),int(norm))
        cross=F(int(g@matrix@f),int(norm))
        assert (cf,cg)==(F(2,5),F(7,25))
        assert cross==(0 if kind=='masked' else F(7,75))
        val=F(int((2*f+g)@matrix@(2*f+g)),int(5*norm))
        if kind=='bare':assert val==F(169,375)>F(4,9)
        out.update(coordinates=masks,rayleigh=[str(x) for x in [cf,cg,cross,val]],
                   denominator=den,integer_K=matrix.tolist())
    if kind=='on':assert abs(lead-.52)<1.e-12 and bill==1
    if kind=='off':assert abs(lead-.4)<1.e-12 and bill==d
    return out

def main():
    series=[];audit={}
    for d in (2,3):
        for kind in ('off','on','bare','masked'):
            out=histories(kind,d,audit);series.append(out)
            print(d,kind,out['paid'],out['hidden'],out['lambda_top'],flush=True)
    (ROOT/'results'/'peak.json').write_text(json.dumps(series,indent=2,allow_nan=False)+'\n',encoding='utf8')
if __name__=='__main__':main()
