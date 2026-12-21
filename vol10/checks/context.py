"""When the relation is chosen after writing. All word probabilities in the
explicit policies are rational. The separate mixed-integer optimization uses
only truth constraints, conditional pair tables and a root support limit.
"""
from fractions import Fraction as Q
from itertools import product
from collections import Counter
from math import fsum
from model import cyc, np, flat, orient, entropy, view, edges, spl, split, save

def shift(x):
    return tuple((v+d)%4 for v,d in zip(x,[1,1,-1,-1]))
def task(j,x):
    return orient(shift(x) if j else x)
def basis(x):
    a,b,c=x[1:]
    return tuple(f[l%4] for l in [2*a+b-c,2*b+c-a,2*c+a-b]
            for f in [(1,0,-1,0),(0,1,0,-1)])
B=tuple(basis(x) for x in cyc)
G=tuple(tuple(task(j,x) for x in cyc) for j in range(2))
profiles={(j,s):tuple(Q(1+s*t,64) for t in g) for j,g in enumerate(G) for s in [-1,1]}
uniform=tuple(Q(1,64) for _ in cyc)

def coefficients(v):
    return tuple(2*sum(p*b[k] for p,b in zip(v,B)) for k in range(6))
def posterior(u):
    return tuple((1+sum(x*y for x,y in zip(u,b)))/Q(64) for b in B)
def max_mass(v,j):
    """Capacity of a visible early action while preserving all six pair tables."""
    cap=lambda s:min(w for w,g in zip(v,G[j]) if g==s)*(64 if s==0 else 32)
    plus,minus,ties=map(cap,(1,-1,0))
    return min(Q(1),plus+minus,ties),plus,minus

def branches(v,j,alpha):
    """Minimize residual entropy after further public refinement. Uses the
    median of six scalar breakpoints. Never counts this as a refund at writing.
    """
    assert all(p>=0 for p in v) and sum(v)==1 and j in (0,1)
    u=coefficients(v)
    assert posterior(u)==tuple(v)
    limit,p,m=max_mass(v,j)
    if not Q(0)<=alpha<=limit:raise ValueError('The requested early fraction is infeasible.')
    lower=max(-alpha,alpha-2*m); upper=min(alpha,2*p-alpha)
    assert lower<=upper
    s=[-1 if j else 1,1,1]
    knots=sorted(-2*s[k]*u[2*k+1]+v0*2*abs(u[2*k]) for k in range(3) for v0 in (-1,1))
    d=min(upper,max(lower,knots[2]))
    pos=(alpha+d)/2;neg=alpha-pos
    w=tuple(r-pos*x-neg*y for r,x,y in zip(v,profiles[j,1],profiles[j,-1]))
    assert min(w)>=0 and sum(w)==1-alpha
    rw=coefficients(w)
    assert all(w0==(1-alpha+sum(x*y for x,y in zip(rw,b)))/64 for w0,b in zip(w,B))
    M=sum(max(abs(a),abs(b)) for a,b in zip(rw[::2],rw[1::2]))
    locked=alpha+2*max(Q(0),M-(1-alpha))
    assert 0<=locked<=1
    return pos,neg,w,locked

def independent_budget(b):
    from scipy.optimize import Bounds, LinearConstraint, milp
    from scipy.sparse import csr_matrix
    # Each block is a joint measure of the word and one particular action
    # conditional on the question. The first and second questions share v.
    # A rank check on the raw pair equations allows grouping equal root entries.
    # Compute the classes from the nullspace, without assuming the contrast basis.
    from scipy.linalg import null_space
    M=np.array([[16*int(view(x,e)==vals)-1 for x in cyc] for e in edges for vals in product(range(4),repeat=2)])
    V=null_space(M)
    assert V.shape==(64,7)
    groups={}
    for i,row in enumerate(V):groups.setdefault(tuple(np.round(row,9)),[]).append(i)
    assert len(groups)==32 and all(len(ids)==2 for ids in groups.values())
    n=384+len(groups)
    ub=np.ones(n)
    obj=np.zeros(n);data=[];low=[];high=[]
    def row(d,lo,hi):
        data.append(d);low.append(lo);high.append(hi)
    for j in range(2):
        for k,s in enumerate((-1,0,1)):
            ix=(3*j+k)*64
            if s:
                obj[ix:ix+64]=-.5
                ub[ix:ix+64]=[int(g!=-s)/16 for g in G[j]]
            for e in edges:
                for vals in product(range(4),repeat=2):
                    z=np.zeros(n)
                    z[ix:ix+64]=[16*int(view(x,e)==vals)-1 for x in cyc]
                    row(z,0.,0.)
    z=np.zeros(n);z[:3*64]=1;row(z,1.,1.)
    for i in range(64):
        z=np.zeros(n);z[i:3*64:64]=1;z[3*64+i:6*64:64]=-1
        row(z,0.,0.)
    for j,(i,k) in enumerate(groups.values()):
        assert np.max(abs(V[i]-V[k]))<1e-11
        z=np.zeros(n);z[i:3*64:64]=16;z[6*64+j]=-1
        row(z,-np.inf,0.)
    z=np.zeros(n);z[-32:]=2;row(z,0.,b)
    x=milp(obj,integrality=np.r_[np.zeros(384),np.ones(32)],
           bounds=Bounds(np.zeros(n),ub),
           constraints=LinearConstraint(csr_matrix(np.array(data)),low,high),
           options={'mip_rel_gap':0,'time_limit':25})
    if x.status==2:return None
    assert x.success and x.mip_gap<1e-8,(b,x.message)
    return -x.fun

def independent_residual(v,j,quota,vertices):
    # Linear program over every allowed posterior. The desired quota is exact.
    from scipy.optimize import linprog
    k=vertices+[profiles[j,1],profiles[j,-1]]
    obj=[1 if sum(p>0 for p in w)==52 else 0 for w in k]
    A=np.vstack([np.array(k,float).T,[0.]*len(vertices)+[1.,1.]])
    opt=linprog(obj,A_eq=A,b_eq=np.r_[np.array(v,float),float(quota)],method='highs')
    assert opt.success,opt.message
    return opt.fun

def all_vertices():
    vs=[]
    for j in range(3):
        for a,b in product([-1,1],repeat=2):
            u=[Q(0)]*6
            u[2*j]=a;u[2*j+1]=b
            vs.append(posterior(u))
    for pat in product(range(2),repeat=3):
        if sum(pat)%2==0:continue
        for signs in product([-1,1],repeat=3):
            u=[Q(0)]*6
            for k in range(3):u[2*k+pat[k]]=Q(signs[k],2)
            vs.append(posterior(u))
    assert len(set(vs))==44
    return vs

def special():
    return posterior([-Q(1,3),0,0,-Q(1,3),0,-Q(1,3)])

def demo(v,j):
    rate,_,_=max_mass(v,j)
    p,m,w,c=branches(v,j,rate)
    return {'max_early':str(rate),'plus':str(p),'minus':str(m),
            'wait':str(sum(w)),'min_remaining_entropy':str(5+Q(5,8)*c)}

def policy_check():
    from policy import late,late_cells
    total=0
    for b,rate in [(32,Q(0)),(52,Q(1,2)),(62,Q(2,3)),(64,Q(1))]:
        cells=late_cells(b)
        routed=Counter()
        for x in cyc:
            initial=None
            for j in (0,1):
                reply=late(b,j,x)
                assert Q(reply['mean_early_before_question'])==rate
                assert reply['private_states']==b
                v=tuple(Q(d['write_probability_given_word']) for d in reply['cells'])
                assert sum(v)==1 and (initial is None or initial==v)
                initial=v
                for k,mass in enumerate(v):
                    if not mass:continue
                    d=reply['cells'][k]
                    xs=[w for w,p in zip(cyc,cells[k]) if p]
                    assert xs[d['private_ordinal']]==x
                    for a,px in d['action_given_stored_word'].items():
                        routed[j,k,a,x]+=mass*Q(px)/64
                total+=1
        rho=Q(0)
        for j,k,a in product(range(2),range(len(cells)),['positive','negative','wait']):
            ps=[routed[j,k,a,x] for x in cyc]
            if sum(ps):
                assert flat(cyc,ps)
                if a!='wait':rho+=sum(ps)/2
        assert rho==rate
    return total

def run():
    assert policy_check()==512
    assert set(shift(x) for x in cyc)==set(cyc)
    assert tuple(g+b[1] for g,b in zip(G[0],B))==G[1]
    assert sum(g*h for g,h in zip(*G))==8
    assert all(task(1,x) in [0,1 if split(x)==2 else -1] for x in spl)
    assert all(task(0,x) in [0,-1 if split(x)==0 else 1] for x in spl)
    assert all(max_mass(profiles[i,s],j)[0]==int(i==j) for i in [0,1] for j in [0,1] for s in [-1,1])
    verts=all_vertices()
    probes={'32':verts[0],'52':profiles[0,1],'62':special(),'64':uniform}
    assert Counter(probes['62'])=={Q(0):2,Q(1,96):30,Q(1,48):30,Q(1,32):2}
    cases={}
    for (name,v),target in zip(probes.items(),[Q(0),Q(1,2),Q(2,3),Q(1)],strict=True):
        assert sum(p>0 for p in v)==int(name) and flat(cyc,v)
        neg=tuple(Q(1,32)-p for p in v)
        assert flat(cyc,neg) and sorted(v)==sorted(neg)
        for r in [v,neg]:
            assert sum(max_mass(r,j)[0] for j in range(2))/2==target
            for j in range(2):
                a,b,w,_=branches(r,j,max_mass(r,j)[0])
                assert flat(cyc,w)
        cases[name]={'mass_histogram':{str(t):v.count(t) for t in sorted(set(v))},
                     'mean_early':str(target),'first':demo(v,0),'second':demo(v,1)}
    def mix(v,w,p):
        return tuple(p*t+(1-p)*s for t,s in zip(v,w))
    # Check exact coefficients, the sharp entropy inequality, and the optimizer
    # against all 44 unsymmetrized columns of the independent LP.
    tests=0;err=0.
    candidates=verts+[uniform,special()]
    for i,v in enumerate(verts):
        candidates.append(mix(v,uniform,Q((i%4)+1,6)))
        candidates.append(mix(special(),mix(v,profiles[i%2,1],Q(1,3)),Q(2,5)))
    for v in candidates:
        rates=[max_mass(v,j)[0] for j in range(2)]
        m=1-sum(rates)/2
        z=coefficients(v)
        assert max(map(abs,z))<=m and sum(map(abs,z))<=2
        assert 6-entropy(v)<=float(sum(t*t for t in z)/2)+1e-12<=float(m)+2e-12
        for j,r in enumerate(rates):
            for quota in sorted({Q(0),r,Q(2,3)*r}):
                p,n,w,price=branches(v,j,quota)
                assert p+n==quota
                diff=abs(independent_residual(v,j,quota,verts)-float(price))
                err=max(err,diff);tests+=1
                assert diff<1e-9
    expected={31:None,32:0,51:0,52:.5,61:.5,62:2/3,63:2/3,64:1.}
    grid={}
    for b,target in expected.items():
        val=independent_budget(b)
        if target is None:assert val is None
        else:assert val is not None and abs(val-target)<1e-8,(b,val,target)
        grid[str(b)]=val
    print('Two possible relations:',tests,'LP comparisons. Mixed-integer results',grid)
    save('context',dict(constructive=cases,peak_optimization=grid,
        comparisons=tests,posteriors=len(candidates),max_price_error=err))

if __name__=='__main__':run()
