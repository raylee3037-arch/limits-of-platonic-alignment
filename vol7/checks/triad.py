"""Two- versus three-table readability on frozen walking schedules.
A floating-point search only proposes candidates. Recheck the saved
certificates with --verify (NumPy and Python integer arithmetic).
"""
from pathlib import Path
import csv,json,math,sys,argparse,time,itertools
import numpy as np
ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/'experiments'))
import replay
if not __debug__:raise RuntimeError('Use Python without -O')
NAMES=('open_loop','one_bit','fixed_sealed','fixed_visible')
EDGES=replay.PAIRS
SCALE=10**7
SEED=132007
DEST=ROOT/'results'/'triad.json'

def labels(d,laws):
    out=[]
    for (u,z,_),t in zip([replay.coding(d,sl) for sl in replay.SL],laws):
        a=np.take_along_axis(z,np.array(t["times"])[u,...,None],2)[...,0]
        out.append(a+6*np.array(t['tag'])[u])
    return out

def groups(d,keep,within):
    w=np.tile(np.array([1,2,2,2,2,1]),int(keep.sum()))
    if not within:return [np.arange(len(w))],w
    v=np.stack([np.repeat(d[t][keep],6) for t in ['person','kind']]+[
        np.tile(np.arange(6),keep.sum())],axis=1)
    key,lab=np.unique(v,axis=0,return_inverse=True)
    return [np.flatnonzero(lab==k) for k in range(len(key))],w

def gram(d,rows,keep,within):
    # Sum of squared contrasts after projection off cell fixed effects.
    gs,wt=groups(d,keep,within)
    take=[r[keep].reshape(-1) for r in rows]
    dims=[int(r.max())+1 for r in take]
    w=[np.eye(n,dtype=np.int64)[r] for n,r in zip(dims,take)]
    X=np.hstack(w)
    starts=np.cumsum([0]+dims)
    denom=math.lcm(*(int(wt[g].sum()) for g in gs))
    A=(X.T*wt)@X
    A=A.astype(object)*denom
    for g in gs:
        n=X[g].T@wt[g]
        A-=np.outer(n,n).astype(object)*(denom//int(wt[g].sum()))
    assert np.array_equal(A,A.T) and np.all(A.sum(1)==0)
    active=[];cols=[];comps=[]
    for i,n in enumerate(dims):
        B=A[starts[i]:starts[i+1],starts[i]:starts[i+1]]
        # G_ii is a graph Laplacian. Drop a reference in every component;
        # isolated vertices have zero conditional variation.
        pending=set(range(n));ax=[];count=0
        while pending:
            root=min(pending);pending.remove(root);stack=[root];component=[root]
            while stack:
                a=stack.pop()
                js=[x for x in pending if B[a,x]<0]
                stack.extend(js);component.extend(js);pending.difference_update(js)
            if len(component)>1:count+=1
            ax.extend(sorted(component)[1:])
        active.append(ax);comps.append(count)
        cols.append(np.array(ax)+int(starts[i]))
    C=[[A[np.ix_(a,b)] for b in cols] for a in cols]
    return C,dict(rows=active,denominator=str(denom),effective=[len(k) for k in active],
             cells=len(gs),components=comps)

def whiten(G):
    D=max(int(B.max()) for row in G for B in row)
    data=[[np.asarray(a,dtype=float)/D for a in row] for row in G]
    L=[np.linalg.inv(np.linalg.cholesky(data[i][i])) for i in range(3)]
    T=[L[i]@data[i][j]@L[j].T for i,j in EDGES]
    for k in range(3):
        np.testing.assert_allclose(L[k]@data[k][k]@L[k].T,np.eye(len(L[k])),atol=1.e-11)
    return T,L

def sizes(L):
    s=np.cumsum([0]+[len(l) for l in L])
    return list(zip(s[:-1],s[1:]))

def split(x,L):return [x[a:b] for a,b in sizes(L)]

def together(T,L,weights,offsets):
    A=[[np.zeros((len(x),len(y))) for y in L] for x in L]
    for i,v in enumerate(offsets):A[i][i]-=v*np.eye(len(L[i]))
    for k,(i,j) in enumerate(EDGES):
        A[i][j]=weights[k]*T[k]/2
        A[j][i]=A[i][j].T
    return np.block(A)

def dual(T,L):
    from scipy.optimize import minimize
    # Sum of offsets is zero. For unit vectors, 3 times the leading
    # eigenvalue majorizes any weighted average of the correlations.
    def parts(t):
        return t[:3],[t[3],t[4],-t[3]-t[4]]
    x=np.array([1/3]*3+[0.]*2)
    for tau in [.004,.0001,.000001,1.e-8,1.e-11]:
        def obj(t):
            v,U=np.linalg.eigh(together(T,L,*parts(t)))
            a=np.exp((v-v[-1])/tau)
            b=a/a.sum()
            q=split(U,L)
            z=[np.sum((u*u)@b) for u in q]
            grad=np.array([np.sum((q[i]*(T[k]@q[j]))@b) for k,(i,j) in enumerate(EDGES)]+[
                          z[2]-z[0],z[2]-z[1]])
            return 3*(v[-1]+tau*np.log(a.sum())),3*grad
        result=minimize(obj,x,jac=True,method='SLSQP',
            bounds=[(0.,1.)]*3+[(-1.,1.)]*2,
            constraints={'type':'eq','fun':lambda t:t[:3].sum()-1,
                         'jac':lambda t:np.array([1.,1.,1.,0.,0.])},
            options=dict(maxiter=450,ftol=1.e-13))
        x=result.x
    w=np.maximum(x[:3],0)
    w=np.rint(w/w.sum()*SCALE).astype(np.int64)
    w[w.argmax()]+=SCALE-w.sum()
    off=parts(x)[1]
    eig,V=np.linalg.eigh(together(T,L,w/SCALE,off))
    # Moving slightly upward makes a strict rational certificate.
    diag=np.ceil((np.array(off)+eig[-1])*SCALE+1.).astype(np.int64)
    return w.tolist(),diag.tolist(),V[:,-4:],eig[-4:].tolist()

def primal(T,L,V):
    from scipy.optimize import minimize
    K=sum(map(len,L))
    def vals(x):
        q=split(x,L)
        return np.array([q[i]@T[n]@q[j] for n,(i,j) in enumerate(EDGES)])
    def unit(x):return np.concatenate([u/np.linalg.norm(u) for u in split(x,L)])
    def c1(x):return np.array([a@a-1 for a in split(x,L)])
    def j1(x):
        J=np.zeros((3,K+1))
        for i,(a,b) in enumerate(sizes(L)):J[i,a:b]=2*x[a:b]
        return J
    def j2(x):
        J=np.zeros((3,K+1));J[:,-1]=-1.
        q=split(x,L);sz=sizes(L)
        for n,(i,j) in enumerate(EDGES):
            J[n,slice(*sz[i])]=T[n]@q[j]
            J[n,slice(*sz[j])]=T[n].T@q[i]
        return J
    cons=[dict(type='eq',fun=c1,jac=j1),dict(type='ineq',fun=lambda x:vals(x)-x[-1],jac=j2)]
    rng=np.random.default_rng(SEED)
    best=-10.
    starts=[V[:,-1]]+[V@rng.normal(size=V.shape[1]) for _ in range(5)]
    for init in starts:
        if min(np.linalg.norm(z) for z in split(init,L))<1.e-12:init=init+1.e-6*rng.normal(size=K)
        first=unit(init)
        ans=minimize(lambda x:-x[-1],np.r_[first,min(vals(first))],
                jac=lambda x:np.r_[np.zeros(K),-1.],method='SLSQP',constraints=cons,
                options=dict(maxiter=300,ftol=1.e-12))
        q=unit(ans.x);v=min(vals(q))
        if v>best:best=v;frame=q
    return split(frame,L)

def ints(Q,L):
    out=[]
    for q,B in zip(Q,L):
        x=B.T@q
        out.append(np.rint(x*10**9/np.max(abs(x))).astype(np.int64).tolist())
    return out

def lower(G,i,j,x,y):
    f=np.array(x,dtype=object);g=np.array(y,dtype=object)
    u=int(f@G[i][i]@f);v=int(g@G[j][j]@g);a=int(f@G[i][j]@g)
    assert min(u,v)>0 and a>0
    return math.isqrt((a*SCALE)**2//(u*v))

def minors(A):
    assert np.array_equal(A,A.T)
    W=A.copy()
    last=1;pos=[]
    for k in range(len(W)):
        d=int(W[k,k])
        assert d>0,(k,d)
        pos.append(d.bit_length())
        if k+1<len(W):
            sub=d*W[k+1:,k+1:]-np.outer(W[k+1:,k],W[k,k+1:])
            # Exact division follows from the fraction-free identity.
            assert (sub%last==0).all()
            W[k+1:,k+1:]=sub//last
        last=d
    return pos

def certify(G,r):
    w,d=r['weights'],r['diagonal']
    assert sum(w)==SCALE and min(w)>=0 and all(type(a) is int for a in w+d)
    A=[[2*d[i]*G[i][i] if i==j else -w[EDGES.index(tuple(sorted([i,j])))]*G[i][j]
        for j in range(3)] for i in range(3)]
    bits=minors(np.block(A))
    pair=[lower(G,i,j,*r['two'][k]) for k,(i,j) in enumerate(EDGES)]
    r3=[lower(G,i,j,r['three'][i],r['three'][j]) for i,j in EDGES]
    assert min(r3)<sum(d)
    return dict(upper=sum(d),three_lower=min(r3),pair_lower=pair,determinant_bits=bits,
         strict_margin=min(pair)-sum(d),three_width=sum(d)-min(r3))

def solve(G):
    T,L=whiten(G);w,d,V,v=dual(T,L)
    F=primal(T,L,V);s=[]
    for n,(i,j) in enumerate(EDGES):
        u,_,t=np.linalg.svd(T[n],full_matrices=False)
        s.append(ints([u[:,0],t[0]],[L[i],L[j]]))
    r=dict(weights=w,diagonal=d,three=ints(F,L),two=s,top_four=v)
    r['witness']=certify(G,r)
    return r

def transfer(d,rows,law,r):
    g=d['fit'];F=[]
    unseen=0
    for i in range(3):
        x=rows[i];v=np.zeros(int(x.max())+1)
        v[r['metadata']['rows'][i]]=np.array(r['three'][i])/10**9
        m=v[x[g]].mean(0)@replay.WT
        sd=np.sqrt(((v[x[g]]-m)**2).mean(0)@replay.WT)
        assert sd>0
        v=(v-m)/sd
        missing=law[i]['missing']
        unseen+=int(np.sum(np.isin(x[~g],missing)))
        v[[j for j in missing if j<len(v)]]=0
        F.append(v[x])
    F=np.stack(F)
    ret={s:replay.stats(F[:,mask]) for s,mask in [('fit',g),('held',~g)]}
    ret['unseen']=unseen
    ret['held_people']={str(p):replay.stats(F[:,d['person']==p]) for p in np.unique(d['person'][~g])}
    return ret

def main(verify):
    start=time.monotonic()
    d=replay.load()
    data=json.loads((ROOT/'results'/'replay.json').read_text(encoding='utf8'))['cases']
    output=dict(scale=SCALE,seed=SEED,results={},transfer={})
    if verify:
        prev=json.loads(DEST.read_text(encoding='utf8'))
        assert prev['scale']==SCALE
    for name in NAMES:
        law=data[name]['local_tables'];rows=labels(d,law)
        for tag,keep in [('fit',d['fit']),('held',~d['fit'])]:
            for within in [False,True]:
                key=name+'_'+tag+('_difference' if within else '_total')
                G,meta=gram(d,rows,keep,within)
                if verify:
                    r=prev['results'][key]
                    assert r['metadata']==meta and r['witness']==certify(G,r)
                else:
                    r=solve(G);r['metadata']=meta
                output['results'][key]=r
                t=r['witness'];pair=min(t['pair_lower'])/SCALE;up=t['upper']/SCALE
                print(round(time.monotonic()-start,1),key,round(pair,6),
                    round(t['three_lower']/SCALE,6),round(up,6),'gap',round(pair-up,6),flush=True)
        output['transfer'][name]=transfer(d,rows,law,output['results'][name+'_fit_total'])
    if verify:
        assert set(prev['results'])==set(output['results'])
        # Only transfer scores use floating point. Keep the integer
        # inequalities, support lists and witness checks above exact.
        def same_transfer(a,b):
            if isinstance(a,dict):
                assert a.keys()==b.keys()
                for k in a:same_transfer(a[k],b[k])
            elif isinstance(a,(float,list)):
                np.testing.assert_allclose(a,b,rtol=2e-10,atol=2e-10)
            else:assert a==b
        same_transfer(output['transfer'],prev['transfer'])
        print('16 empirical Gram tables and transfer summaries verified.')
    else:
        DEST.write_text(json.dumps(output,indent=2,allow_nan=False)+'\n',encoding='utf8')

if __name__=='__main__':
    ap=argparse.ArgumentParser()
    ap.add_argument('--verify',action='store_true')
    main(ap.parse_args().verify)
