"""Full finite population operators. No fitting, Monte Carlo or free per-context calibration."""
from collections import defaultdict
from itertools import permutations
from model import cyc, orient, np, save
from scipy.linalg import eigh, svdvals

H=np.array([[1,1,1],[1,-1,-1],[-1,1,-1],[-1,-1,1]],float)
p=1/64;t0=16*p*p
arcs=list(permutations(range(4),2))

def law(x,mode,erase):
    if mode=='word': q={x:1.}
    elif mode=='early':q={s:(1+s*orient(x))/2 for s in [-1,1]}
    elif mode=='blank':q={None:1.}
    elif mode=='one':q={(k,x[k]):.25 for k in range(4)}
    elif mode=='coarse':q={(k,x[k]//2):.25 for k in range(4)}
    else:raise ValueError(mode)
    q={a:f*(1-erase) for a,f in q.items() if f>0}
    if erase:q[None]=erase
    return q

def solve(mode,erase,rate=p,reg=None):
    p=rate;t0=16*p*p
    mass=defaultdict(float);rev=defaultdict(float);same=defaultdict(float)
    for x in cyc:
        channel=law(x,mode,erase)
        for i,j in arcs:
            for a,c in channel.items():
                k=(i,j,a,x[i]);u=c/(64*12)
                mass[k]+=u
                rev[k,(j,i,a,x[j])]+=u
                for b,d in channel.items():same[k,(i,j,b,x[i])]+=u*d
    ks=list(mass);idx={k:i for i,k in enumerate(ks)}
    mu=np.array(list(mass.values()));N=len(ks)
    col=lambda j: np.array([k[j] for k in ks])
    i,j,z=col(0),col(1),col(3)
    rows=lambda c,d:c[:,None]==d[None,:]
    P=(rows(i,i)&rows(z,z))*(16*mu)
    J=(rows(i,j)&rows(j,i)&rows(z,z))*(48*mu)
    C=np.eye(N)-rows(i,i)*(4*mu)
    W=np.zeros_like(P);dep=np.zeros_like(P)
    for src,dest in [(rev,W),(same,dep)]:
        for (a,b),w in src.items():dest[idx[a],idx[b]]=w/mass[a]
    T=(1-p-t0)*P+t0*J+p*W
    Q=mu**.5
    sym=lambda M:Q[:,None]*M/Q[None,:]
    assert np.max(abs(T.sum(1)-1))<1e-12
    S=sym(T);K=sym(C)
    assert np.max(abs(S-S.T))<1e-12 and np.max(abs(K-K.T))<1e-12
    xi=mu@((W@H[z])**2).sum(axis=1)
    corr=K@S@K; energy=K@S@S@K
    spec,V=eigh(corr,subset_by_index=[N-4,N-1],driver='evr')
    square,U=eigh(energy,subset_by_index=[N-4,N-1],driver='evr')
    end=V[:,-3:]; F=end/Q[:,None]
    assert min(np.diff(spec)[0],np.diff(square)[0])>1e-5
    subspace=float(np.linalg.norm(U[:,-3:]-end@(end.T@U[:,-3:])))
    assert subspace<1e-9 and np.max(abs(T@F-F*spec[-3:]))<1e-9
    for a in range(4):
        w=4*mu*(i==a)
        assert np.max(abs(w@F))<1e-10 and np.max(abs((F.T*w)@F-np.eye(3)))<1e-10
    def dist(Y):
        # Full-row Procrustes. Return residual vectors to avoid cancellation in a perfect match.
        L,_,R=np.linalg.svd((Y.T*mu)@F)
        d=Y@L@R-F
        return np.sqrt(mu@(d*d).sum(1))
    D=dist(H[z])
    split_res=F-(rows(4*i+j,4*i+j)&rows(z,z))@(48*mu[:,None]*F)
    s=np.sqrt(mu@(split_res**2).sum(1))
    assert s+1e-11>=.395*p*np.sqrt(xi) and D<=np.sqrt(xi)/3+1e-10
    cross=(F.T*mu)@(dep@F)
    pair_sq=max(0.,6.-2*svdvals(cross).sum())
    assert pair_sq+1e-12>=erase*2*(.395*p)**2*xi
    if mode=='early' or mode=='blank':assert D<1e-10 and pair_sq<1e-12
    if mode=='word':
        from scipy.optimize import brentq
        q=1-erase
        lam=brentq(lambda z:(z-1+p)*(z*z-p*p)-(1-p)*q*p*p,1-p,1,xtol=1e-15)
        a=p*lam/(lam*lam-p*p); b=p*p/(lam*lam-p*p); norm=1+2*q*b+q*(a*a+b*b)
        d2=6*(1-(1+q*b)/np.sqrt(norm))
        disagreement=6*q*erase*(a*a+b*b)/norm
        assert abs(xi-3*q)<1e-11 and abs(D*D-d2)<1e-12 and abs(pair_sq-disagreement)<1e-12
        assert np.max(abs(spec[-3:]-lam))<1e-12
    if reg is not None:reg[mode,erase,p]=(F,mu,xi,idx)
    return {'mode':mode,'mask_probability':erase,'states':N,'Xi':round(float(xi),12),
       'physical_rms':round(float(D),12),'within_event_rms':round(float(s),12),
       'paired_rms':round(float(np.sqrt(pair_sq)),12) if pair_sq>1e-12 else 0.,
       'paired_squared_unrounded':float(pair_sq),'gap_identity':float(spec[1]-spec[0]),
       'gap_energy':float(square[1]-square[0]),'plane_residual':subspace}

def unequal_views():
    # One receiver sees one index and the full value, the other only its high bit.
    # Hold the marginal training law fixed. The two physical indices either
    # coincide, are always different, or are independently drawn.
    rec={}; q=p/2
    one=solve('one',0,p,rec)
    bit=solve('coarse',0,q,rec)
    F,mu,x,ix=rec['one',0,p]; G,nu,y,iy=rec['coarse',0,q]
    assert abs(x-.75)<1e-11 and abs(y-.25)<1e-11
    ans=[]
    for relation in ['shared_index','distinct_indices','independent_indices']:
        pairs=[(k,l) for k in range(4) for l in range(4)
               if (relation=='independent_indices' or (k==l)==(relation=='shared_index'))]
        m=np.zeros((len(mu),len(nu)))
        for w in cyc:
            for i,j in arcs:
                for k,l in pairs:
                    m[ix[i,j,(k,w[k]),w[i]],iy[i,j,(l,w[l]//2),w[i]]]+=1.
        m/=m.sum()
        assert np.allclose(m.sum(axis=0),nu,atol=1e-12,rtol=0)
        assert np.allclose(m.sum(axis=1),mu,atol=1e-12,rtol=0)
        err=float(np.sqrt(max(0.,6.-2*svdvals(F.T@m@G).sum())))
        floors=[min(p,q)/(400*max(p,q))*max(0.,abs(p-q)-k*max(p,q)**2)*max(x,y)
                for k in [0,7,20]]
        assert 0<floors[2]<=floors[1]<=floors[0]<=err<=(np.sqrt(x)+np.sqrt(y))/3
        ans.append({'coupling':relation,'distance':err,'bounds_0_7_20':floors})
    assert ans[0]['distance']<ans[2]['distance']<ans[1]['distance']
    return {'full_coordinate':one,'high_bit':bit,'pair_distances':ans,'p':p,'q':q}

def extra_leak():
    # Same public coordinate permissions at each release. Test the composition explicitly.
    def dev(token):
        val=0
        for i,j in arcs:
            d=defaultdict(lambda:np.zeros(4))
            for x in cyc:d[(token(x),x[i])][x[j]]+=1
            for a in d.values():val+=(4*(a@a)/a.sum()-a.sum())/64/12
        return float(val)
    L=lambda x: (2*x[1]+x[2]-x[3])%4
    a=lambda x:L(x)//2
    b=lambda x:((L(x)+1)%4)//2
    vals=[dev(a),dev(b),dev(lambda x:(a(x),b(x))),dev(lambda x:x[1])]
    assert vals[:2]==[0.,0.] and min(vals[2:])>0
    return vals

def run():
    records={}
    cases=[solve(a,b,reg=records) for a,b in [('blank',0),('early',0),('word',0),('word',.25),('early',.25)]]
    comparisons=[]
    for q in [1/128,63/4096, (1-2**-12)/64]:
        for mode,mask in [('early',0),('word',0),('word',.25)]:
            solve(mode,mask,rate=q,reg=records)
            f,m,xi,_=records[mode,mask,p]; g,m2,_,_=records[mode,mask,q]
            assert np.array_equal(m,m2)
            L,_,R=np.linalg.svd((f.T*m)@g)
            e=float(np.sqrt(m@((f@L@R-g)**2).sum(1)))
            floor=float(abs(p-q)*np.sqrt(xi)/24)
            assert floor-1e-10<=e<=2*np.sqrt(xi)/3+1e-10
            phi=lambda t:np.arctan(2*t/(1-t))/2
            predicted=float(2*np.sqrt(3)*abs(np.sin((phi(p)-phi(q))/2))) if mode=='word' and not mask else None
            if predicted is not None:assert abs(predicted-e)<1e-10
            comparisons.append({'p':p,'q':q,'mode':mode,'mask':mask,'alignment':e,'floor':floor,'closed_form':predicted})
    vals=extra_leak()
    save('population',{'p':p,'cases':cases,'rate_comparisons':comparisons,'unequal':unequal_views(),'individual_joint_and_raw_Xi':vals})
    for c in cases:print(c['mode'],c['mask_probability'],'Xi',c['Xi'],'anchor',c['physical_rms'],'relative',c['paired_rms'])
    print('Xi for two single bits, both bits and one raw coordinate',vals)

if __name__=='__main__':run()
