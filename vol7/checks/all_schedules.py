"""Uniform certificate for any rule u -> {one of six times}, even if the
encoder gets u and the chosen time and can re-fit freely on the test split.
One weak edge suffices. Every matrix feasibility test below is over integers.
"""
import numpy as np, json
from archive_bound import ROOT,replay


def certify(A):
    # Select a floating-point basis; verify its integer congruence exactly.
    B=np.linalg.inv(np.linalg.cholesky(A.astype(float))).T
    R=np.rint(1e8*B/np.abs(B).sum(0).max()).astype(np.int64).astype(object)
    D=R.T@A.astype(object)@R
    z=int((2*np.diag(D)-np.abs(D).sum(1)).min())
    assert np.array_equal(A,A.T) and z>0
    return z


def joint(x,y):
    m=np.zeros((36,36),dtype=np.int64)
    for j,a in enumerate([1,2,2,2,2,1]):np.add.at(m,(x[:,j],y[:,j]),a)
    return m


def full(d,g):
    slots=[]
    for s in replay.SL[1:]:
        u,z,_=replay.coding(d,s)
        slots.append(6*u[g,:,None]+z[g])
    return [joint(slots[0][:,:,i],slots[1][:,:,j]) for i in range(6) for j in range(6)]


def block(m,u,v):
    # Marginals are global for the chosen times, not within-block conditionals.
    r=m.sum(1);c=m.sum(0);N=int(m.sum())
    a=np.flatnonzero((r>0)&(np.arange(36)//6==u))
    b=np.flatnonzero((c>0)&(np.arange(36)//6==v))
    W=(N*m-np.outer(r,c))[np.ix_(a,b)]
    t=W/(N*np.sqrt(np.outer(r[a],c[b])))
    return W,r[a],c[b],N,np.linalg.svd(t,compute_uv=False)[0]


def certify_all(d,g):
    laws=full(d,g)
    den=10000
    matrix=np.zeros((6,6),dtype=np.int64)
    ms=[]
    for u in range(6):
        for v in range(6):
            data=[block(m,u,v) for m in laws]
            top=int(np.ceil(max(row[-1] for row in data)*den+.1))
            matrix[u,v]=top
            for W,r,c,N,_ in data:
                A=np.block([[top*N*np.diag(r),den*W],[den*W.T,top*N*np.diag(c)]])
                ms.append(certify(A))
    z=np.linalg.svd(matrix/den,compute_uv=False)[0]
    upper=int(np.ceil(100*z+.1))
    b=upper*(den//100)*np.eye(6,dtype=np.int64)
    h=certify(np.block([[b,matrix],[matrix.T,b]]))
    return dict(blocks=matrix.tolist(),denominator=den,spectral_estimate=float(z),
                correlation_strict_upper=upper/100,white_mse_strict_lower=(200-2*upper)/100,
                certified_matrices=len(ms)+1,min_margin=str(min(ms)),final_margin=str(h))


if __name__=='__main__':
    d=replay.load()
    out={s:certify_all(d,g) for s,g in [('fit',d['fit']),('held',~d['fit'])]}
    (ROOT/'results'/'all_schedules.json').write_text(json.dumps(out,indent=2)+'\n',encoding='utf8')
    for s,z in out.items():print(s,z['certified_matrices'],z['correlation_strict_upper'],z['white_mse_strict_lower'])
