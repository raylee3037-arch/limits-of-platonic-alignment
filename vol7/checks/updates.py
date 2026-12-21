"""Power iteration on full disclosed phase tables. Operational thresholds."""
from pathlib import Path
from math import sqrt,log,ceil
import numpy as np,json
from disclosure import H,setup,ROOT
from rotation import register
if not __debug__:raise RuntimeError('Use Python without -O')

def boundary(a,e,B=1.):
    q=sqrt(4-2*e)
    lim=(1-q*q)/(sqrt(a)+q*sqrt(1+a-q*q))
    return max(1,ceil(log(B/lim)/(-log(a))))

def white(X,p):
    X=X-p@X
    r=np.sqrt(p[:,None])
    Q=np.linalg.qr(r*X,mode='reduced')[0]/r
    np.testing.assert_allclose(Q.T@(p[:,None]*Q),np.eye(2),atol=1e-13)
    return Q

def sweep(h,how):
    W,p,z,a,T=setup(how,h)
    frames=np.vstack([H*(1+x) for x in z])/sqrt(2)
    e_list=[1.60,1.75,1.875]
    t_list=[boundary(a,e) for e in e_list]
    seen={};err={}
    for t in range(1,max(t_list)+1):
        frames=white(T@frames,p)
        if t not in t_list and t+1 not in t_list:continue
        # Devices 0 and 1 both weaken their shared source. The third
        # starts at the target plane. Marginal normalization uses p.
        M=[np.sum(frames.reshape(len(z),6,2)*w[:,None,None],axis=0) for w in W]
        C=[M[0].T@M[0]/24,M[1].T@H/24,H.T@M[1]/24]
        stats,_=register(C)
        val=stats['calibrated']
        g=(1-sqrt(a)*a**t)/sqrt(1+a**(2*t))
        seen[t]=val
        err[t]=val-(2-.5*g*g)
        assert abs(err[t])<1e-10
    cases=[]
    for e,k in zip(e_list,t_list):
        assert seen[k]<=e and (k==1 or seen[k-1]>e)
        cases.append(dict(target=e,first=k,previous=seen.get(k-1) if k>1 else None,error=seen[k]))
    return dict(channel=how,h=h,alpha=a,cases=cases,residual=max(abs(v) for v in err.values()))

def main():
    runs=[sweep(2**(-n),s) for n in range(1,8) for s in ['erase','flip']]
    for r in runs:print(r['channel'],r['h'],[s['first'] for s in r['cases']])
    (ROOT/'results'/'updates.json').write_text(json.dumps(dict(B=1.,runs=runs),indent=2)+'\n',encoding='utf8')
if __name__=='__main__':main()
