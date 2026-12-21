"""Pre-specified comparisons of two public human judgment archives.
The sampling unit in the confirmatory test is one participant's entire vector.
"""
from itertools import combinations
from pathlib import Path
from xml.etree import ElementTree as ET
from zipfile import ZipFile
import csv,json
import numpy as np
from scipy.io import loadmat
from scipy.spatial.distance import squareform
from get_norms import ROOT,check
if not __debug__: raise RuntimeError("use python without -O")
SAVE=ROOT/'results'
N=60
PAIRS=np.array(list(combinations(range(N),2)))
# MATLAB find(tril(ones(60),-1)), reading by columns, same ordering as pdist.
index=squareform(np.arange(len(PAIRS)))
triples=np.array([(i,j,k) for i in range(N)for j,k in PAIRS if i!=j and i!=k])
a,b,c=triples.T
LEFT,RIGHT=index[a,b],index[a,c]
assert len(a)==102660 and np.all(LEFT!=RIGHT)

def read_actions():
    name='BehaviorBasedModels.mat'
    p=ROOT/'data'/name
    check(name,p.read_bytes())
    A=loadmat(p,simplify_cells=True)['BehaviorBasedModels']
    names=list(map(str,A['imageNames']))
    assert len(set(names))==len(names)==60
    X={}
    for k,n in [('Visual',19),('Movement',19),('Goal',20)]:
        u=A[k+'Similarity']
        x=u['SingleSubPairwiseSimilarities']
        assert x.shape==(1770,n) and np.isfinite(x).all() and np.min(x)>=0
        assert np.array_equal(x.mean(axis=1),u['GroupPairwiseSimilarities'])
        X[k]=x
    raw=np.concatenate(list(X.values()),axis=1)
    assert np.unique(raw.T,axis=0).shape==raw.T.shape
    return X,names

def read_pics():
    """Standard Excel OOXML columns. Never evaluate formulas or execute a macro."""
    name='Overall_Ratings.xlsx'
    p=ROOT/'data'/name
    check(name,p.read_bytes())
    out={}
    with ZipFile(p) as f:
        ss=[''.join(s.itertext())for s in ET.fromstring(f.read('xl/sharedStrings.xml'))]
        info=ET.fromstring(f.read('xl/workbook.xml'))
        rels={r.attrib['Id']:r.attrib['Target'] for r in ET.fromstring(f.read('xl/_rels/workbook.xml.rels'))}
        for sh in info.findall('.//{*}sheet'):
            rel=next(u for k,u in sh.attrib.items() if k.endswith('}id'))
            ent=rels[rel]
            assert ent.startswith('worksheets/sheet') and ent.endswith('.xml')
            rows=ET.fromstring(f.read('xl/'+ent)).find('{*}sheetData')
            title=sh.attrib['name']
            assert [ss[int(cell.findtext('{*}v'))]for cell in rows[0]][:4]==['index','left','right','mean']
            assert all(len(row)==14 and all(cell.attrib['r'][0]==l for cell,l in zip(row,'ABCDEFGHIJKLMN')) for row in rows)
            def number(z):
                if z.get('t')=='s':
                    assert ss[int(z.findtext('{*}v'))]=='NA'
                    return np.nan
                return float(z.findtext('{*}v'))
            vals=np.array([[number(z) for z in row[1:]]for row in rows[1:]])
            assert vals.shape==(1770,13)
            ordered=vals[np.lexsort((vals[:,1],vals[:,0]))]
            assert np.array_equal(ordered[:,:2],PAIRS),title
            x=ordered[:,3:]
            assert np.isin(x[np.isfinite(x)],[0,1,2,3,4]).all() and np.allclose(ordered[:,2],np.nanmean(x,axis=1),rtol=0,atol=1e-12)
            assert np.isfinite(x).sum(1).min()>=8
            k,t=title.split('_')
            out.setdefault(k,{})[t]=x
    assert len(out)==4 and all(set(b)=={'Visual','Semantic'} for b in out.values())
    return out

def signed(x):
    return x[RIGHT]-x[LEFT]

def select(x,y,num=512):
    """Orient with discovery columns only. Positive means left candidate closer."""
    u,v=signed(x),signed(y)
    def strength(r):
        xok,yok=(r*u>0).sum(1),(r*v<0).sum(1)
        return [np.minimum(xok,yok),xok+yok,np.minimum(r*u.mean(1),-r*v.mean(1))]
    p,n=strength(1),strength(-1)
    pos=np.ones(len(p[0]),bool)
    for left,right in reversed(list(zip(p,n))):
        pos=np.where(left==right,pos,left>right)
    scores=[np.where(pos,m,j) for m,j in zip(p,n)]
    ids=np.lexsort((np.arange(len(pos)),-scores[2],-scores[1],-scores[0]))[:num]
    return ids,np.where(pos[ids],1,-1),[s[ids] for s in scores]

def lower_bound(e,threshold=60):
    """Invert for the number of nonnulls. Sorted lower tail excludes h largest."""
    v=np.sort(e)
    test=np.cumsum(v)/np.arange(1,len(e)+1)
    assert np.all(np.diff(test)>=-1e-8)
    bound=int(np.sum(test>=threshold))
    return bound,float(test[-1]),float(test[len(e)-bound]) if bound else None

def validate(X,names):
    rng=np.random.default_rng(140014)
    perm={k:rng.permutation(x.shape[1])for k,x in X.items()}
    output={'discovery_columns_zero_based':{k:ix[:4].tolist()for k,ix in perm.items()}}
    with (SAVE/'votes.csv').open('w',newline='',encoding='utf8') as f:
        writer=csv.writer(f)
        writer.writerow('first second rank anchor0 closer_first0 closer_second0 min_discovery total_discovery val_first n_first val_second n_second e'.split())
        for a,b in combinations(X,2):
            ids,r,d=select(X[a][:,perm[a][:4]],X[b][:,perm[b][:4]])
            def held(k,direction):
                q=X[k][:,perm[k][4:]]
                margins=direction[:,None]*(q[RIGHT[ids]]-q[LEFT[ids]])
                s=(margins>0).sum(1);n=q.shape[1]
                return s,n,1.8**s*0.2**(n-s)
            s,n,e1=held(a,r)
            t,m,e2=held(b,-r)
            e=np.minimum(e1,e2)
            lb,mu,last=lower_bound(e)
            assert np.isclose(mu,e.mean()) and (lb==0 or last>=60)
            def triple(i):
                u,v,w=map(int,triples[ids[i]])
                return (u,v,w) if r[i]>0 else (u,w,v)
            for i in range(len(ids)):
                writer.writerow([a,b,i+1,*triple(i),d[0][i],d[1][i],s[i],n,t[i],m,e[i]])
            record=dict(selected=len(ids),mean_e=mu,lower_count=lb,last_rejected=last,
                        example_first=dict(items=[names[j] for j in triple(0)],vote=[int(s[0]),n,int(t[0]),m]),
                        sample_majorities=int(((s>n/2)&(t>m/2)).sum()))
            output[a+'-'+b]=record
            print(a,b,record,flush=True)
    return output

def compare(v,w):
    """Exact sign checks for integer data. Do not count one-sided ties as flips."""
    x,y=signed(v),signed(w)
    p=x*y
    return dict(reversals=int((p<0).sum()),ties=int((p==0).sum()),same=int((p>0).sum()))

def geometry(v,w):
    def standard(d):return (d-d.mean())/d.std()
    def eig(d):
        H=np.eye(N)-np.ones((N,N))/N
        z=-0.5*H@(squareform(d)**2)@H
        vals,basis=np.linalg.eigh((z+z.T)/2)
        return vals[::-1],basis[:,::-1]
    def proj_err(s):
        return dict(cosines=s.tolist(),projection=float((1-s).mean()/2),
                    procrustes=float(2-2*np.sqrt((1+s)/2).mean()))
    res=dict(scalar_radius=float(np.linalg.norm(standard(v)-standard(w))/2/np.sqrt(len(v))))
    (p,U),(q,V)=eig(v),eig(w)
    for k in (1,2,4,8):
        gap=min((p[k-1]-p[k])/p[0],(q[k-1]-q[k])/q[0])
        assert min(p[k-1],q[k-1])>0 and gap>=1e-9
        res[str(k)]=dict(rel_gap=float(gap),**proj_err(np.linalg.svd(U[:,:k].T@V[:,:k],compute_uv=False)))
    return res

def ratios(X,rng,nrounds,by_person):
    """Both directions of the across-instruction comparison use held-out halves."""
    out={k:[]for k in X}
    for a,b in combinations(X,2):out[a+'-'+b]=[]
    for _ in range(nrounds):
        V={}
        for k,x in X.items():
            half=x.shape[1]//2
            v=x[:,rng.permutation(x.shape[1])] if by_person else rng.permuted(x,axis=1)
            if by_person:
                u=signed(v[:,:half].sum(1))
                w=signed(v[:,half:2*half].sum(1))
            else:
                ok=np.isfinite(v)
                take=ok.sum(1)[:,None]//2
                place=ok.cumsum(1)
                first=np.where(ok&(place<=take),v,0).sum(1)
                second=np.where(ok&(place>take)&(place<=2*take),v,0).sum(1)
                u=signed(first.astype(np.int64)*(20//take[:,0]))
                w=signed(second.astype(np.int64)*(20//take[:,0]))
            V[k]=(np.sign(u).astype('i1'),np.sign(w).astype('i1'))
            out[k].append(np.mean(V[k][0]*V[k][1]<0))
        for a,b in combinations(X,2):
            out[a+'-'+b].append(sum(np.mean(V[a][i]*V[b][1-i]<0) for i in [0,1])/2)
    return {k:dict(mean=float(np.mean(q)),p05=float(np.quantile(q,.05)),p95=float(np.quantile(q,.95)))for k,q in out.items()}

def stats(X,rng,nrounds,by_person):
    out=dict(half=ratios(X,rng,nrounds,by_person))
    for a,b in combinations(X,2):
        v,w=X[a],X[b]
        V,W=np.nanmean(v,axis=1),np.nanmean(w,axis=1)
        if by_person:
            comp=compare(V,W)
        else:
            d1,d2=(np.rint(z*360).astype(np.int64) for z in (V,W))
            assert np.allclose(d1,V*360) and np.allclose(d2,W*360)
            comp=compare(d1,d2)
        assert sum(comp.values())==len(triples)
        if not by_person:
            x,y=signed(d1),signed(d2)
            comp['missing']={k:int(np.isnan(m).sum()) for k,m in [(a,v),(b,w)]}
            comp['large']=int(((x*y<0)&(abs(x)>=360)&(abs(y)>=360)).sum())
        out[a+'-'+b]=dict(**comp,geometry=geometry(V,W))
    return out

def main():
    SAVE.mkdir(exist_ok=True)
    X,names=read_actions()
    P=read_pics()
    print('Validated structure. Triples per comparison',len(triples),flush=True)
    out=dict(validation=validate(X,names),action=stats(X,np.random.default_rng(140015),500,True))
    rng=np.random.default_rng(140016)
    for k,Y in P.items():
        out[k]=stats(Y,rng,200,False)
        print(k,out[k]['Semantic-Visual']['reversals'],flush=True)
    (SAVE/'norms.json').write_text(json.dumps(out,indent=2)+'\n',encoding='utf8')
if __name__=='__main__':main()
