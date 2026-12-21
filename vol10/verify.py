"""Rebuild each population, rate, policy, and calendar check in a private temporary directory."""
import argparse, os, sys, math, json, shutil, platform, tempfile, time
from pathlib import Path
if not __debug__: raise RuntimeError('Do not disable Python assertions.')
base=Path(__file__).resolve().parent
for key in ['MKL_NUM_THREADS','OPENBLAS_NUM_THREADS','OMP_NUM_THREADS','NUMEXPR_NUM_THREADS']:
    os.environ[key]='1'
temp=base/'tmp';temp.mkdir(exist_ok=True)
os.environ.update(TEMP=str(temp),TMP=str(temp),TMPDIR=str(temp))
sys.path.insert(0,str(base/'checks'))
import numpy,scipy

def compare(a,b,name):
    if isinstance(a,dict):
        assert set(a)==set(b),(name,set(a)^set(b))
        for k in a:
            if k!='iterations':compare(a[k],b[k],name+'/'+k)
    elif isinstance(a,list):
        assert len(a)==len(b),name
        for i,v in enumerate(a):compare(v,b[i],name+'/'+str(i))
    elif isinstance(a,float):
        assert math.isclose(a,b,abs_tol=1e-8,rel_tol=1e-8),(name,a,b)
    else:assert a==b,(name,a,b)

def run():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--record',action='store_true',help='Replace reference data only after all checks pass')
    arg=parser.parse_args()
    t=time.monotonic()
    with tempfile.TemporaryDirectory(dir=temp,prefix='check-') as td:
        d=Path(td)
        os.environ['RELEASE_CHECK_OUTPUT']=str(d)
        import model, frontier, tree, menu, population, context
        for check in [model.base_checks,frontier.run,tree.run,menu.run,population.run,context.run]:
            check()
        ref=base/'results';ref.mkdir(exist_ok=True)
        files=sorted(d.iterdir())
        assert len(files)==12,len(files)
        if arg.record:
            for f in files:shutil.copyfile(f,ref/f.name)
            (ref/'environment.txt').write_text(f'Python {platform.python_version()}\nNumPy {numpy.__version__}\nSciPy {scipy.__version__}\nSingle-threaded BLAS. No random seeds, network, or data downloads.\n',encoding='utf8')
        else:
            for f in files:
                other=ref/f.name
                if f.suffix=='.json':
                    compare(json.loads(f.read_text()),json.loads(other.read_text()),f.name)
                elif f.name.startswith('channel'):
                    assert f.read_text()==other.read_text(),f.name
                else:
                    L=f.read_text().splitlines(); R=other.read_text().splitlines()
                    assert len(L)==len(R) and L[0]==R[0]
                    for j,(a,b) in enumerate(zip(L[1:],R[1:]),1):
                        for x,y in zip(a.split(','),b.split(','),strict=True):
                            if x.isdigit() and y.isdigit():assert x==y
                            else:compare(float(x),float(y),f.name+':'+str(j))
        print('Recorded' if arg.record else 'Matched',len(files),'tables in',round(time.monotonic()-t,2),'s.')
if __name__=='__main__':run()
