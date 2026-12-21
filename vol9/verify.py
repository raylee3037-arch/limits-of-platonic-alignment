"""Run small CPU-only finite checks and compare with the packaged results."""
from pathlib import Path
import os, sys, json, argparse, math
if not __debug__:raise RuntimeError("Do not run with -O")
for k in ['MKL_NUM_THREADS','OPENBLAS_NUM_THREADS','OMP_NUM_THREADS','NUMEXPR_NUM_THREADS']:
    os.environ[k]='1'
base=Path(__file__).resolve().parent
(base/'tmp').mkdir(exist_ok=True)
os.environ.update(TMP=str(base/'tmp'),TEMP=str(base/'tmp'),TMPDIR=str(base/'tmp'))
sys.path.insert(0,str(base/'checks'))
import numpy as np
import archive,prices,temporal,disclosure,critical
def compare(a,b,name=''):
    if isinstance(a,dict):
        assert set(a)==set(b),name
        for k in a:compare(a[k],b[k],name+'/'+k)
    elif isinstance(a,list):
        assert len(a)==len(b),name
        for j,entry in enumerate(a):compare(entry,b[j],name+'/'+str(j))
    elif isinstance(a,(float,np.floating)):
        assert math.isclose(a,b,abs_tol=5e-9,rel_tol=5e-8),(name,a,b)
    else:assert a==b,(name,a,b)
def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--record',action='store_true',help='Replace the reference tables after running all assertions')
    args=parser.parse_args()
    results={mod.__name__:mod.run() for mod in [archive,temporal,prices,disclosure,critical]}
    path=base/'results'
    path.mkdir(exist_ok=True)
    for name,data in results.items():
        file=path/(name+'.json')
        if args.record:
            file.write_text(json.dumps(data,indent=2,allow_nan=False)+'\n',encoding='utf-8')
        else: compare(data,json.loads(file.read_text(encoding='utf-8')))
        print(name,'OK')
    if args.record:
        (path/'environment.txt').write_text(f'Python {sys.version}\nNumPy {np.__version__}\n'
           'Seeds 15001..15008 in checks/*.py. One BLAS thread. No external data.\n',encoding='utf-8')
    print('All checks passed. '+('Recorded tables.' if args.record else 'Packaged tables matched.'))
if __name__=='__main__':main()
