"""Lean 4.34.0 with an existing, pinned mathlib. Builds in ./work/lean."""
from pathlib import Path
import os, subprocess, re, sys, shutil, time
if not __debug__:raise RuntimeError("Enable assertions")
root=Path(__file__).resolve().parent
outdir=root/'work'/'lean'
outdir.mkdir(parents=True,exist_ok=True)
os.chdir(root/'proof')
packages=Path(os.environ.get('ORGANIZATION_PACKAGES',root/'.lake'/'packages'))
if not packages.is_dir():packages=Path('D:/Lean/dynamic_w_theory-lake/packages')
libs=[p.resolve() for p in sorted(packages.glob('*/.lake/build/lib/lean')) if p.is_dir()]
assert any((p/'Mathlib').is_dir() for p in libs),'Build the mathlib dependency first.'
head=packages/'mathlib'/'.git'/'HEAD'
if head.is_file():
    rev=head.read_text().strip()
    if rev.startswith('ref: '):
        loc=head.parent/rev[5:]
        rev=(loc.read_text().strip() if loc.is_file() else subprocess.check_output(['git','-C',str(packages/'mathlib'),'rev-parse','HEAD'],text=True).strip())
else:
    rev=subprocess.check_output(['git','-C',str(packages/'mathlib'),'rev-parse','HEAD'],text=True).strip()
assert rev=='5ed2965256430c3649e86755f9576b54eca72435',rev
exe=subprocess.check_output(['elan','which','lean'],text=True).strip() if shutil.which('elan') else 'lean'
version=subprocess.check_output([exe,'--version'],text=True).strip()
assert 'version 4.34.0,' in version
env=dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,[outdir,*libs])))
def run(name):
    cmd=[exe,'-j2','-DwarningAsError=true','-o',str(outdir/(Path(name).stem+'.olean')),name]
    with subprocess.Popen(cmd,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,encoding='utf-8',
        creationflags=(subprocess.BELOW_NORMAL_PRIORITY_CLASS if sys.platform=='win32' else 0)) as p:
        print('PID',p.pid,time.strftime('%Y-%m-%dT%H:%M:%S%z'),' '.join(cmd),'limit 180 s',flush=True)
        try:out=p.communicate(timeout=180)[0]
        finally:
            if p.poll() is None:p.kill();p.wait()
    print(out,flush=True)
    if p.returncode:sys.exit(p.returncode)
    return out
if sys.argv[1:]:
    for name in sys.argv[1:]:run(name)
    sys.exit(0)
names=['Reuse.lean','Compatible.lean','Bounds.lean','Obstruction.lean','Overlap.lean','Detection.lean']
lines=[version,'mathlib '+rev]
total=0
for src in names:
    raw=Path(src).read_text(encoding='utf-8')
    assert not re.search(r'\b(sorry|axiom|admit|native_decide)\b',raw)
    ns=set(re.findall(r'^theorem (\w+)',raw,re.M))
    out=run(src)
    seen=set()
    for name,ax in re.findall(r"'StableViews\.(\w+)' depends on axioms:\s*\[([^\]]*)\]",out):
        assert set(x.strip() for x in ax.split(','))<={'propext','Classical.choice','Quot.sound'}
        seen.add(name)
    assert ns and ns==seen,(src,ns-seen,seen-ns)
    lines.extend(['lean -j2 -DwarningAsError=true '+src,out.strip()]);total+=len(ns)
lines.append(f'Checked {total} theorems. No observations or numerical inputs were assumed by the Lean checker.')
print(lines[-1])
(root/'lean-verification.txt').write_text('\n'.join(lines)+'\n',encoding='utf-8')
