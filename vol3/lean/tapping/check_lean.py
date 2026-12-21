"""Build PhaseBound.lean using the pinned local mathlib and inspect axioms."""
from pathlib import Path
import os, subprocess, re, sys, shutil, time
root=Path(__file__).resolve().parent
os.chdir(root)
packages=Path(os.environ.get('ORGANIZATION_PACKAGES',root/'.lake'/'packages'))
if not packages.is_dir():packages=Path('D:/Lean/dynamic_w_theory-lake/packages')
libs=[p.resolve() for p in sorted(packages.glob('*/.lake/build/lib/lean')) if p.is_dir()]
assert any((p/'Mathlib').is_dir() for p in libs),'Build the mathlib dependency first.'
head=packages/'mathlib'/'.git'/'HEAD'
rev=head.read_text().strip() if head.is_file() else 'unconfirmed'
if rev.startswith('ref: '):rev=(head.parent/rev[5:]).read_text().strip()
assert rev=='5ed2965256430c3649e86755f9576b54eca72435',rev
exe=subprocess.check_output(['elan','which','lean'],text=True).strip() if shutil.which('elan') else 'lean'
version=subprocess.check_output([exe,'--version'],text=True).strip()
assert 'version 4.34.0,' in version
env=dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,libs)))
cmd=[exe,'-j2','-DwarningAsError=true','PhaseBound.lean']
with subprocess.Popen(cmd,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,encoding='utf-8') as p:
    print('PID',p.pid,time.strftime('%Y-%m-%dT%H:%M:%S%z'),' '.join(cmd),'limit 300 s',flush=True)
    try:out=p.communicate(timeout=300)[0]
    finally:
        if p.poll() is None:p.kill();p.wait()
print(out,flush=True)
if p.returncode:sys.exit(p.returncode)
src=(root/'PhaseBound.lean').read_text(encoding='utf-8')
all_names=set(re.findall(r'^theorem (\w+)',src,re.M))
seen=set()
for name,ax in re.findall(r"'ObservedAlignment\.(\w+)' depends on axioms:\s*\[([^\]]*)\]",out):
    assert set(x.strip() for x in ax.split(','))<={'propext','Classical.choice','Quot.sound'}
    seen.add(name)
assert seen==all_names and len(seen)==9,(seen,all_names)
(root/'verification.txt').write_text(f'{version}\nmathlib {rev}\nlean -j2 -DwarningAsError=true PhaseBound.lean\n{out}\nChecked {len(seen)} theorems. Data premises are external.\n',encoding='utf-8')
