"""Rebuild the 009 proofs with a local mathlib. No downloads and no network."""
from pathlib import Path
import subprocess,os,re,time,sys,shutil
root=Path(__file__).resolve().parent
work=root/'work'/'lean'
work.mkdir(parents=True,exist_ok=True)
os.chdir(root/'proof')
packs=Path(os.environ.get('MATHLIB_PACKAGES',root/'.lake'/'packages'))
if not packs.is_dir() and 'MATHLIB_PACKAGES' not in os.environ:
    packs=Path('D:/Lean/dynamic_w_theory-lake/packages')
libs=[p.resolve() for p in sorted(packs.glob('*/.lake/build/lib/lean')) if p.is_dir()]
if not any((p/'Mathlib').is_dir() for p in libs):
    raise SystemExit('Use MATHLIB_PACKAGES to specify the directory containing mathlib and its built dependencies')
ml=packs/'mathlib'
head=ml/'.git'/'HEAD'
rev=head.read_text().strip() if head.is_file() else ''
if rev.startswith('ref: ') and (head.parent/rev[5:]).is_file():
    rev=(head.parent/rev[5:]).read_text().strip()
if not re.fullmatch('[a-f0-9]{40}',rev):
    rev=subprocess.check_output(['git','-C',str(ml),'rev-parse','HEAD'],text=True).strip()
if rev!='5ed2965256430c3649e86755f9576b54eca72435':
    raise SystemExit('Expected mathlib v4.34.0 at 5ed2965, got '+rev)
lean=subprocess.check_output(['elan','which','lean'],text=True).strip() if shutil.which('elan') else 'lean'
ver=subprocess.check_output([lean,'--version'],text=True).strip()
if 'version 4.34.0,' not in ver:raise SystemExit(ver)
env=dict(os.environ,LEAN_PATH=os.pathsep.join(map(str,[work,*libs])))
# Build every local import before its users, including Orbit and Coverage before Deployment.
from graphlib import TopologicalSorter
sources={s.stem:s for s in sorted(Path('.').glob('*.lean'))}
graph={k:[name for name in re.findall(r'^import (\w+)$',p.read_text(encoding='utf-8'),re.M) if name in sources]
    for k,p in sources.items()}
targets=sys.argv[1:] or [sources[name].name for name in TopologicalSorter(graph).static_order()]
lines=[ver,'mathlib '+rev]
total=0
for name in targets:
    source=Path(name).read_text(encoding='utf-8')
    if re.search(r'\b(sorry|axiom|admit|native_decide|unsafe|implemented_by)\b',source):
        raise SystemExit('Unexpected proof shortcut in '+name)
    names=set(re.findall(r'^theorem (\w+)',source,re.M))
    cmd=[lean,'-j2','-DwarningAsError=true','-o',str(work/(Path(name).stem+'.olean')),name]
    with subprocess.Popen(cmd,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,encoding='utf-8',
        creationflags=(subprocess.BELOW_NORMAL_PRIORITY_CLASS if sys.platform=='win32' else 0)) as p:
        print('PID',p.pid,time.strftime('%Y-%m-%dT%H:%M:%S%z'),' '.join(cmd),'limit 180 s',flush=True)
        try:out=p.communicate(timeout=180)[0]
        finally:
            if p.poll() is None:p.kill();p.wait()
    (work/(Path(name).stem+'.log')).write_text(out,encoding='utf-8')
    if p.returncode:
        print(out);raise SystemExit(p.returncode)
    if not names and sys.argv[1:]:
        print(out);continue
    ok=set()
    for nm,ax in re.findall(r"'(?:PhysicalID|ActiveID)\.(\w+)' depends on axioms:\s*\[([^\]]*)\]",out):
        if not {a.strip() for a in ax.split(',')}<={'propext','Classical.choice','Quot.sound'}:raise SystemExit(ax)
        ok.add(nm)
    ok.update(re.findall(r"'(?:PhysicalID|ActiveID)\.(\w+)' does not depend on any axioms",out))
    if not names or ok!=names:
        print(out);raise SystemExit((name,names-ok,ok-names))
    lines.extend(['lean -j2 -DwarningAsError=true '+name,out.strip()])
    print(name,len(ok),'checked',flush=True)
    total+=len(ok)
lines.append(f'Checked {total} theorems in {len(targets)} files. No external data supplied to Lean.')
print(lines[-1])
if not sys.argv[1:] and total:(root/'lean-verification.txt').write_text('\n'.join(lines)+'\n',encoding='utf-8')
