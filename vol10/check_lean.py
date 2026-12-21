"""Compile 016 and report dependencies of every named theorem or lemma."""
from pathlib import Path
from graphlib import TopologicalSorter
import argparse, os, re, shutil, subprocess, time, sys
if not __debug__: raise RuntimeError("Run without -O")
root = Path(__file__).resolve().parent
os.chdir(root)
cache = root/'work'/'audit'
cache.mkdir(parents=True, exist_ok=True)
tmp = root/'tmp'
tmp.mkdir(exist_ok=True)
os.environ.update(TEMP=str(tmp),TMP=str(tmp),TMPDIR=str(tmp))
rev = '5ed2965256430c3649e86755f9576b54eca72435'
pack = Path(os.environ.get('MATHLIB_PACKAGES',root/'.lake'/'packages')).resolve()
if 'MATHLIB_PACKAGES' not in os.environ and not pack.exists():
    pack = Path('D:/Lean/dynamic_w_theory-lake/packages')
libs = sorted(p.resolve() for p in pack.glob('*/.lake/build/lib/lean') if p.is_dir())
if not any((p/'Mathlib').is_dir() for p in libs):
    raise RuntimeError("Set MATHLIB_PACKAGES to prebuilt packages for Lean 4.34.0")
ml = pack/'mathlib'
head=ml/'.git'/'HEAD'
actual=head.read_text(encoding='ascii').strip() if head.exists() else ''
if actual.startswith('ref: ') and (head.parent/actual[5:]).is_file():
    actual=(head.parent/actual[5:]).read_text(encoding='ascii').strip()
if not re.fullmatch('[a-f0-9]{40}',actual):
    actual=subprocess.check_output(['git','-C',str(ml),'rev-parse','HEAD'],text=True).strip()
if actual != rev: raise RuntimeError(f"Expected mathlib {rev}, got {actual}")
env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str,[cache]+libs)))
exe = subprocess.check_output(['elan','which','lean'], text=True).strip() if shutil.which('elan') else 'lean'
version = subprocess.check_output([exe,'--version'],text=True).strip()
if 'version 4.34.0,' not in version: raise RuntimeError(version)
flags = ['-j2','-DwarningAsError=true']
allowed = {'propext','Quot.sound','Classical.choice'}
def audit():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--resume',action='store_true')
    cli.add_argument('targets',nargs='*')
    opt = cli.parse_args()
    src = {p.stem:p.read_text(encoding='utf-8') for p in sorted((root/'proof').glob('*.lean'))}
    graph = {name:[dep for dep in re.findall(r'^import (\S+)',s,re.M) if not dep.startswith('Mathlib.')] for name,s in src.items()}
    wanted = set()
    def add(name):
        if name in wanted:return
        wanted.add(name)
        for dep in graph[name]:add(dep)
    for name in (opt.targets or src):add(name.removesuffix('.lean'))
    order = [k for k in TopologicalSorter(graph).static_order() if k in wanted]
    prefix = [version,'mathlib '+rev,' '.join(flags),'Allowed foundational dependencies: '+', '.join(sorted(allowed))]
    config = '\n'.join(prefix)
    stamp = cache/'environment.txt'
    resume = opt.resume and stamp.exists() and stamp.read_text(encoding='utf-8')==config
    if not resume:stamp.write_text(config,encoding='utf-8')
    report = prefix[:]
    seen, rebuilt = set(),set()
    start = time.monotonic()
    print(config, flush=True)
    for index,name in enumerate(order,1):
        s=src[name]
        if re.search(r'\b(sorry|admit|axiom|unsafe|native_decide|run_tac|implemented_by|extern)\b',s):
            raise ValueError('Proof escape in '+name)
        if re.findall(r'^namespace (\w+)',s,re.M)!=['Release']:raise ValueError('Module namespace '+name)
        ns=['Release.'+t for t in re.findall(r'^(?:lemma|theorem) ([^\s:(\[]+)',s,re.M)]
        if not ns or (seen & set(ns)) or len(ns)!=len(set(ns)): raise ValueError(ns)
        seen.update(ns)
        unit=s+'\n'+''.join('#print axioms '+t+'\n' for t in ns)
        file=cache/(name+'.lean')
        obj=cache/(name+'.olean')
        log=cache/(name+'.log')
        use=resume and not rebuilt.intersection(graph[name]) and file.exists() and obj.exists() and log.exists() and file.read_text(encoding='utf-8')==unit and file.stat().st_mtime_ns<=obj.stat().st_mtime_ns<=log.stat().st_mtime_ns and all((cache/(dep+'.olean')).stat().st_mtime_ns<=obj.stat().st_mtime_ns for dep in graph[name])
        if use:
            out=log.read_text(encoding='utf-8')
        else:
            rebuilt.add(name)
            file.write_text(unit,encoding='utf-8')
            cmd=[exe,*flags,'-o',obj.name,file.name]
            limit=min(240,2400-(time.monotonic()-start))
            if limit<=0: raise TimeoutError("40-minute build limit")
            with (root/'work'/'lean-jobs.log').open('a',encoding='utf-8') as jobs, subprocess.Popen(cmd,encoding='utf-8',errors='replace',stdout=subprocess.PIPE,stderr=subprocess.STDOUT,cwd=cache,env=env,creationflags=subprocess.BELOW_NORMAL_PRIORITY_CLASS if os.name=='nt' else 0) as proc:
                note=(time.strftime('%FT%T%z'),'016',f'{index}/{len(order)}','PID',proc.pid,*cmd)
                print(*note,file=jobs,flush=True)
                print(index,name,'PID',proc.pid,flush=True)
                try: out=proc.communicate(timeout=limit)[0]
                finally:
                    if proc.poll() is None: proc.kill();proc.wait()
                    print(time.strftime('%FT%T%z'),name,proc.pid,'exit',proc.returncode,file=jobs)
            if proc.returncode:
                (cache/(name+'.err')).write_text(out,encoding='utf-8')
                print(out);sys.exit(proc.returncode)
            log.write_text(out,encoding='utf-8')
        deps=dict(re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]",out))
        deps.update({t:'' for t in re.findall(r"'([^']+)' does not depend on any axioms",out)})
        assert set(ns)==set(deps),(name,set(ns)^set(deps))
        for t,terms in deps.items():
            assert not {w.strip() for w in terms.split(',') if w.strip()}-allowed,(t,terms)
        report.extend(['','proof/'+name+'.lean',out.strip()])
    assert seen
    report.append(f'{len(order)} modules, {len(seen)} named results.')
    print(report[-1],len(rebuilt),'compiled.',round(time.monotonic()-start,2),'seconds')
    if not opt.targets: (root/'lean-verification.txt').write_text('\n'.join(report)+'\n',encoding='utf-8')

if __name__=='__main__': audit()
