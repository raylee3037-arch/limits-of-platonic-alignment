"""Rebuild the formal part of 011, including the copied 004/010 dependency files.
Run with no arguments to audit everything, or use --resume for source-matched
rebuilds during development. Named targets do not replace the complete report.
"""
from pathlib import Path
from graphlib import TopologicalSorter
import re,os,sys,time,subprocess,shutil,argparse
if not __debug__:raise RuntimeError("Run without -O")
base=Path(__file__).resolve().parent
src=base/'proof'
os.chdir(base)
cache=base/'work'/'lean'
cache.mkdir(exist_ok=True,parents=True)
rev='5ed2965256430c3649e86755f9576b54eca72435'
allowed={'propext','Quot.sound','Classical.choice'}
pack=Path(os.environ.get('MATHLIB_PACKAGES',base/'.lake'/'packages')).resolve()
if not pack.exists() and 'MATHLIB_PACKAGES' not in os.environ:pack=Path('D:/Lean/dynamic_w_theory-lake/packages')
libs=[p.resolve() for p in sorted(pack.glob('*/.lake/build/lib/lean')) if p.is_dir()]
if not any((p/'Mathlib').is_dir() for p in libs):raise SystemExit('Set MATHLIB_PACKAGES to prebuilt mathlib and dependencies.')
ml=pack/'mathlib'
head=ml/'.git'/'HEAD'
actual=head.read_text().strip() if head.is_file() else ''
if actual.startswith('ref: ') and (head.parent/actual[5:]).is_file():
    actual=(head.parent/actual[5:]).read_text().strip()
if not re.fullmatch('[a-f0-9]{40}',actual):
    actual=subprocess.check_output(['git','-C',str(ml),'rev-parse','HEAD'],text=True).strip()
if actual!=rev:raise SystemExit('Expected mathlib '+rev+' but got '+actual)
exe=subprocess.check_output(['elan','which','lean'],text=True).strip() if shutil.which('elan') else 'lean'
version=subprocess.check_output([exe,'--version'],text=True).strip()
if 'version 4.34.0,' not in version:raise SystemExit(version)
env=dict(os.environ,LEAN_PATH=os.pathsep.join(str(x) for x in (cache,*libs)))
def names(s,prior):
    if re.search(r'\b(sorry|admit|axiom|unsafe|native_decide|run_tac|implemented_by|extern)\b',s):
        raise ValueError('Unexpected proof escape')
    ns=re.search(r'^namespace (\w+)\s*$',s,re.M).group(1)
    if ns not in (('Align','Platonic') if prior else ('Stable',)):raise ValueError(ns)
    n=[ns+'.'+k for k in re.findall(r'^(?:@\[[^\]]+\]\s*)?(?:lemma|theorem)\s+([^\s(:]+)',s,re.M)]
    if not n or len(set(n))!=len(n):raise ValueError(n)
    return n

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--resume',action='store_true')
    ap.add_argument('--mask',action='store_true',help='Check the follow-up on masking, separately from the main paper.')
    ap.add_argument('targets',nargs='*')
    opt=ap.parse_args()
    paths=sorted(src.glob('*.lean'))+sorted((src/'Prior').glob('*.lean'))
    if opt.mask:
        paths=sorted((base/'followup').glob('*.lean'))
        assert paths
    report_path=base/('mask-verification.txt' if opt.mask else 'lean-verification.txt')
    modules={p.stem:p for p in paths}
    assert len(paths)==len(modules)
    text={n:p.read_text(encoding='utf8') for n,p in modules.items()}
    graph={n:[d for d in re.findall(r'^import (\S+)',s,re.M) if not d.startswith('Mathlib.')] for n,s in text.items()}
    want=set()
    def add(t):
        if t in want:return
        want.add(t)
        for v in graph[t]:add(v)
    for t in (opt.targets or modules):add(t.removesuffix('.lean'))
    order=[n for n in TopologicalSorter(graph).static_order() if n in want]
    stamp=cache/'version.txt'
    cfg=version+'\nmathlib '+actual+'\n-j2 -DwarningAsError=true\n'
    resumable=opt.resume and stamp.is_file() and stamp.read_text(encoding='utf8')==cfg
    if not resumable:stamp.write_text(cfg,encoding='utf8')
    report=[cfg.strip(),'Checked public theorem and lemma declarations, in dependency order.']
    start=time.monotonic()
    prior=[0,0];new=[0,0];done=set();reused=0;all_names=set()
    print(cfg,flush=True)
    for k,name in enumerate(order,1):
        old=modules[name].parent.name=='Prior'
        s=text[name];nm=names(s,old)
        assert not set(nm)&all_names
        all_names.update(nm)
        unit=s+'\n'+''.join('#print axioms '+q+'\n' for q in nm)
        file=cache/(name+'.lean');obj=cache/(name+'.olean');log=cache/(name+'.log')
        reuse=(resumable and not set(graph[name])&done and file.is_file() and obj.is_file() and log.is_file()
            and file.read_text(encoding='utf8')==unit and file.stat().st_mtime_ns<=obj.stat().st_mtime_ns<=log.stat().st_mtime_ns
            and all((cache/(m+'.olean')).stat().st_mtime_ns<=obj.stat().st_mtime_ns for m in graph[name]))
        if not reuse:
            done.add(name)
            file.write_text(unit,encoding='utf8')
            cmd=[exe,'-j2','-DwarningAsError=true','-o',obj.name,file.name]
            timeout=min(180,1800-(time.monotonic()-start))
            if timeout<=0:raise TimeoutError('30 min budget')
            with subprocess.Popen(cmd,cwd=cache,env=env,stdout=subprocess.PIPE,
                stderr=subprocess.STDOUT,encoding='utf8',errors='replace',
                creationflags=subprocess.BELOW_NORMAL_PRIORITY_CLASS if os.name=='nt' else 0) as p:
                print(time.strftime('%FT%T%z'),'011 audit',f'{k}/{len(order)}','PID',p.pid,*cmd,'limit',round(timeout,2),flush=True)
                try:out=p.communicate(timeout=timeout)[0]
                finally:
                    if p.poll() is None:p.kill();p.wait()
            if p.returncode:
                (cache/(name+'.err')).write_text(out,encoding='utf8')
                print(out,flush=True);raise SystemExit(p.returncode)
            log.write_text(out,encoding='utf8')
        else:
            reused+=1
            out=log.read_text(encoding='utf8')
        deps=dict(re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]",out))
        deps.update({n:'' for n in re.findall(r"'([^']+)' does not depend on any axioms",out)})
        assert set(deps)==set(nm),(name,set(deps)^set(nm))
        for n,a in deps.items():
            assert not {x.strip() for x in a.split(',') if x.strip()}-allowed,(n,a)
        typ=prior if old else new
        typ[0]+=1;typ[1]+=len(nm)
        report.extend(['module '+modules[name].relative_to(base).as_posix(),out.strip()])
        if not reuse:print(name,len(nm),'checked',flush=True)
    report.append(f'Prior {prior[0]} modules, {prior[1]} results. New {new[0]} modules, {new[1]} results. Total {len(order)} modules, {len(all_names)} results.')
    print(report[-1],reused,'matched cache entries.',round(time.monotonic()-start,1),'s',flush=True)
    if not opt.targets and new[0] and not reused:report_path.write_text('\n'.join(report)+'\n',encoding='utf8')
    if not opt.targets and new[0] and reused:(cache/('mask-matched-report.txt' if opt.mask else 'matched-report.txt')).write_text('\n'.join(report)+'\n',encoding='utf8')
if __name__=='__main__':main()
