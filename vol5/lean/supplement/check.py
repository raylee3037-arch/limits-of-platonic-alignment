"""Separate check for the four-state appendix. The main manuscript counts are unchanged."""
from pathlib import Path
import re,time,sys,os,subprocess
if not __debug__: raise RuntimeError("Run without -O")
root=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(root))
import check_lean as audit
if __name__=='__main__':
    src=root/'supplement'/'OrbitRange.lean'
    s=src.read_text(encoding='utf8')
    names=audit.names(s,False)
    d=root/'work'/'range'
    d.mkdir(exist_ok=True,parents=True)
    (d/src.name).write_text(s+'\n'+''.join('#print axioms '+n+'\n' for n in names),encoding='utf8')
    env=dict(audit.env,LEAN_PATH=os.pathsep.join(map(str,audit.libs)))
    cmd=[audit.exe,'-j2','-DwarningAsError=true','-o','OrbitRange.olean',src.name]
    with subprocess.Popen(cmd,cwd=d,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,
              encoding='utf8',errors='replace',
              creationflags=subprocess.BELOW_NORMAL_PRIORITY_CLASS if os.name=='nt' else 0) as p:
        print(time.strftime('%FT%T%z'),'010 supplement',p.pid,*cmd,'limit 180s',flush=True)
        try: out=p.communicate(timeout=180)[0]
        finally:
            if p.poll() is None:p.kill();p.wait()
    if p.returncode:
        (d/'diagnostic.log').write_text(out,encoding='utf8')
        print('\n'.join(l for l in out.splitlines() if 'depends on axioms:' not in l)[:3000])
        raise SystemExit(p.returncode)
    axioms=dict(re.findall(r"'([^']+)' depends on axioms:\s*\[([^\]]*)\]",out))
    axioms.update({n:'' for n in re.findall(r"'([^']+)' does not depend on any axioms",out)})
    assert list(axioms)==names or set(axioms)==set(names)
    for a in axioms.values():assert {x.strip() for x in a.split(',') if x.strip()}<=audit.allowed
    report=audit.version+'\nmathlib '+audit.actual+'\nSeparate appendix: '+str(len(names))+' results.\n'+out
    (src.parent/'verification.txt').write_text(report,encoding='utf8')
    print(len(names),'additional results verified.')
