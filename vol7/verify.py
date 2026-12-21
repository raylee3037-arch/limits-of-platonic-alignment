"""Read-only verification of the distributed 013 evidence.
Python 3.13 + NumPy suffice. No training, no network and no proof build.
Run check_lean.py separately for a fresh kernel check.
"""
import os,sys,time,re,subprocess
from pathlib import Path
if not __debug__:raise RuntimeError('Use Python without -O')
ROOT=Path(__file__).resolve().parent
ENV=dict(os.environ,OPENBLAS_NUM_THREADS='1',OMP_NUM_THREADS='1',MKL_NUM_THREADS='1',
         NUMEXPR_NUM_THREADS='1',PYTHONUTF8='1',PYTHONOPTIMIZE='')


def lean_inventory():
    # Cross-reference names and the permitted set. This is explicitly
    # an inventory check, not a way of executing Lean.
    s=(ROOT/'lean-verification.txt').read_text('utf8')
    assert 'version 4.34.0,' in s
    assert (ROOT/'lean-toolchain').read_text('utf8').strip().endswith('v4.34.0')
    assert 'mathlib 5ed2965256430c3649e86755f9576b54eca72435' in s
    lines=s.splitlines()
    assert lines[-1]=='Prior 26 modules, 183 results. New 88 modules, 583 results. Total 114 modules, 766 results.'
    modules={};names=set()
    for line in lines[4:-1]:
        if not line.strip():continue
        if line.startswith('module '):
            rel=line[7:]
            assert rel.startswith('proof/') and rel not in modules
            modules[rel]=[]
        else:
            x=re.fullmatch(r"'([^']+)' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])",line)
            assert x,line
            a={i.strip() for i in (x[2] or '').split(',') if i.strip()}
            assert a<={'propext','Classical.choice','Quot.sound'}
            modules[rel].append(x[1])
            assert x[1] not in names
            names.add(x[1])
    paths=sorted((ROOT/'proof').rglob('*.lean'))
    assert {p.relative_to(ROOT).as_posix() for p in paths}==modules.keys()
    assert len(modules)==114 and len(names)==766
    for path in paths:
        z=path.read_text('utf8')
        ns=re.search(r'^namespace (\w+)\s*$',z,re.M)[1]
        fresh=[ns+'.'+k for k in re.findall(r'^(?:@\[[^\]]+\]\s*)?(?:lemma|theorem)\s+([^\s(:]+)',z,re.M)]
        assert fresh==modules[path.relative_to(ROOT).as_posix()],path
        assert not re.search(r'\b(sorry|admit|axiom|unsafe|native_decide|run_tac|implemented_by|extern)\b',z),path
    for key in ['active_carry_iff','single_probe','active_minimum','three_independent',
                'unique_report','one_slot_release','joint_reset_price','scaling_bound','two_wire_invariant','joint_pair_bill',
                'finite_word_fails','three_refresh','three_cell_lower']:
        assert 'Suspension.'+key in names
    print('Lean audit inventory matches 114 sources and 766 declarations. For kernel checking run check_lean.py.',flush=True)


def run(root,script,*args):
    start=time.monotonic()
    with subprocess.Popen([sys.executable,'-B',str(root/script),*args],cwd=root,env=ENV,
                          stdout=subprocess.PIPE,stderr=subprocess.STDOUT,encoding='utf8') as proc:
        print('Checking',script,*args,'PID',proc.pid,flush=True)
        try:out=proc.communicate(timeout=240)[0]
        finally:
            if proc.poll() is None:proc.kill();proc.wait()
    if proc.returncode:
        print(out,file=sys.stderr)
        raise RuntimeError(script)
    msg=out.strip().splitlines()
    print('\n'.join(msg if script.endswith('frozen.py') else msg[-1:]),'%.2fs'%(time.monotonic()-start),flush=True)


def results(root,training=True):
    if training:run(root,'checks/frozen.py')
    for item in ('triad','completion','reset_joint','reset_scale','local_reset','pulses'):
        run(root,'checks/'+item+'.py','--verify')
    run(root,'checks/strict_tag.py')
    run(root,'experiments/clock_replay.py','--verify')
    run(root,'checks/clock_support.py')


def main():
    lean_inventory()
    results(ROOT)
    print('Archived numerical checks and integer witnesses passed.')

if __name__=='__main__':main()
