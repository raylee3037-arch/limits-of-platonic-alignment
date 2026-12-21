"""Recompute tables in a NEW subdirectory. Include --train to also rerun
the CPU network fits, exact-start comparison and post hoc continuations.
The shipped results are never edited. Use verify.py to check them in place.
"""
from pathlib import Path
import argparse,datetime,os,shutil,subprocess,sys,time
from verify import ENV,ROOT,results
if not __debug__:raise RuntimeError('Use Python without -O')

CHECKS=('geometry ledger modes parallel policy population rotation serial peak '
        'time_kernel triangle disclosure updates coupling sensor_slack parity '
        'entropy_price coordinated schedule_clock reset_joint reset_scale local_reset pulses').split()
JOBS=['checks/'+n for n in CHECKS]+[
    'experiments/replay','checks/archive_bound','checks/all_schedules','checks/triad',
    'experiments/triad_null','checks/completion','experiments/clock_replay']
TRAIN=['experiments/'+n for n in ['train','triangle_train','capacity','instrument','instrument_diagnostic']]
TRAIN_FILES={'training.json','training.csv','frames.npz','tri_training.json','tri_training.csv',
             'tri_frames.npz','capacity.json','instrument.json','instrument.csv','instrument_frames.npz',
             'instrument_diagnostic.json'}


def stage(dst):
    for sub in ('checks','experiments','data','results','logs'):(dst/sub).mkdir(parents=True)
    for sub in ('checks','experiments'):
        for src in sorted((ROOT/sub).glob('*.py')):shutil.copy2(src,dst/sub/src.name)
    for name in ('gait.npz','README.md'):shutil.copy2(ROOT/'data'/name,dst/'data'/name)


def command(dst,src,limit):
    log=dst/'logs'/(Path(src).name+'.txt')
    args=[sys.executable,'-B',src+'.py']
    flags=subprocess.BELOW_NORMAL_PRIORITY_CLASS if os.name=='nt' else 0
    start=time.monotonic()
    with log.open('x',encoding='utf8') as f:
        with subprocess.Popen(args,cwd=dst,env=ENV,stdout=f,stderr=subprocess.STDOUT,
                              creationflags=flags) as p:
            note=(time.strftime('%FT%T%z'),'PID',p.pid,' '.join(args),'budget',limit,'s')
            print(*note,flush=True)
            with (dst/'logs'/'runs.txt').open('a',encoding='utf8') as ledger:print(*note,file=ledger)
            try:p.wait(timeout=limit)
            finally:
                if p.poll() is None:p.kill();p.wait()
                with (dst/'logs'/'runs.txt').open('a',encoding='utf8') as ledger:
                    print(time.strftime('%FT%T%z'),'PID',p.pid,'exit',p.returncode,file=ledger)
    if p.returncode:
        print(log.read_text('utf8')[-2600:],flush=True)
        raise RuntimeError(str(log))
    print('  done in %.1fs'%(time.monotonic()-start),flush=True)


def main():
    opts=argparse.ArgumentParser(description=__doc__)
    opts.add_argument('--train',action='store_true',help='Also regenerate network tables and diagnostics')
    a=opts.parse_args()
    dst=ROOT/'work'/('reproduction-'+datetime.datetime.now().strftime('%Y%m%d-%H%M%S-%f'))
    print('All outputs under',dst,flush=True)
    stage(dst)
    start=time.monotonic()
    for task in JOBS+(TRAIN if a.train else []):
        left=int((3600 if a.train else 1200)-(time.monotonic()-start))
        if left<=0:raise TimeoutError('Reproduction time budget')
        command(dst,task,min(1200 if task in TRAIN else 450,left))
    expected={p.name for p in (ROOT/'results').iterdir() if p.suffix in {'.json','.csv','.npz'}}
    if not a.train:expected-=TRAIN_FILES
    created={p.name for p in (dst/'results').iterdir()}
    assert created==expected,(expected-created,created-expected)
    results(dst,a.train)
    print('Verified',len(created),'generated artifacts in',round(time.monotonic()-start,1),'s',flush=True)

if __name__=='__main__':main()
