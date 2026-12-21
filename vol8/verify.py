"""Read-only consistency checks on the published 014 results. Python 3.10+."""
import json, math, re
from pathlib import Path
if not __debug__:
    raise RuntimeError('Run without -O')
root=Path(__file__).resolve().parent
def read(path):
    return (root/path).read_text(encoding='utf8')

def main():
    for name in ['README.md','Lean.md','REPRODUCE.md']:
        for link in re.findall(r'\]\(([^() ]+)\)',read(name)):
            if link.startswith(('https:','http:','#')):continue
            assert ((root/name).parent/link.split('#')[0]).exists(),link
    src=read('paper/main.tex')
    tex=[read('paper/'+p+'.tex') for p in re.findall(r'\\input\{(.*?)\}',src)]
    figs=set(re.findall(r'\\chart\{[^}]*\}\{([^}]+)\}','\n'.join(tex)))
    assert len(figs)==9
    for f in ['paper/main.pdf',*['paper/figures/'+n+'.pdf' for n in figs]]:
        x=(root/f).read_bytes()
        assert x.startswith(b'%PDF-') and x.rstrip().endswith(b'%%EOF'),f
    report=read('lean-verification.txt')
    units={p.relative_to(root).as_posix() for p in (root/'proof').rglob('*.lean')}
    assert len(units)==66 and set(re.findall(r'^module (.+)$',report,re.M))==units
    decl=set()
    for p in units:
        t=read(p)
        ns=re.search(r'^namespace (\w+)\s*$',t,re.M).group(1)
        decl.update(ns+'.'+name for name in re.findall(
            r'^(?:@\[[^\]]+\]\s*)?(?:theorem|lemma)\s+([^\s(:]+)',t,re.M))
    assert len(decl)==380 and set(re.findall(r"^'([^']+)' (?:depends on|does not depend on any) axioms",report,re.M))==decl
    assert 'sorryAx' not in report
    print('Lean report matches',len(decl),'declaration names in',len(units),'modules.')
    o={f.stem:json.loads(f.read_text(encoding='utf8')) for f in (root/'results').glob('*.json')}
    assert len(o)==31
    d=o['prewrite']
    for expected,actual in zip((15.48187827,16.68490068,20.44669732),d['angles_deg'],strict=True):
        assert math.isclose(expected,actual,abs_tol=1e-7)
    assert math.isclose(d['threshold'],.095004716,abs_tol=1e-8)
    print('Early two-state angle thresholds in degrees:', *[round(x,5) for x in d['angles_deg']])
    for w,v in [('split',(4,16,4)),('cyclic',(7,32,8))]:
        a,b=[o['visibility'][f'{w}-hint-{t}-rand'] for t in ('rewrite','bank')]
        assert (a['peak'],b['peak'],b['post_peak'])==v
        print(w,'rewrite / permanent before / permanent after:',*v)
    q=o['isospectral']
    assert [q[k]['nvalid'] for k in ('locked','mixed')]==[2,8]
    assert [i['rank_mod'] for i in o['frames']['example']]==[17,17,18]
    assert sum(z['leaves'] for z in o['cone']['proof'])==20430
    t=o['triplets']['odd-one-out']['majority']
    assert (t['errors'],t['questions'],t['disagreeing'])==(6082,17538,1887)
    assert o['tables'][0]['tables']==len(o['tables'][0]['clique'])==11
    print('Five-site sign counts: 2 and 8. TPIPS single-table errors: 6082/17538.')
    print('Bundle checks passed. For proof compilation and data reanalysis see REPRODUCE.md.')
if __name__=='__main__':
    main()
