"""Compile the Volume IX monograph PDF from its editable LaTeX source."""
import sys, subprocess, argparse, shutil, os, re
from pathlib import Path
root = Path(__file__).resolve().parent
dest = root
work = root/'build'
temp = root.parent/'tmp'
job = 'main'

def main():
    os.chdir(root)
    for d in (dest, work, temp): d.mkdir(exist_ok=True, parents=True)
    os.environ.update(TMP=str(temp),TEMP=str(temp),TMPDIR=str(temp))
    pars = argparse.ArgumentParser(description=__doc__)
    pars.add_argument('--render',action='store_true')
    args = pars.parse_args()
    if not shutil.which('pdflatex'):raise RuntimeError('Requires pdfLaTeX. See REPRODUCE.md.')
    call = ['pdflatex','-interaction=nonstopmode','-file-line-error','-halt-on-error','-no-shell-escape',
            '-jobname='+job,'-output-directory=build','main.tex']
    prev = None
    for i in range(1,6):
        path = work/f'pass{i}.txt'
        with path.open('wb') as f:
            proc = subprocess.run(call, stdout=f, stderr=subprocess.STDOUT, timeout=120)
        report = path.read_text(encoding='utf8',errors='replace')
        if proc.returncode:
            print(report[-2200:])
            sys.exit(proc.returncode)
        aux = tuple((work/(job+ext)).read_bytes() for ext in ['.aux','.out'])
        print('Pass',i,report[report.rfind('Output written'):].strip().split('Transcript')[0].strip(),flush=True)
        if prev==aux and 'Rerun' not in report:break
        prev=aux
    else: raise RuntimeError('References did not settle in five passes.')
    lines=(work/(job+'.log')).read_text(encoding='utf8',errors='replace').splitlines()
    warnings=[line for line in lines if re.search('Missing character|Overfull|Warning|Underfull|not found',line)]
    if warnings: print('\n'.join(warnings))
    if any(re.search('Missing character|undefined|multiply defined|not found',v) for v in warnings):
        raise RuntimeError('Unresolved references or missing content.')
    pdf=dest/(job+'.pdf')
    shutil.copyfile(work/pdf.name,pdf)
    if args.render:
        preview=temp/'pdfs'
        preview.mkdir(exist_ok=True,parents=True)
        subprocess.run(['pdftoppm','-scale-to','1250','-png',str(pdf),str(preview/'page')],check=True,timeout=180)

if __name__=='__main__': main()
