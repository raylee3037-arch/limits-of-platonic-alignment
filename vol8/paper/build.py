"""Build the Volume VIII monograph PDF from its editable LaTeX source. Run with --figures
to update the bundled vector figures, or with --render for page previews.
"""
import sys,subprocess,argparse,shutil,os,re
from pathlib import Path
root=Path(__file__).resolve().parent
dest=root
work=root/'build'
job='main'
os.chdir(root)
work.mkdir(exist_ok=True)
dest.mkdir(exist_ok=True,parents=True)

def main():
    a=argparse.ArgumentParser()
    a.add_argument('--figures',action='store_true')
    a.add_argument('--render',action='store_true')
    args=a.parse_args()
    if args.figures:subprocess.run([sys.executable,'-B','figures.py'],check=True,timeout=50)
    if not shutil.which('pdflatex'):raise RuntimeError('Requires pdflatex, see README.')
    call=['pdflatex','-interaction=nonstopmode','-file-line-error','-halt-on-error','-no-shell-escape',
           '-jobname='+job,'-output-directory=build','main.tex']
    prev=None
    for i in range(1,6):
        log=work/f'pass{i}.txt'
        with log.open('wb') as f:a=subprocess.run(call,stdout=f,stderr=subprocess.STDOUT,timeout=120)
        if a.returncode:
            print(log.read_text(encoding='utf8',errors='replace')[-2000:])
            sys.exit(a.returncode)
        s=log.read_text(encoding='utf8',errors='replace')
        aux=tuple((work/(job+ext)).read_bytes() for ext in ['.aux','.out'])
        print('Pass',i,s[s.rfind('Output written'):].strip().split('Transcript')[0].strip(),flush=True)
        if prev==aux and 'Rerun' not in s:break
        prev=aux
    else:raise RuntimeError('References did not settle in five passes.')
    warnings=[v for v in s.splitlines() if re.search('Missing character|Overfull|Warning|Underfull|not found',v)]
    if warnings: print('\n'.join(warnings))
    if any(re.search('Missing character|undefined|multiply defined|not found',v) for v in warnings):
        raise RuntimeError('Unresolved references or missing content.')
    pdf=dest/(job+'.pdf')
    shutil.copyfile(work/pdf.name,pdf)
    if args.render:
        preview=root.parent/'tmp'/'pdfs'
        preview.mkdir(exist_ok=True,parents=True)
        subprocess.run(['pdftoppm','-scale-to','1100','-png',str(pdf),str(preview/'page')],check=True,timeout=180)

if __name__=='__main__': main()
