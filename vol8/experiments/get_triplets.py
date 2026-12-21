"""Numeric test annotations only, for noncommercial academic research under
the Adobe Research License. Keep the accompanying notices with local copies.
See https://huggingface.co/datasets/sywang/tpips-odd-one-out and tpips-2afc.
"""
from pathlib import Path
import requests
ROOT=Path(__file__).resolve().parents[1]
SOURCES=(('odd-one-out','test_split.jsonl',1853440),('2afc','annotations.jsonl',858514))
def main():
    for kind,name,size in SOURCES:
        folder=ROOT/'data'/('tpips-'+kind)
        folder.mkdir(parents=True,exist_ok=True)
        for f,n in (('LICENSE',2308),(name,size)):
            dest=folder/f
            if not dest.is_file():
                url=f'https://huggingface.co/datasets/sywang/tpips-{kind}/resolve/main/{f}'
                with requests.get(url,timeout=25,stream=True) as r:
                    r.raise_for_status()
                    data=r.raw.read(n+1,decode_content=True)
                    if len(data)!=n:raise ValueError(f'Archive version mismatch {kind}/{f}')
                with dest.open('xb') as out:out.write(data)
            if dest.stat().st_size!=n:raise ValueError(dest)
            if f=='LICENSE' and 'ADOBE RESEARCH LICENSE' not in dest.read_text(encoding='utf8'):
                raise ValueError('Check terms before continuing')
            print(kind,f,n)
if __name__=='__main__':main()
