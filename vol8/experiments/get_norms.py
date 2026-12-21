"""Download just the two public numeric archives, no pictures or videos."""
from pathlib import Path
import requests
ROOT = Path(__file__).resolve().parents[1]
FILES = {
    'BehaviorBasedModels.mat':('d5j3h','un356',814180,b'MATLAB 5.0 MAT-file'),
    'Overall_Ratings.xlsx':('smk25','jfsw4',801405,b'PK\x03\x04'),
}
def check(name,data):
    _,_,size,prefix=FILES[name]
    if len(data)!=size or not data.startswith(prefix):
        raise ValueError(f'{name} does not match the archived format or size. Check OSF version 1.')
def main():
    (ROOT/'data').mkdir(exist_ok=True)
    for name,(project,slug,*_) in FILES.items():
        dest=ROOT/'data'/name
        if dest.is_file():
            check(name,dest.read_bytes())
            print(project,name,'local file present')
            continue
        url=f'https://osf.io/download/{slug}/'
        with requests.get(url,timeout=40) as r:
            r.raise_for_status()
            check(name,r.content)
            with dest.open('xb') as fh:fh.write(r.content)
        print(project,name,url)
if __name__=='__main__':main()
