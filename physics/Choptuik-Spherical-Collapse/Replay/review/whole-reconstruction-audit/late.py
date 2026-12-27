"""Restart both signed computations at the independent integer node streams."""
import argparse
from hashlib import file_digest
import json
from pathlib import Path
import shutil,subprocess,sys

ROOT=Path(__file__).resolve().parents[2]
R=ROOT/'review'
P=R/'positive-reconstruction'
N=R/'negative-independent'


def run(*args,stdout=None):
    print('+',*args,flush=True)
    subprocess.run(args,check=True,cwd=ROOT,stdout=stdout)


def py(script,*args,site=False,stdout=None):
    run(sys.executable,'-E','-B',*(() if site else ('-S',)),script,*args,stdout=stdout)


def digest(file):
    with file.open('rb') as f:
        return file_digest(f,'sha256').hexdigest()


def pin(file,expected):
    if digest(file)!=expected:
        raise ValueError('Digest mismatch '+str(file))


def negative(src,w,jobs):
    info=json.loads((N/'certificate.json').read_bytes())
    pin(src/'negative.ndjson',info['rebuild_sha256']['negative.ndjson'])
    shutil.copyfile(src/'negative.ndjson',w/'negative.ndjson')
    py(N/'inputs.py','--raw','tmp','--jobs',jobs)
    py(N/'defects.py',w/'defects.json',w/'negative.ndjson','--jobs',jobs,'--raw','tmp')
    run('clang++','-std=c++20','-O3','-ffp-contract=off',N/'ranges.cpp','-lz','-o',w/'ranges_gen')
    run(w/'ranges_gen',ROOT/'tmp',w/'ranges','all',jobs)
    py(N/'run.py','--work',w,'--jobs',jobs)
    for f,args,site in [('moving',['tmp',w],True),('early',[],False),('collect',[w],False)]:
        name=f if f!='collect' else 'certificate'
        with (w/(name+'.json')).open('xb') as out:
            py(N/(f+'.py'),*args,site=site,stdout=out)
        pin(w/(name+'.json'),digest(N/(name+'.json')))
    print('PASS negative from independent products')


def positive(src,w,turn,jobs,gmp):
    info=json.loads((P/'certificate.json').read_bytes())
    (w/'products').mkdir()
    for item in ('products/groups.json','products/nodes.jsonl'):
        pin(src/item,info['sha256'][item])
        shutil.copyfile(src/item,w/item)
    sys.path.insert(0,str(P))
    from rebuild import downstream,compare
    downstream(w,turn,jobs,['--gmp',gmp.resolve()])
    compare(w)
    g=gmp.resolve()
    run('clang++','-std=c++20','-O3','-isystem',g/'include',f'-L{g}/lib',
        f'-Wl,-rpath,{g}/lib',P/'nodes.cpp','-o',w/'products/nodes','-lgmpxx','-lgmp')
    py(P/'test_sweep.py','--work',w,'--turn',turn)
    py(P/'test_proposals.py','--work',w)
    print('PASS positive from independent products')


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('sign',choices=['positive','negative'])
    p.add_argument('--out',type=Path,required=True)
    p.add_argument('--jobs',type=int,default=12)
    p.add_argument('--source',type=Path)
    p.add_argument('--turn',type=Path,default=ROOT/'tmp/turn-reconstruction/all')
    p.add_argument('--gmp',type=Path,default=ROOT.parent/'h3-ffmpeg')
    a=p.parse_args()
    w=a.out.resolve()
    w.mkdir(parents=True,exist_ok=False)
    if a.sign=='positive':
        positive(a.source or ROOT/'tmp/positive-reconstruction/rerun',w,
                 a.turn.resolve(),str(a.jobs),a.gmp)
    else:
        negative(a.source or ROOT/'tmp/negative-independent/clean',w,str(a.jobs))
