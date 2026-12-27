"""Fresh inverse and exterior proofs. No former calculation is staged or executed."""
from concurrent.futures import ThreadPoolExecutor
import argparse
import csv
from fractions import Fraction as F
from hashlib import sha256
import json
import lzma
import os
from pathlib import Path
import shutil
import subprocess as sp
import sys
import tempfile
from time import monotonic

HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[1]
sys.path.insert(0,str(HERE/'finite'))
from construct import CONFIG, RAW, make_tables, coordinates, need

START=monotonic()
FLAGS=['-std=c++20','-O3','-Wall','-Wextra','-pthread','-fsanitize=undefined',
       '-fsanitize-trap=undefined']


def log(*s):
    print(f'[{monotonic()-START:.1f}s]',*s,flush=True)


def digest(path):
    with path.open('rb') as src:
        h=sha256()
        while block:=src.read(4<<20):
            h.update(block)
        return h.hexdigest()


def dump(path,d):
    path.write_text(json.dumps(d,indent=2,sort_keys=True)+'\n')


def py(file,*params,output=None,env=None):
    cmd=[sys.executable,'-B',HERE/file,*map(str,params)]
    if output:
        with output.open('xb') as f:
            sp.run(cmd,check=True,stdout=f,env=env)
    else:
        sp.run(cmd,check=True,env=env)


def record(folder,name,target):
    """Compare the two independent product passes, including every cost term."""
    M,N,H,n,height=CONFIG[name]
    ids=coordinates(name)
    orig=folder/'columns.csv'
    a=csv.reader(orig.read_text().splitlines())
    b=csv.reader((folder/'rows.csv').read_text().splitlines())
    need(next(a)==('i,field,m,n,part,p,mass,H,den,product,compression,matrix'.split(',')),'format')
    peak=F(0)
    for k,(row,other,coord) in enumerate(zip(a,b,ids[:n],strict=True)):
        i,f,m,j,c,p,mass,h,den,d,e,u=map(int,row)
        need(i==k and (f,m,j,c)==tuple(coord) and h==H[f-1],'input key')
        need(12<=p<=42 and 0<mass<2**31 and den==h*(1<<(p+50)),'scales')
        need([i,p,mass,den,d,e,u]==list(map(int,other)),'product disagreement')
        need(min(d,e,u)>=0 and d+e+u<den,'defect')
        defect=F(d+e+u,den)
        if defect>peak:
            peak,at=defect,k
    need(peak>0,'empty result')
    compressed=target/(name+'.csv.xz')
    compressed.write_bytes(lzma.compress(orig.read_bytes()))
    need(lzma.decompress(compressed.read_bytes())==orig.read_bytes(),'packing')
    files=['index.i32','stencil.i64','reflect.i64','scalar.i64','operator.i64',
           'error.i64','candidate.i32','columns.csv','rows.csv']
    hashes={p:digest(folder/p) for p in files}
    stats=json.loads((folder/'stats.json').read_bytes())
    need(0<stats['dot_bound']<2**63 and stats['products']>0,'product statistics')
    return dict(columns=n,output_rows=height,low_defect=str(peak),maximum_index=at,
                ledger=digest(compressed),inputs_and_outputs=hashes,stats=stats,
                independent_row_comparisons=n)


def compile_kernels(work):
    for k in ('lines','certify','rows'):
        sp.run(['clang++',*FLAGS,HERE/'finite'/(k+'.cpp'),'-o',work/k],check=True)


def products(work,dest,name,jobs,tables):
    folder=work/name
    log(name,'searching for integer witnesses')
    py('finite/proposal.py',name,folder,env={**os.environ,'VECLIB_MAXIMUM_THREADS':str(jobs),
                                             'OPENBLAS_NUM_THREADS':str(jobs)})
    log(name,'checking columns')
    with (folder/'stats.json').open('xb') as f:
        sp.run([work/'certify',name,folder,str(jobs)],check=True,stdout=f)
    log(name,'checking rows')
    with (folder/'rows.csv').open('xb') as f:
        sp.run([work/'rows',name,folder,str(jobs)],check=True,stdout=f)
    r=record(folder,name,dest/'finite')
    r['tables']=tables
    return r


def direct(work,dest,jobs):
    log('begin undifferenced rational check')
    py('oracle/full.py','--jobs',jobs,'--work',work,'--write','--output',dest/'oracle')
    py('oracle/controls.py','--work',work,output=dest/'oracle/controls.json')
    py('oracle/products.py',output=dest/'oracle/products.json')
    log('direct check complete')


def bind(records,dest):
    for name in CONFIG:
        direct=json.loads((dest/'oracle'/(name+'.json')).read_text())
        r=records[name]
        for key in ('operator','error'):
            need(r['inputs_and_outputs'][key+'.i64']==direct[key],key+' changed')
        need(r['columns']*r['output_rows']==direct['outputs'] and
             direct['status']=='PASS_ALL_DIRECT','rational coverage')
    dump(dest/'finite/certificate.json',dict(status='PASS_BOTH_DIRECTIONS',systems=records,
                                           native_flags=FLAGS))


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--work',type=Path,help='new scratch directory, at least 40 GiB free')
    ap.add_argument('--jobs',type=int,default=16,help='native threads')
    ap.add_argument('--oracle-jobs',type=int,default=12,help='concurrent Python workers')
    ap.add_argument('--operators-only',action='store_true',help='skip refined table and nonlinear corollary')
    args=ap.parse_args()
    need(0<args.jobs<=64 and 0<args.oracle_jobs<=128 and sys.byteorder=='little','environment')
    if args.work:
        work=args.work.resolve()
        work.mkdir(parents=True,exist_ok=False)
    else:
        (ROOT/'tmp').mkdir(exist_ok=True)
        work=Path(tempfile.mkdtemp(dir=ROOT/'tmp',prefix='rt-fresh-'))
    dest=work/'results'
    log('workspace',work)
    for s in ('finite','oracle','exterior','join'):
        (dest/s).mkdir(parents=True)
    compile_kernels(work)
    tables={}
    for name in ('sharp','primary'):
        log(name,'building from',RAW)
        folder=work/name
        folder.mkdir()
        tables[name]=make_tables(name,folder)
        sp.run([work/'lines',name,folder,str(args.jobs)],check=True)
    with ThreadPoolExecutor(max_workers=1) as pool:
        other=pool.submit(direct,work,dest,args.oracle_jobs)
        records={name:products(work,dest,name,args.jobs,tables[name]) for name in ('sharp','primary')}
        log('independent exterior')
        py('exterior/build.py','--workers',args.jobs,'--output',dest/'exterior','--sanitize')
        other.result()
    bind(records,dest)
    log('joining the operators')
    py('join/controls.py')
    py('join/check.py','--root',dest,'--out',dest/'join/certificate.json',
       *(['--operators-only'] if args.operators_only else []))
    log('PASS_FRESH_STAGE1_OPERATORS',dest)


if __name__=='__main__':
    main()
