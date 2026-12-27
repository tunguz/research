"""Regenerate GMP nodal charges on all distinct positive prefix and clock proposals."""
from atlas import HERE,RAW,check,groups,schedule,dump
import gzip,json,subprocess,multiprocessing
from hashlib import sha256
from pathlib import Path
import argparse


def begin(producer,root):
    global worker,tree
    tree=root
    worker=subprocess.Popen([producer],stdin=subprocess.PIPE,stdout=subprocess.PIPE)


def price(job):
    path,v=job
    data=gzip.decompress((tree/path).read_bytes())
    worker.stdin.write(f'{len(data)} {v.numerator} {v.denominator}\n'.encode()+data)
    worker.stdin.flush()
    answer=list(map(int,worker.stdout.readline().split()))
    check(len(answer)==8 and answer[0]==145 and min(answer[1:])>=0,path)
    return [path,sha256(data).hexdigest(),str(v),answer[1:]]


def build(w,raw,jobs,gmp):
    w.mkdir(parents=True,exist_ok=False)
    flags=[] if not gmp else ['-isystem',gmp/'include',f'-L{gmp}/lib',f'-Wl,-rpath,{gmp}/lib']
    subprocess.run(['clang++','-std=c++20','-O3',*flags,HERE/'nodes.cpp','-o',w/'nodes',
                    '-lgmpxx','-lgmp'],check=True)
    atlas=groups(raw)
    dump(w/'groups.json',atlas)
    jobspec=schedule(atlas)
    with multiprocessing.get_context('fork').Pool(jobs,begin,(w/'nodes',raw)) as pool:
        with (w/'nodes.partial').open('w') as f:
            for i,row in enumerate(pool.imap(price,jobspec,4),1):
                f.write(json.dumps(row,separators=(',',':'))+'\n')
                if i%2000==0:print('positive proposals',i,flush=True)
    (w/'nodes.partial').rename(w/'nodes.jsonl')
    print('PASS nodal products',len(jobspec),flush=True)


if __name__=='__main__':
    p=argparse.ArgumentParser()
    p.add_argument('--out',type=Path,required=True)
    p.add_argument('--raw',type=Path,default=RAW)
    p.add_argument('--jobs',type=int,default=20)
    p.add_argument('--gmp',type=Path)
    a=p.parse_args()
    build(a.out.resolve(),a.raw.resolve(),a.jobs,a.gmp.resolve() if a.gmp else None)
