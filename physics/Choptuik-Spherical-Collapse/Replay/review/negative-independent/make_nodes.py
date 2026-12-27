"""Rebuild nodal bounds over the entire negative schedule from proposal bytes."""
import gzip
import hashlib
import json
from pathlib import Path
from multiprocessing import Pool
from argparse import ArgumentParser
import subprocess
import time

from defects import SCHEDULE, locations, require, RAW


def start(path, root):
    global RUN, TREE
    TREE = root
    RUN = subprocess.Popen([str(path.absolute())], stdin=subprocess.PIPE, stdout=subprocess.PIPE)


def cost(job):
    name,file=job
    h = 250 if name in ("pred","cut") else 500
    beta = 4 if name.isdigit() else 1
    raw = gzip.decompress((TREE/file).read_bytes())
    header = f"{len(raw)} {h} {beta} {int(name=='pred')}\n".encode()
    RUN.stdin.write(header+raw)
    RUN.stdin.flush()
    s = RUN.stdout.readline().split()
    require(len(s)==8, file)
    den = 1<<int(s[0])
    return [file,h,beta,1,hashlib.sha256(raw).hexdigest(),[[int(x),den] for x in s[1:]]]


def main():
    ap = ArgumentParser()
    ap.add_argument("producer", type=Path)
    ap.add_argument("out", type=Path)
    ap.add_argument("--raw", type=Path,default=RAW)
    ap.add_argument("--jobs",type=int,default=12)
    a=ap.parse_args()
    work=[(n,r) for n,k in SCHEDULE.items() for i in range(k) for r in locations(n,i)]
    tmp=a.out.with_suffix(".writing")
    t=time.time()
    with tmp.open("w") as f, Pool(a.jobs,start,(a.producer,a.raw)) as pool:
        for i,val in enumerate(pool.imap(cost,work,chunksize=2),1):
            f.write(json.dumps(val,separators=(',',':'))+"\n")
            if i%200==0 or i==len(work):
                f.flush()
                print(i,len(work),val[0],round(time.time()-t,1),flush=True)
    tmp.replace(a.out)


if __name__=="__main__":
    main()
