"""Discovery only. Recheck rounded loss certificates before saving."""
import argparse
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
import gzip
import json
from pathlib import Path
import sys
from orbits import mask

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parents[1]/"round44"))
import loss


def propose(job):
    import dual,conditional
    form,key=job
    m=mask(form,key)
    a,b,z=m["alice"],m["bob"],loss.forbidden(m)
    for kind,discovery,replay in (("joint",dual.propose,loss.verify),
                                  ("conditional",conditional.propose,loss.verify_conditional)):
        p=discovery(a,b,z)
        if p:
            return [form,key,kind,str(replay(a,b,z,p)),p]
    return [form,key,"unknown"]


if __name__=="__main__":
    ap=argparse.ArgumentParser()
    ap.add_argument("form",choices=("fork","long"))
    ap.add_argument("keys",type=Path)
    ap.add_argument("log",type=Path)
    ap.add_argument("--workers",type=int,default=8)
    ap.add_argument("--pack",action="store_true")
    args=ap.parse_args()
    old={r[1]:r for r in map(json.loads,args.log.read_text().splitlines())} if args.log.exists() else {}
    keys=args.keys.read_text().splitlines()
    tasks=[(args.form,c) for c in keys if c not in old]
    print(args.form,len(keys),"classes,",len(tasks),"new",flush=True)
    with ProcessPoolExecutor(args.workers) as pool, args.log.open("a") as log:
        for i,r in enumerate(pool.map(propose,tasks)):
            print(json.dumps(r,separators=(",",":")),file=log,flush=True)
            old[r[1]]=r
            if (i+1)%500==0:
                print(i+1,"done",flush=True)
    data=[old[c] for c in keys]
    print(Counter(r[2] for r in data),flush=True)
    if args.pack:
        with (HERE/(args.form+".json.gz")).open("wb") as f:
            with gzip.GzipFile(fileobj=f,filename="",mode="wb",mtime=0) as out:
                out.write(json.dumps(data,separators=(",",":")).encode())
