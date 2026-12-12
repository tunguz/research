"""Give each sorted count profile an independent, fixed search budget."""
import argparse
from concurrent.futures import ProcessPoolExecutor
from functools import partial
import gzip
import json
from pathlib import Path
from profile_sat import profiles, search, SHAPES


def run(pair, options):
    return search(*pair, **options)


def save(out, obj):
    with Path(out).open("wb") as f, gzip.GzipFile(filename="", fileobj=f,mode="wb",mtime=0) as z:
        z.write(json.dumps(obj,separators=(",",":"),sort_keys=True).encode())


def main():
    ap=argparse.ArgumentParser()
    ap.add_argument("--seconds",type=float,default=2.)
    ap.add_argument("--workers",type=int,default=20)
    ap.add_argument("--log",required=True)
    ap.add_argument("--save",required=True)
    args=ap.parse_args()
    options=dict(seconds=args.seconds,steps=100,batch=64,target=1,order=False,useful=True)
    tasks=[p for shape in SHAPES for p in profiles(shape)]
    tasks.sort(key=lambda p:(max(p[0]+p[1]),sum(p[0]+p[1]),p))
    runs=[]
    with open(args.log,"x") as f, ProcessPoolExecutor(args.workers) as pool:
        for obj in pool.map(partial(run,options=options),tasks):
            f.write(json.dumps(obj,separators=(",",":"))+"\n")
            f.flush()
            runs.append(obj)
            if len(runs)%250==0 or len(runs)==len(tasks):
                print(len(runs),sum(bool(r["records"]) for r in runs),"sampled",flush=True)
    save(args.save,dict(options=options,runs=runs))


if __name__=="__main__":
    main()
