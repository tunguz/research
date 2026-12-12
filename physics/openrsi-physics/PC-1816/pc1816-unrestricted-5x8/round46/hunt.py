"""Discovery runs over the exceptional strata. Solver outcomes are not proofs."""
import argparse
from collections import Counter
from concurrent.futures import ProcessPoolExecutor
from functools import partial
from time import monotonic
from itertools import product
import json
from exceptional import Exceptional,proof
from sweep import save


def tasks():
    def settings(n):
        return [[3]*(n-a-b)+[4]*a+[5]*b for a,b in product((0,1),repeat=2)]
    for m,n in [(4,11),(5,8),(6,7)]:
        for a,b in product(settings(m),settings(n)):
            for kind in ["planes","copies","mixed"]:
                yield a,b,kind


def hunt(task,seconds,target):
    a,b,kind=task
    start=monotonic()
    sat=Exceptional(a,b,kind=kind)
    rec=[]
    turns=0
    def finish(status):
        return dict(profile=[a,b],kind=kind,status=status,turns=turns,
                    words=sat.counts["alice_word"]+sat.counts["bob_word"],
                    seconds=round(monotonic()-start,4),records=rec)
    try:
        while len(rec)<target:
            left=seconds-(monotonic()-start)
            if left<=0:
                return finish("time")
            result=sat.solve(left)
            if result is None:
                return finish("time")
            if not result:
                return finish("solver-unsat")
            turns+=1
            m=sat.decode()
            if sat.separate_words(32):
                continue
            how,cert,pins=proof(m)
            rec.append(dict(mask=m,gram=sat.evidence(),representatives=sat.representatives(),
                            turn=turns,decision=how,certificate=cert,pins=len(pins)))
            if not pins:
                return finish("pending")
            sat.cut(pins,how)
        return finish("target")
    finally:
        sat.cnf.delete()


def main():
    ap=argparse.ArgumentParser()
    ap.add_argument("--workers",type=int,default=14)
    ap.add_argument("--seconds",type=float,default=10)
    ap.add_argument("--target",type=int,default=24)
    ap.add_argument("--log",required=True)
    ap.add_argument("--out",default="runs/hunt.json.gz")
    args=ap.parse_args()
    options=dict(seconds=args.seconds,target=args.target)
    runs=[]
    with open(args.log,"x") as log,ProcessPoolExecutor(args.workers) as pool:
        for r in pool.map(partial(hunt,**options),tasks()):
            runs.append(r)
            log.write(json.dumps(r,separators=(",",":"))+"\n")
            log.flush()
            if len(runs)%12==0:
                print(len(runs),Counter(o["status"] for o in runs),
                      Counter(x["decision"] for o in runs for x in o["records"]),flush=True)
    save(args.out,dict(options=options,runs=runs))


if __name__=="__main__":
    main()
