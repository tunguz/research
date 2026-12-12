"""Optional SDP discovery after deterministic coarse graining of the masks."""
import argparse
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path
import json
import gzip
import sys
import warnings
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/"round44"))
import loss
from compress import collapse


def strengthen(task):
    import dual, conditional
    warnings.filterwarnings('ignore', message='Solution may be inaccurate')
    k,raw=task
    small,maps=collapse(raw)
    for mode,m in [("merge",small)]+([("direct",raw)] if small!=raw else []):
        A,B,Z=m["alice"],m["bob"],loss.forbidden(m)
        for kind,propose,verify in [("moment",dual.propose,loss.verify),
                                    ("conditional",conditional.propose,loss.verify_conditional)]:
            cert=propose(A,B,Z)
            if cert is not None:
                floor=verify(A,B,Z,cert)
                return [k,mode,kind,str(floor),cert]
    return [k,"unresolved"]


def main():
    from sweep import save
    ap=argparse.ArgumentParser()
    ap.add_argument("--workers",type=int,default=16)
    ap.add_argument("--extra",action="store_true",help="check extensions missing a rank proof")
    ap.add_argument("--log")
    ap.add_argument("--input",default="runs/sweep.json.gz")
    ap.add_argument("--save",default="runs/loss.json.gz")
    args=ap.parse_args()
    if args.extra:
        read=lambda name: json.loads(gzip.decompress(Path("runs",name+".json.gz").read_bytes()))
        known=read("ranks")["extended"]
        extra=[strengthen((f"{k}.{i}",r["mask"]))
               for k,d in enumerate(read("extended")["runs"])
               for i,r in enumerate(d["records"]) if f"{k}.{i}" not in known]
        save("runs/extra.json.gz",extra)
        return
    if not args.log:
        ap.error("provide --log for the primary sweep")
    runs=json.loads(gzip.decompress(Path(args.input).read_bytes()))["runs"]
    tasks=[(k,r["records"][0]["mask"]) for k,r in enumerate(runs) if r["records"]]
    results=[]
    with open(args.log,"x") as f, ProcessPoolExecutor(args.workers) as pool:
        for obj in pool.map(strengthen,tasks):
            f.write(json.dumps(obj,separators=(",",":"))+"\n")
            f.flush()
            results.append(obj)
            if len(results)%100==0 or len(results)==len(tasks):
                print(len(results),sum(len(r)==5 for r in results),"verified",flush=True)
    save(args.save,results)


if __name__=="__main__":
    main()
