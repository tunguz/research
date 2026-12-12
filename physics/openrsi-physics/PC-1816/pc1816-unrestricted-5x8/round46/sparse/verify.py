"""Full exact replay for 2C10+C16 and 3C10+3P3. See PROOF.md."""
import argparse
from concurrent.futures import ProcessPoolExecutor
from collections import Counter
from fractions import Fraction
from pathlib import Path
from tempfile import TemporaryDirectory
import gzip,json,os,subprocess,sys
from batch import run
from orbits import canonical,require,mask
from structure import classify

ROOT=Path(__file__).resolve().parent
sys.path.insert(0,str(ROOT.parents[1]/"round44"))
import loss

STATS={"long":(141794,1091330671,9514,1162,24,1138,Fraction(351,250000)),
       "fork":(56936,768082350,94217,2142,26,2116,Fraction(43,250000))}


def validate(record):
    form,key,kind,bound,cert=record
    m=mask(form,key)
    check={"conditional":loss.verify_conditional,"joint":loss.verify}[kind]
    v=check(m["alice"],m["bob"],loss.forbidden(m),cert)
    require(v>0 and str(v)==bound,"bad lower bound")
    return v


def encode(item):
    form,line=item
    return canonical(form,line.decode())


def replay(form,binary,workers):
    expected=STATS[form]
    records=json.loads(gzip.decompress((ROOT/(form+".json.gz")).read_bytes()))
    keys={row[1] for row in records}
    require(len(keys)==len(records)==expected[3] and all(r[0]==form for r in records),
            "bad record list")
    counts=Counter(r[2] for r in records)
    if binary:
        stats,lines=run(binary,form,workers)
        require(stats==expected[:3],"unexpected search totals")
        with ProcessPoolExecutor(workers) as pool:
            found=set(pool.map(encode,((form,line) for line in lines),chunksize=512))
        require(found==keys,"canonical classes disagree")
        print("PASS",form,stats,"covering",len(keys),"classes",flush=True)
    with ProcessPoolExecutor(workers) as pool:
        floor=min(pool.map(validate,records,chunksize=16))
    require((counts["joint"],counts["conditional"],floor)==expected[4:],"dual totals")
    print("PASS",form,dict(counts),"positive loss certificates, minimum",floor,flush=True)


if __name__=="__main__":
    ap=argparse.ArgumentParser()
    ap.add_argument("--workers",type=int,default=min(12,os.cpu_count() or 1))
    ap.add_argument("--certificates",action="store_true",help="omit regeneration of partitions")
    args=ap.parse_args()
    classify()
    with TemporaryDirectory() as folder:
        binary=None
        if not args.certificates:
            binary=Path(folder)/"enumerate"
            subprocess.run([os.environ.get("CXX","c++"),"-O3","-std=c++17",
                            ROOT/"enumerate.cpp","-o",binary],check=True)
        for name in ("long","fork"):
            replay(name,binary,args.workers)
