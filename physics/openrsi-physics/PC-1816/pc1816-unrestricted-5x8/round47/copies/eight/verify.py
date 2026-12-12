#!/usr/bin/env python3
"""Enumerate one repeated Bob direction and verify exact quantum obstructions."""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from tempfile import TemporaryDirectory
from collections import Counter
import gzip
import json
import os
import subprocess
import sys
import argparse
from cases import must, reduce_cases, support, parse, key, completions
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parents[2]/"round44"))
import loss


def enumerate_cases(binary,workers,minimum):
    def job(i):
        p = subprocess.run([binary,str(i),str(workers),str(minimum)],capture_output=True,
                           text=True,check=True)
        stats = tuple(map(int,p.stderr.split()[2::2]))
        return stats,p.stdout.splitlines()
    with ThreadPoolExecutor(workers) as pool:
        batches = list(pool.map(job,range(workers)))
    lines = [line for _,L in batches for line in L]
    stats = (batches[0][0][0],)+tuple(sum(s[i] for s,_ in batches) for i in range(1,4))
    must(all(s[0]==stats[0] for s,_ in batches) and stats[-1]==len(lines),"batch counts")
    print("PASS enumeration",minimum,stats,flush=True)
    return lines


def check(keys,file):
    data=json.loads(gzip.decompress((HERE/file).read_bytes()))
    must(len(data)==len(keys),"archive length")
    counts=Counter()
    floors=[]
    for k,(kind,record) in zip(keys,data):
        m=support(k)
        method={"joint":loss.verify,"conditional":loss.verify_conditional}[kind]
        floors.append(method(m["alice"],m["bob"],loss.forbidden(m),record))
        counts[kind]+=1
    print("PASS",dict(counts),"least positive sum",min(floors),flush=True)


if __name__=="__main__":
    ap=argparse.ArgumentParser()
    ap.add_argument("--workers",type=int,default=min(12,os.cpu_count() or 1))
    ap.add_argument("--export",type=Path, help="directory for optional numerical discovery")
    ap.add_argument("--quick",action="store_true",help="use archived one-cycle projections")
    args=ap.parse_args()
    must(args.workers>0,"workers")
    with TemporaryDirectory() as tmp:
        binary=Path(tmp)/"cover"
        subprocess.run([os.environ.get("CXX","c++"),"-O3","-std=c++17",
                        HERE/"whole.cpp","-o",binary],check=True)
        lines=enumerate_cases(binary,args.workers,2)
        keys=reduce_cases(lines)
        must(len(lines)==1463 and len(keys)==347,"two-cycle count")
        if args.export:
            (args.export/"two.json").write_text(json.dumps(keys))
        check(keys,"loss.json.gz")

        templates = (HERE/"one.txt").read_text().splitlines()
        must(len(templates)==len(set(templates))==140,"projection count")
        if args.quick:
            print("Using archived projections. The one-cycle search was skipped.",flush=True)
        else:
            triples=enumerate_cases(binary,args.workers,3)
            projections=sorted({" ".join(line.split()[:3]) for line in triples})
            must(len(triples)==576 and templates==projections,"projections")
        # Regenerate the covers allowing complete inputs of size three or more.
        p=subprocess.run([binary,"lift"],input="".join(t+"\n" for t in templates),
                         capture_output=True,text=True,check=True)
        leaves=p.stdout.splitlines()
        one=set()
        for line in leaves:
            a,x,b=parse(line)
            for g in completions(a,x,b):
                one.add(key(a,x,g))
        must((len(leaves),len(one))==(576,176),"one-cycle lift count")
        print("PASS full Bob lift",len(leaves),"leaves",len(one),"keys")
        if args.export:
            (args.export/"one.json").write_text(json.dumps(sorted(one)))
        check(sorted(one),"one.json.gz")
