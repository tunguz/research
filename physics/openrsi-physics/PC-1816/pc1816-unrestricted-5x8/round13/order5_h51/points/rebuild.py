#!/usr/bin/env python3
"""Rebuild one numerical pair graph or repeat the archived 829-point viability screen."""
import argparse
import json
import os
import sys
from functools import reduce
from itertools import combinations, product
from operator import or_
from pathlib import Path

for option in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "VECLIB_MAXIMUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[option]="1"
import numpy as np

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
sys.path.insert(0,str(ROOT/"round11/order5_m6"))
import phaseA_order5_scan_r11 as scan

def config(matrix):
    rays,settings,nb=scan.build_FH5("H_5_1",matrix)
    if nb!=6:raise ValueError("six distinct bases required")
    return scan.PC.build_mc_r8(rays,settings,max_exact=12000)

def recover(mc):
    cone=scan.PC.make_cone_safe(mc)
    if all(cone.in_K(m) for m in mc.rset_masks):return "live_I",None
    result=scan.E.solve_W_active(mc,objective_D=None,max_rounds=30,batch_add=16,tol=1e-9)
    if not result["feasible"]:return "W_empty",None
    g=(result["G"]+result["G"].conj().T)/2
    g/=np.trace(g).real
    if not scan.E.check_in_W(mc,g,tol=1e-9)[0]:return "W_empty",None
    return "live_W_only",[[[x.real.hex(),x.imag.hex()] for x in row] for row in g]

def generate(mc,state,use_cycles):
    words=list(product(range(3),repeat=6))
    labels={w:i for i,w in enumerate(words)}
    rot=[labels[(w[0],w[-1],*w[1:5])] for w in words]
    elig=[]; rays=[]
    for word in words:
        rayset={mc.settings[k][a] for k,a in enumerate(word)}
        rays.append(rayset)
        elig.append(reduce(or_,(mc.ray_elig[r] for r in rayset),0))
    oracle=scan.PC.make_cone_safe(mc,G=state)
    graph=[0]*729
    done=set()
    for a,b in combinations(range(729),2):
        if use_cycles and (a,b) in done:continue
        pairs={(a,b)}
        if use_cycles:
            v,w=a,b
            for _ in range(4):
                v,w=rot[v],rot[w]
                pairs.add((min(v,w),max(v,w)))
            done.update(pairs)
        allowed=elig[a]&elig[b]
        for r in rays[a]&rays[b]:
            allowed &= ~(mc.ray_elig[r]&((1<<mc.nl)-1))
        if not oracle.feasible(allowed):
            for v,w in pairs:
                graph[v]|=1<<w
                graph[w]|=1<<v
    return b"".join(row.to_bytes(92,"little") for row in graph)

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    mode=ap.add_mutually_exclusive_group(required=True)
    mode.add_argument("--rescan",action="store_true",help="write all 829 numerical classifications and full marginals to JSON Lines")
    mode.add_argument("--index",type=int,help="build the full pair graph for the chosen stored input")
    ap.add_argument("--marginal",choices=("fresh","diagonal","I/3"))
    ap.add_argument("--output",type=Path,required=True)
    args=ap.parse_args()
    grid=scan.make_test_grid("H_5_1")
    if args.rescan:
        with args.output.open("w") as log:
            for i,(_,category,label,U) in enumerate(grid):
                status,g=recover(config(U))
                print(json.dumps(dict(index=i,category=category,label=label,status=status,marginal=g)),file=log,flush=True)
        return
    inputs=json.loads((HERE/"inputs.json").read_text())
    record=next(r for r in inputs if r["index"]==args.index)
    _,_,label,U=grid[args.index]
    if label!=record["label"]:raise ValueError("historical seed identity mismatch")
    mode=args.marginal or ("I/3" if record["status"]=="live_I" else "fresh")
    if mode=="fresh":
        h=record["recomputed_marginal_hex"]
        if h is None:raise ValueError("use I/3 for this point")
        g=np.array([[complex(float.fromhex(x),float.fromhex(y)) for x,y in row] for row in h])
    else:
        if (mode=="I/3")!=(record["status"]=="live_I"):raise ValueError("wrong marginal label")
        g=np.diag(record["diagonal_weights"])
    args.output.write_bytes(generate(config(U),g,mode!="fresh"))

if __name__=="__main__":main()
