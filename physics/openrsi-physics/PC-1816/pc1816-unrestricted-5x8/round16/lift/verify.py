"""Check every cover-preserving weakening of the specified five-by-six finite incidence pattern."""
import os
import subprocess
import sys
from collections import Counter
from importlib.util import module_from_spec, spec_from_file_location
from itertools import product
from pathlib import Path
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
spec = spec_from_file_location("field25", HERE.parent/"control25/verify.py")
field25 = module_from_spec(spec)
spec.loader.exec_module(field25)
popcount = field25.popcount
require = field25.require
ALICE = [0,30,154,384,515]
BOB = [5,2,59,266,188,155]


def minimal_subsets(sets):
    out = []
    for mask in sorted(set(sets),key=lambda x:(popcount(x),x)):
        if not any(mask & old == old for old in out):
            out.append(mask)
    return out


def strategy_masks(zeros):
    bits = {z:1<<i for i,z in enumerate(zeros)}
    masks = set()
    for alice in product(range(3),repeat=5):
        choices = [[sum(bits.get((a,alice[a],b,y),0) for a in range(5)) for y in range(3)]
                   for b in range(6)]
        # Different Bob settings refer to disjoint incidence bits.
        masks.update(map(sum,product(*choices)))
    return masks


def hitting_sets(constraints):
    # Maintain all inclusion-minimal transversals after each new constraint.
    covers = [0]
    for i,clause in enumerate(constraints):
        keep = []
        new = set()
        for mask in covers:
            if mask & clause:
                keep.append(mask)
            else:
                choices = clause
                while choices:
                    b = choices & -choices
                    choices ^= b
                    new.add(mask|b)
        for mask in new:
            certified_bits = 0
            for c in constraints[:i+1]:
                hit = c & mask
                if hit and hit & (hit-1) == 0:
                    certified_bits |= hit
            if certified_bits == mask:
                keep.append(mask)
        covers = keep
    return sorted(covers)


def all_cores(g):
    a = [g.bases[i] for i in ALICE]
    b = [g.bases[j] for j in BOB]
    zeros = sorted((i,x,j,y) for i,bb in enumerate(a) for x,v in enumerate(bb)
                   for j,cc in enumerate(b) for y,w in enumerate(cc) if w in g.neighbours[v])
    masks = strategy_masks(zeros)
    require(len(zeros)==66 and 0 not in masks, "wrong pattern or surviving deterministic strategy")
    forced = {i for i in range(66) if (1<<i) in masks}
    mandatory = [z for i,z in enumerate(zeros) if i in forced]
    optional = [z for i,z in enumerate(zeros) if i not in forced]
    require(len(mandatory)==26 and len(optional)==40, "wrong singleton constraints")
    forced_mask = sum(1<<i for i in forced)
    survivors = [m for m in masks if not m & forced_mask]
    remap = [(1<<i,1<<j) for j,i in enumerate(i for i in range(66) if i not in forced)]
    reduced = [sum(y for x,y in remap if x & m) for m in survivors]
    constraints = minimal_subsets(reduced)
    require(len(reduced)==2917 and len(constraints)==88, "incorrect residual clauses")
    cores = hitting_sets(constraints)
    histogram = Counter(popcount(c)+len(mandatory) for c in cores)
    require(histogram=={46:880,47:4060,48:7068,49:6024,50:3534,51:1584,52:438,53:96,54:21}
            and len(cores)==len(set(cores))==23705, "unexpected cover antichain")
    print(f"66 finite zeros, 26 mandatory; {len(cores)} minimal covering subsets. Sizes: {dict(sorted(histogram.items()))}",flush=True)
    return mandatory,optional,cores


def main():
    mandatory,optional,cores = all_cores(field25.Geometry())
    rows = [f"{len(mandatory)} {len(optional)} {len(cores)}"]
    rows.extend(" ".join(map(str,z)) for z in mandatory+optional)
    rows.extend(map(str,cores))
    with TemporaryDirectory() as scratch:
        exe = Path(scratch)/"check-cores"
        subprocess.run([os.environ.get("CXX","c++"),"-std=c++17","-O3",HERE/"check_cores.cpp","-o",exe],check=True)
        subprocess.run([exe],input="\n".join(rows)+"\n",text=True,check=True)


if __name__ == "__main__":
    main()
