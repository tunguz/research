"""Exact cover in H, the two coupling magnitudes, and the diagonal imbalance."""
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction as F
from functools import lru_cache, partial
from itertools import product
import os
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path[:0] = [str(HERE), str(HERE.parents[1]/"round37")]

from chart import chart, DOMAIN, GAP, TMAX, Q
from strong.supports import require, supports
from traces import traces
from replay import subdivisions

# Proposed (diagonal, radius) pairs in hundredths. Each conditional list
# needs two checks: valid inequalities here and a common direction in C++.
CAPS = ((30,0), (39,0), (45,0), (51,0), (55,0), (33,9),
        (40,10), (44,12), (48,14), (38,18), (45,19), (50,21))
band = lru_cache(None)(chart)


def table(path):
    require(GAP == F(646,1000) and TMAX == F(3,4), "spectral scope")
    limits = ((9420,10047), *((0,z) for z in DOMAIN))
    cells = {}
    for line in path.read_text().splitlines():
        row = tuple(map(int, line.split()))
        key = row[:8]
        require(len(row) == 16 and key not in cells and row[8] in (0,1)
                and row[15] in (0,1), ("invalid row", row))
        require(all(a <= key[2*i] < key[2*i+1] <= b
                    for i,(a,b) in enumerate(limits)), "invalid endpoints")
        require(band(*key[:2])(key[2:]) is not None, ("empty archive cell", key))
        cells[key] = row[8:]

    def cuts(i):
        pts = sorted(set(limits[i]) | {k[j] for k in cells for j in (2*i,2*i+1)})
        return list(zip(pts,pts[1:]))

    covered = empty = 0
    hs, gs, ds = cuts(1), cuts(2), cuts(3)
    for lo,hi in cuts(0):
        bounds = band(lo,hi)
        subset = [k[2:] for k in cells if k[0] <= lo < hi <= k[1]]
        for (h,H),(g,G) in product(hs,gs):
            slabs = [(r,R) for a,A,b,B,r,R in subset if a <= h < H <= A and b <= g < G <= B]
            for d,D in ds:
                if any(r <= d < D <= R for r,R in slabs):
                    covered += 1
                else:
                    gap = (h,H,g,G,d,D)
                    require(bounds(gap) is None, ("gap", lo,hi,gap))
                    empty += 1
    print(f"PASS {len(cuts(0))} height intervals, {covered} covered and {empty} empty subboxes",
          flush=True)
    return cells


def run(exe, key, plane, payload):
    require(all(type(q) in (F,int) for q in plane), "inexact bound")
    upper = (1,4,5,7,8,10)
    data = [-(-q*Q//1) if i in upper else q*Q//1 for i,q in enumerate(plane)]
    data.extend((0,0,0,0))
    data.extend(payload)
    p = subprocess.run([exe], input=' '.join(map(str,data)), text=True, capture_output=True)
    require(p.returncode == 0, (key, p.stderr))
    count, pure, depth = map(int, p.stdout.split())
    require(count >= 6 and 0 <= pure <= count and 0 <= depth <= 22, ("counts", key))
    return count, pure


def check(exe, item):
    key, (side,a,z,n,b,t,m,conditional) = item
    cell = key[2:]
    bounds = band(*key[:2])
    first, opposite, params, joint = bounds(cell,side)
    local, extra, rows, layers = 0, [], [], []
    if any((a,z,n,b,t,m,conditional)):
        for i,(alpha,radius,parts) in enumerate(((a,z,n),(b,t,m))):
            require(0 < alpha < 100 and 0 <= radius <= 100, "invalid cap")
            for piece in subdivisions(cell,i,parts):
                result = bounds(piece,i)
                if result is not None:
                    local += run(exe,key,result[0],(alpha,radius))[0]
        caps = (b,t,a,z) if side else (a,z,b,t)
        rows = supports(caps, **params, g0=opposite[6])
        extra = traces(caps, **joint)
        if conditional:
            for alpha, radius in CAPS:
                try:
                    new = supports((alpha,radius,*caps[2:]), **params, g0=opposite[6])
                except ArithmeticError:
                    # No certificate from this proposal. It supplies no rows.
                    continue
                layers.append([(alpha,radius,len(new)), *new])
            require(layers, ("no conditional supports", key))

    tail = [*extra, (len(rows),), *rows, (len(layers),)]
    for layer in layers:
        tail.extend(layer)
    payload = [0,len(extra)] + [j for row in tail for j in row]
    count, pure = run(exe,key,first,payload)
    added = sum(len(v)-1 for v in layers)
    print("PASS",key,"local",local,"joint",len(extra),"common",len(rows),
          "conditional",added,"final",count,"pointwise",pure,flush=True)
    return int(bool(rows)), conditional, local, len(extra), len(rows), added, count, pure


def main():
    cells = table(HERE/"cells.txt")
    if sys.argv[1:] == ["--partition"]:
        return
    require(len(sys.argv) == 1, "usage: verify.py [--partition]")
    jobs = max(1, int(os.getenv("JOBS", min(12,os.cpu_count() or 1))))
    with tempfile.TemporaryDirectory() as tmp:
        exe = Path(tmp)/"cover"
        subprocess.run([os.getenv("CXX","c++"), "-std=c++17", "-O3", "-DFAST",
                        str(HERE/"cover.cpp"), "-o", str(exe)], check=True)
        items = sorted(cells.items(), key=lambda v:
                       (not v[1][1], -v[0][0], v[0][6], -min(v[0][2],v[0][4])))
        with ProcessPoolExecutor(jobs) as pool:
            stats = list(pool.map(partial(check,exe),items))
    both, conditional, local, joint, common, added, count, pure = map(sum,zip(*stats))
    print(f"PASS {len(cells)} cells, {both} coupled including {conditional} with conditional caps")
    print(f"PASS {local} local leaves, {joint} joint rows, {common} common and {added} conditional supports")
    print(f"PASS {count} final axis pairs, {pure} pointwise")
    print("PASS 9.42 <= H <= 10.047, 0 <= M-L <= 0.646, 0 <= t <= 3/4")


if __name__ == '__main__':
    main()
