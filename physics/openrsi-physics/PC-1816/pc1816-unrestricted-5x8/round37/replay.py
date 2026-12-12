"""Exact partition and common projected-sphere replay for the two ranges."""
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction
from itertools import product
import os
from pathlib import Path
import subprocess
import tempfile

from chart import Q, EPS
from traces import traces
from strong.supports import supports, require

HERE = Path(__file__).resolve().parent


def table(directory, domain, bounds):
    cells = {}
    for line in (directory/"cells.txt").read_text().splitlines():
        row = tuple(map(int, line.split()))
        key = row[:6]
        require(len(row) == 13 and key not in cells and row[6] in (0, 1), "bad row")
        require(all(0 <= key[2*i] < key[2*i+1] <= limit
                    for i, limit in enumerate(domain)), "bad endpoints")
        require(bounds(key) is not None, ("empty archive cell", key))
        cells[key] = row[6:]

    # Sweep every closed elementary rectangle. No omitted slab is allowed
    # unless the same exact interval tests prove that it contains no state.
    def segments(i):
        cuts = sorted({0, domain[i]} | {k[j] for k in cells for j in (2*i, 2*i+1)})
        return list(zip(cuts, cuts[1:]))

    covered = empty = 0
    diagonal_slabs = segments(2)
    for (h, H), (g, G) in product(segments(0), segments(1)):
        slabs = [(e, E) for a, A, b, B, e, E in cells if a <= h < H <= A and b <= g < G <= B]
        for d, D in diagonal_slabs:
            if any(e <= d < D <= E for e, E in slabs):
                covered += 1
            else:
                gap = (h, H, g, G, d, D)
                require(bounds(gap) is None, ("gap", gap))
                empty += 1
    print(f"PASS {directory.name} partition, {covered} covered and {empty} empty subboxes", flush=True)
    return cells


def subdivisions(cell, i, parts):
    lo, hi = cell[2*i:2*i+2]
    require(1 <= parts <= hi-lo, "invalid subdivision")
    cuts = [lo+(hi-lo)*j//parts for j in range(parts+1)]
    for a, b in zip(cuts, cuts[1:]):
        yield (*cell[:2*i], a, b, *cell[2*i+2:])


def check(exe, item, bounds):
    cell, (side, a, z, n, b, t, m) = item

    def run(plane, payload):
        require(all(isinstance(q, (int, Fraction)) for q in plane), "inexact endpoint")
        upper = (1, 4, 5, 7, 8, 10)
        data = [-(-q*Q//1) if i in upper else q*Q//1 for i, q in enumerate(plane)]
        data.extend((0, 0, 0, 0))
        data.extend(payload)
        proc = subprocess.run([str(exe)], input=' '.join(map(str, data)),
                              text=True, capture_output=True)
        require(proc.returncode == 0, (cell, proc.stderr))
        leaves, pure, depth = map(int, proc.stdout.split())
        require(6 <= leaves and 0 <= pure <= leaves and 0 <= depth <= 22, "bad patch counts")
        return leaves, pure, depth

    first, opposite, params, joint = bounds(cell, side)
    local, extra, rows = 0, [], []
    if any((a, z, n, b, t, m)):
        for i, (alpha, radius, parts) in enumerate(((a, z, n), (b, t, m))):
            require(0 < alpha < 100 and 0 <= radius <= 100, "invalid cap")
            for piece in subdivisions(cell, i, parts):
                result = bounds(piece, i)
                if result is not None:
                    local += run(result[0], (alpha, radius))[0]
        caps = (b, t, a, z) if side else (a, z, b, t)
        rows = supports(caps, **params, g0=opposite[6])
        extra = traces(caps, **joint)
    payload = [0, len(extra)]+[j for row in extra+rows for j in row]
    leaves, pure, _ = run(first, payload)
    print("PASS", cell, "side", side, "local", local, "joint", len(extra),
          "supports", len(rows), "final", leaves, "pointwise", pure, flush=True)
    return int(bool(rows)), local, len(extra), len(rows), leaves, pure


def replay(directory, domain, bounds, fast, label):
    cells = table(directory, domain, bounds)
    with tempfile.TemporaryDirectory() as tmp:
        exe = Path(tmp)/"cover"
        subprocess.run([os.environ.get("CXX", "c++"), "-O3", "-std=c++17", *(["-DFAST"] if fast else []),
                        str(HERE/"cover.cpp"), "-o", str(exe)], check=True)
        jobs = max(1, int(os.environ.get("JOBS", min(10, os.cpu_count() or 1))))
        # Process narrow, low-imbalance cells first to balance worker loads.
        items = sorted(cells.items(), key=lambda row: (row[0][4], abs(row[0][0]-row[0][2])))
        with ThreadPoolExecutor(jobs) as pool:
            stats = list(pool.map(lambda item: check(exe, item, bounds), items))
    joint, a, b, c, d, e = map(sum, zip(*stats))
    print(f"PASS {len(stats)} {directory.name} cells ({joint} coupled), {a} local leaves, "
          f"{b} joint rows, {c} supports, {d} final leaves ({e} pointwise), {label}, epsilon={EPS}")
