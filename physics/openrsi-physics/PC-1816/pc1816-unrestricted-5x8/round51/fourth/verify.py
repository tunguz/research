#!/usr/bin/env python3
"""Replay the four-input checks. Only Python 3.9+ and C++17 are required."""
from concurrent.futures import ThreadPoolExecutor
from itertools import combinations, permutations, product
import os
from pathlib import Path
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent


def cases():
    """Generate the three-basis graphs up to relabeling."""
    pairs = list(combinations(range(3), 2))
    choices = [None, *product(range(3), repeat=2)]
    reps = {}
    for cross in product(choices, repeat=3):
        # The indices of the incident vertices within each basis are immaterial.
        # Relabel the three bases in all ways and use the least pair of edge
        # and coincidence bitmasks.
        g = [7 << (3*(i//3)) ^ (1 << i) for i in range(9)]
        used = [[] for _ in range(3)]
        for (i,j), endpoints in zip(pairs, cross):
            if endpoints:
                a, b = endpoints
                g[3*i+a] |= 1 << (3*j+b)
                g[3*j+b] |= 1 << (3*i+a)
                used[i].append(a)
                used[j].append(b)
        if any(bin(a & b).count("1") > 1 for a,b in combinations(g, 2)):
            continue
        def key(p):
            mask = sum(1 << (3-p[i]-p[j]) for (i,j), val in zip(pairs,cross) if val)
            equal = sum(1 << p[i] for i, u in enumerate(used)
                        if len(u)==2 and u[0]==u[1])
            return mask, equal
        reps.setdefault(min(key(p) for p in permutations(range(3))), g)
    if len(reps) != 7:
        raise ValueError(reps)
    return [tuple(reps[k]) for k in sorted(reps)]


def main():
    with tempfile.TemporaryDirectory() as tmp:
        exe = Path(tmp) / "search"
        cmd = [os.environ.get("CXX", "c++"), "-std=c++17", "-O3", "-march=native",
               str(HERE / "search.cpp"), "-o", str(exe)]
        subprocess.run(cmd, check=True)
        def run(case):
            i, graph = case
            result = subprocess.check_output([exe, *map(str,graph), "0", "0", "0"],
                                             text=True)
            values = tuple(map(int, result.split()))
            if len(values)!=14 or values[-1] != 0:
                raise ValueError(result)
            print(i, *values, flush=True)
            return values
        with ThreadPoolExecutor(max_workers=int(os.environ.get("JOBS", "7"))) as pool:
            rows = list(pool.map(run, enumerate(cases())))
        print("First blocker orbits", sum(r[4] for r in rows))
        print("No cover for any graph")


if __name__ == "__main__":
    main()
