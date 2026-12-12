#!/usr/bin/env python3
"""C6 stress test: do the outside-region realizations need coincident rays?

The metric-power checker used by the CEGAR (find_obstruction, distinct rays) certifies
contradictions only under the assumption of globally distinct rays.  An outside
realization with two coincident rays (different settings) therefore does NOT exclude a
distinct-ray certificate.  For every core whose saved realization (repro_outside.json) has
least ray distance 1 - |<phi_u, phi_v>|^2 below --thr, run more real3 starts (new seeds)
and record, over all realizations found, the largest least-ray-distance.

Usage: python -B distinct_check.py repro_outside.json --out distinct_check.json --starts 40 --workers 1
"""
import argparse
import itertools
import json
import os
import sys
import time

for _v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'MKL_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS'):
    os.environ[_v] = '1'
ROOT = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8'
sys.dont_write_bytecode = True
sys.path.insert(0, os.path.join(ROOT, 'nonmax'))
import numpy as np  # noqa: E402
from multiprocessing import Pool  # noqa: E402
import real3 as R3  # noqa: E402


def min_ray_dist(z, P):
    U, g, _ = R3.unpack(np.asarray(z), P)
    Up = []
    for x in range(P):
        A, _, Bh = np.linalg.svd(U[x])
        Up.append(A @ Bh)
    best, pair = 2.0, None
    for x, y in itertools.combinations(range(P), 2):
        for i in range(3):
            for j in range(3):
                d = 1.0 - abs(np.vdot(Up[x][:, i], Up[y][:, j])) ** 2
                if d < best:
                    best, pair = d, [[x, i], [y, j]]
    s = np.sort(np.sqrt(g))[::-1]
    s = s / s[0]
    return float(best), pair, float(s[1] + s[2] - 1), float(1 / s[2])


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('repro')
    ap.add_argument('--out', required=True)
    ap.add_argument('--starts', type=int, default=40)
    ap.add_argument('--workers', type=int, default=1)
    ap.add_argument('--thr', type=float, default=1e-4)
    a = ap.parse_args()
    rows = [r for r in json.load(open(a.repro))['rows'] if r['realized']]
    sel = []
    for r in rows:
        d, pair, sl, ra = min_ray_dist(r['z'], r['P'])
        if d < a.thr:
            sel.append((r, d, pair))
    out = []
    t0 = time.time()
    with Pool(a.workers) as pool:
        for r, d0, pair0 in sel:
            edges = [tuple(map(tuple, e)) for e in r['edges']]
            jobs = [(r['P'], edges, 600_000 + 100 * r['core'] + j, {}) for j in range(a.starts)]
            reals = []
            for c, z in pool.imap_unordered(R3.one_start, jobs):
                if z is not None and c < R3.TOL:
                    reals.append(min_ray_dist(z, r['P']))
            dists = sorted(x[0] for x in reals)
            row = {'core': r['core'], 'saved_min_ray_distance': d0, 'saved_pair': pair0, 'new_realizations': len(reals),
                   'max_min_ray_distance': (max(dists) if dists else None),
                   'min_ray_distances': [float('%.3g' % x) for x in dists],
                   'slack_of_most_distinct': (max(reals)[2] if reals else None)}
            out.append(row)
            print(json.dumps(row), flush=True)
    res = {'thr': a.thr, 'selected': len(sel), 'starts': a.starts,
           'cores_without_distinct_realization(max_min_dist<1e-6)': [x['core'] for x in out
                                                                   if x['max_min_ray_distance'] is None or x['max_min_ray_distance'] < 1e-6],
           'time_s': time.time() - t0, 'rows': out}
    json.dump(res, open(a.out, 'w'), indent=1)
    print({k: v for k, v in res.items() if k != 'rows'})


if __name__ == '__main__':
    main()
