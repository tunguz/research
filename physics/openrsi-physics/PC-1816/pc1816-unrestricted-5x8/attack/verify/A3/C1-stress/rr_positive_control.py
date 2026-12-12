#!/usr/bin/env python3
"""Positive control for the loop's realizability decision (verifier A3/C1-stress).

The loop declares a proposal unrealizable when A2's region realizer (region_real.one_start, closed
mode, m = 13, nfev 1200) finds no point with residual^2 < 1e-20 strictly inside the triangle
condition within 42 starts (+3 polishes).  Here the SAME routine is run, start by start (seeds
7_000_000*k like the loop), on edge sets KNOWN to be realizable inside the region:
  * the 39 in-region greedy configurations of nonmax/results/greedy_rich.json (12-15 G-adjacencies,
    distinct rays, non-maximal states);
  * e57 5-basis configurations at G = I (all cross orthogonalities), coincident rays allowed.
Reports starts to first success (None = not found within the budget).  Writes rr_positive_control.json.
"""
import itertools
import json
import os
import sys
import time

for _v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'MKL_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS'):
    os.environ[_v] = '1'
import numpy as np  # noqa: E402

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.normpath(os.path.join(HERE, '../../../..'))
sys.dont_write_bytecode = True
sys.path.insert(0, os.path.join(ROOT, 'attack/state/cores'))
sys.path.insert(1, HERE)
import region_real as RR  # noqa: E402  (read-only import of the track's realizer)
from embed_libraries import library, bases_of, Lib  # noqa: E402

BUDGET = 42


def first_success(edges, P, seed0):
    pb = RR.Problem(P, edges, 13, 'closed')
    best = np.inf
    for k in range(BUDGET):
        c, z, nf, _ = RR.one_start((P, edges, 13, 'closed', seed0 + k, 1200, {}))
        if z is None:
            continue
        best = min(best, c)
        if c < RR.TOL and RR.interior(pb.state_info(z)):
            return k + 1, float(c)
    return None, float(best)


def main():
    out = {'budget': BUDGET, 'greedy': [], 'e57': []}
    t0 = time.time()
    data = json.load(open(os.path.join(ROOT, 'nonmax/results/greedy_rich.json')))
    for k, d in enumerate(data):
        g = np.array(d['g'], float)
        s = np.sort(np.sqrt(g))[::-1]
        s = s / s[0]
        if not (s[0] < s[1] + s[2] and s[0] <= 26 * s[2]):
            continue
        edges = [tuple(map(tuple, e)) for e in d['edges']]
        P = 1 + max(max(u[0], v[0]) for u, v in edges)
        n, c = first_success(edges, P, 7_000_000 * (k + 1))
        out['greedy'].append({'k': k, 'n_edges': len(edges), 'P': P, 'starts_to_success': n, 'best_res2': c})
        print('greedy', k, len(edges), n, c, f'{time.time()-t0:.0f}s', flush=True)
        json.dump(out, open(os.path.join(HERE, 'rr_positive_control.json'), 'w'), indent=1)
    rays = library('e57')
    lib = Lib(rays, bases_of(rays))
    rng = np.random.default_rng(3)
    combs = list(itertools.combinations(range(lib.nb), 5))
    rng.shuffle(combs)
    for comb in combs[:12]:
        edges = []
        for (x, bx), (y, by) in itertools.combinations(list(enumerate(comb)), 2):
            for i in range(3):
                for j in range(3):
                    if lib.orth[lib.bases[bx][i], lib.bases[by][j]]:
                        edges.append(((x, i), (y, j)))
        if not edges:
            continue
        n, c = first_success(edges, 5, 123457)
        out['e57'].append({'comb': list(comb), 'n_edges': len(edges), 'starts_to_success': n, 'best_res2': c})
        print('e57', comb, len(edges), n, c, f'{time.time()-t0:.0f}s', flush=True)
        json.dump(out, open(os.path.join(HERE, 'rr_positive_control.json'), 'w'), indent=1)
    out['elapsed_s'] = time.time() - t0
    json.dump(out, open(os.path.join(HERE, 'rr_positive_control.json'), 'w'), indent=1)


if __name__ == '__main__':
    main()
