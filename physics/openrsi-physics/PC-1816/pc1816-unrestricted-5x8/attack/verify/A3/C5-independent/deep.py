#!/usr/bin/env python3
"""Deeper independent checks on selected cores with the exact-unitary solver (mlm.py).

For each core:
  (W) warm start: the track's z_best, polar-orthonormalized, state mapped into the (p, w) box;
      long LM run (no stall stop).  Tests whether the track's best point is a boundary
      minimizer in an independent formulation (does the state leave the boundary? does f drop?).
  (R) independent random starts with long runs (stall window 1000, 6000 iterations), best of N,
      then a 30000-iteration polish of the best 2.

Usage: python -B deep.py STATE.json OUT.jsonl CORE [CORE ...] [--starts N] [--procs 2]
"""
import argparse
import json
import os
import time
from multiprocessing import get_context

import numpy as np

from recount import compress, region_closed


def work(args):
    from mlm import Core
    k, ce, P, z, seed, nstarts, mode = args
    core = Core(ce, P, 13)
    t0 = time.time()
    if mode == 'warm':
        z = np.array(z, float)
        nv = 3 * P
        V = (z[:3 * nv] + 1j * z[3 * nv:6 * nv]).reshape(nv, 3)
        U = []
        for x in range(P):
            W, _, Vh = np.linalg.svd(V[3 * x:3 * x + 3].T)
            U.append(W @ Vh)
        U = np.array(U)
        s2, s3 = region_closed(z[6 * nv:])
        p = min(max(s3, core.c), 1.0)
        L = max(1 - p, p)
        w = 0.0 if L >= 1 else min(max((s2 - L) / (1 - L), 0.0), 1.0)
        f0 = core.cost(U, p, w)
        f, U2, p2, w2, nit = core.solve(U, p, w, iters=30000, stall=3000)
        return {'core': k, 'mode': 'warm', 'f_start': f0, 'start_info': core.info(p, w), 'f': f,
                'info': core.info(p2, w2), 'iters': nit, 'time': time.time() - t0}
    rng = np.random.default_rng(seed)
    best = None
    costs = []
    for s in range(nstarts):
        U, p, w = core.random_start(rng)
        f, U, p, w, nit = core.solve(U, p, w, iters=6000, stall=1000)
        costs.append(f)
        if best is None or f < best[0]:
            best = (f, U, p, w)
    f, U, p, w = best
    f2, U2, p2, w2, nit = core.solve(U, p, w, iters=30000, stall=3000)
    if f2 < f:
        f, p, w = f2, p2, w2
    costs.sort()
    return {'core': k, 'mode': 'random', 'nstarts': nstarts, 'f': f, 'info': core.info(p, w),
            'start_costs_q': [costs[0], costs[len(costs) // 2], costs[-1]], 'time': time.time() - t0}


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('state')
    ap.add_argument('out')
    ap.add_argument('cores', nargs='+', type=int)
    ap.add_argument('--starts', type=int, default=24)
    ap.add_argument('--procs', type=int, default=2)
    ap.add_argument('--modes', default='warm,random')
    a = ap.parse_args()
    st = json.load(open(a.state))
    jobs = []
    for mode in a.modes.split(','):
        for k in a.cores:
            ce, P = compress(st['cores'][k])
            jobs.append((k, ce, P, st['core_info'][k]['z_best'], 777001 + 13 * k, a.starts, mode))
    ctx = get_context('spawn')
    t0 = time.time()
    with ctx.Pool(a.procs) as pool, open(a.out, 'a') as fo:
        for r in pool.imap_unordered(work, jobs):
            r['info'] = {kk: (float(v) if not isinstance(v, list) else v) for kk, v in r['info'].items()}
            if 'start_info' in r:
                r['start_info'] = {kk: (float(v) if not isinstance(v, list) else v) for kk, v in r['start_info'].items()}
            r['reported_f'] = st['core_info'][r['core']]['residual2']
            r['reported_active'] = st['core_info'][r['core']]['active']
            fo.write(json.dumps(r) + '\n')
            fo.flush()
            print(f'[{time.time()-t0:5.0f}s] core {r["core"]} {r["mode"]}: f={r["f"]:.3e} act={r["info"]["active"]} '
                  f's3={r["info"]["s3"]:.6f} tri={r["info"]["triangle_slack"]:.2e} | reported '
                  f'{r["reported_f"]:.3e} {r["reported_active"]}', flush=True)


if __name__ == '__main__':
    main()
