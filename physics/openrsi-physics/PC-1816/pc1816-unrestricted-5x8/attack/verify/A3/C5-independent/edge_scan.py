#!/usr/bin/env python3
"""Scan the least residual along the 2m edge s3 = 1/26 (state FIXED at each grid point, only the
unitaries optimized; exact-unitary solver mlm.py).  Tests whether 'corner' vs 'elsewhere on the
2m edge' vs 'g1=g2' are distinct minimizer locations or one flat minimizing segment.

Each grid point: best of (a) warm start from the track's z_best (polar), (b) continuation from the
previous grid point (both sweep directions).  Also saves the best point found along the edge and
re-evaluates it with recount.relaxed_cost (track-style objective, independent code path).

Usage: python -B edge_scan.py STATE.json OUT.jsonl CORE [CORE ...] [--procs 2]
"""
import argparse
import json
import time
from multiprocessing import get_context

import numpy as np

from recount import compress, region_closed, relaxed_cost

GRID = [25 / 26, 0.97, 0.98, 0.99, 0.995, 1.0]


def work(args):
    from mlm import Core
    k, ce, P, z = args
    core = Core(ce, P, 13)
    c = core.c
    z = np.array(z, float)
    nv = 3 * P
    V = (z[:3 * nv] + 1j * z[3 * nv:6 * nv]).reshape(nv, 3)
    U0 = []
    for x in range(P):
        W, _, Vh = np.linalg.svd(V[3 * x:3 * x + 3].T)
        U0.append(W @ Vh)
    U0 = np.array(U0)
    t0 = time.time()

    def wcoord(s2):
        L = 1 - c
        return min(max((s2 - L) / (1 - L), 0.0), 1.0)

    best = {}
    for order in (GRID, GRID[::-1]):
        Uc = U0.copy()
        for s2 in order:
            w = wcoord(s2)
            cands = []
            for Us in (U0, Uc):
                f, U2, _, _, _ = core.solve(Us.copy(), c, w, iters=3000, stall=500, fix_state=True)
                cands.append((f, U2))
            f, U2 = min(cands, key=lambda t: t[0])
            Uc = U2
            if s2 not in best or f < best[s2][0]:
                best[s2] = (f, U2)
    s2b = min(best, key=lambda s: best[s][0])
    fb, Ub = best[s2b]
    # track-style objective at the best edge point (independent code path)
    Vb = np.concatenate([Ub[x].T for x in range(P)], axis=0)
    g = np.array([1.0, s2b ** 2, c ** 2])
    rc = relaxed_cost(Vb, g, ce, P)
    return {'core': k, 'edge_f': {f'{s2:.6f}': best[s2][0] for s2 in GRID}, 'best_s2': s2b, 'best_f': fb,
            'relaxed_cost_at_best': rc, 'time': time.time() - t0,
            'best_point': {'U_re': Ub.real.tolist(), 'U_im': Ub.imag.tolist(), 's2': s2b, 's3': c}}


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('state')
    ap.add_argument('out')
    ap.add_argument('cores', nargs='+', type=int)
    ap.add_argument('--procs', type=int, default=2)
    a = ap.parse_args()
    st = json.load(open(a.state))
    jobs = []
    for k in a.cores:
        ce, P = compress(st['cores'][k])
        jobs.append((k, ce, P, st['core_info'][k]['z_best']))
    ctx = get_context('spawn')
    t0 = time.time()
    with ctx.Pool(a.procs) as pool, open(a.out, 'a') as fo:
        for r in pool.imap_unordered(work, jobs):
            i = st['core_info'][r['core']]
            r['reported_f'], r['reported_active'], r['reported_state'] = i['residual2'], i['active'], i['state']
            fo.write(json.dumps(r) + '\n')
            fo.flush()
            ef = r['edge_f']
            print(f'[{time.time()-t0:5.0f}s] core {r["core"]}: reported {r["reported_f"]:.3e} {r["reported_active"]} '
                  f's2={i["state"][1]:.5f} | edge min {r["best_f"]:.3e} at s2={r["best_s2"]:.4f} '
                  f'(relaxed {r["relaxed_cost_at_best"]:.3e}); f(25/26)={ef[f"{25/26:.6f}"]:.3e} '
                  f'f(0.98)={ef["0.980000"]:.3e} f(1)={ef["1.000000"]:.3e}', flush=True)


if __name__ == '__main__':
    main()
