#!/usr/bin/env python3
"""Adversarial stress test of claim C6 (closed forms of the per-core minima on the 2m edge).

Imports ../../../state/cores/region_real.py read-only (same residual system as the track).
For each requested 4x11 / 5x8 core:
  (A) fixed-state multistart LM at several states on the 2m edge s3 = 1/(2m)
      (s2 = 1, the midpoint, and just inside the triangle edge),
  (B) continuation: exact (near-zero) solutions at a tiny s3 are tracked up to s3 = 1/(2m)
      (different solution branches at g3 -> 0 can end at different residual levels),
  (C) region-mode multistart (state free on the closed admissible region), different seeds.
Records the least residual^2 found and the distribution of local minima per method.
Usage: python c6_stress.py TAG(4x11|5x8) core[,core..] starts nfev contsteps out.json [workers]
"""
import json
import os
import sys
import time
from multiprocessing import Pool

import numpy as np
from scipy.optimize import least_squares

HERE = os.path.dirname(os.path.abspath(__file__))
CORES = os.path.normpath(os.path.join(HERE, '../../../state/cores'))
sys.path.insert(0, CORES)
import region_real as RR  # noqa: E402


class Fixed:
    def __init__(self, g):
        self.g = np.asarray(g, float)
        self.mode = 'closed'

    def state(self, t):
        return self.g, np.zeros((2, 3))


def compress(edges):
    parts = sorted({u[0] for e in edges for u in e})
    mp = {p: k for k, p in enumerate(parts)}
    return [((mp[u[0]], u[1]), (mp[v[0]], v[1])) for u, v in edges], len(parts)


def fixed_solve(P, ce, g, y0, nfev):
    pb = RR.Problem(P, ce, 15, 'closed')
    pb.region = Fixed(g)
    nv = pb.nvec
    t = np.zeros(2)
    f = lambda y: pb.fun(np.concatenate([y, t]))
    j = lambda y: pb.jac(np.concatenate([y, t]))[:, :6 * nv]
    r = least_squares(f, y0, jac=j, method='lm', xtol=1e-15, ftol=1e-15, gtol=1e-15, max_nfev=nfev)
    return float(np.sum(f(r.x)[:pb.mcore] ** 2)), r.x


def job_fixed(args):
    tag, k, P, ce, s2, s3, seed, nfev = args
    pb = RR.Problem(P, ce, 15, 'closed')
    z0 = pb.start(np.random.default_rng(seed), t=np.zeros(2))
    c, _ = fixed_solve(P, ce, [1.0, s2 * s2, s3 * s3], z0[:6 * pb.nvec], nfev)
    return ('fixed', tag, k, f'{s2:.6f},{s3:.6f}', c)


def job_cont(args):
    """Continuation from a tiny s3 up to s3_end along s2 = s2fun(s3)."""
    tag, k, P, ce, line, s3_end, seed, nfev, steps = args
    pb = RR.Problem(P, ce, 15, 'closed')
    z0 = pb.start(np.random.default_rng(seed), t=np.zeros(2))
    y = z0[:6 * pb.nvec]
    s3s = np.geomspace(s3_end / 12.0, s3_end, steps)
    c = np.inf
    for s3 in s3s:
        s2 = 1.0 if line == 'diag' else min(1.0, 1.0 - s3 + 1e-7)
        c, y = fixed_solve(P, ce, [1.0, s2 * s2, s3 * s3], y, nfev)
    return ('cont', tag, k, line, c)


def job_region(args):
    tag, k, P, ce, m, seed, nfev = args
    pb = RR.Problem(P, ce, m, 'closed')
    try:
        c, z, _ = pb.solve(seed, nfev)
        z2 = pb.solve(max_nfev=4 * nfev, z0=z)[1] if c < 1e-5 else z
        c2 = pb.cost(z2)
        info = pb.state_info(z2)
        return ('region', tag, k, f"{info['amplitudes_s1_1'][1]:.5f}", min(c, c2))
    except Exception:
        return ('region', tag, k, 'fail', np.inf)


if __name__ == '__main__':
    tag = sys.argv[1]
    ks = [int(x) for x in sys.argv[2].split(',')]
    starts, nfev, csteps = int(sys.argv[3]), int(sys.argv[4]), int(sys.argv[5])
    out_f = sys.argv[6]
    workers = int(sys.argv[7]) if len(sys.argv) > 7 else 2
    m = 15 if tag == '4x11' else 13
    h = 1.0 / (2 * m)
    table = json.load(open(os.path.join(CORES, 'core_table.json')))['cores']
    rows = {c['index']: c for c in table if c['source'] == tag}
    out = json.load(open(out_f)) if os.path.exists(out_f) else {}
    t0 = time.time()
    with Pool(workers) as pool:
        for k in ks:
            ce, P = compress([tuple(map(tuple, e)) for e in rows[k]['edges']])
            states = [(1.0, h), (1.0 - h / 2, h), (1.0 - h + 1e-7, h)]
            jobs = []
            for s2, s3 in states:
                jobs += [(tag, k, P, ce, s2, s3, 910000 + 7919 * k + s, nfev) for s in range(starts)]
            jobs_c = [(tag, k, P, ce, line, h, 520000 + 104729 * k + s, nfev, csteps)
                      for line in ('diag', 'tri') for s in range(max(1, starts // 2))]
            jobs_r = [(tag, k, P, ce, m, 330000 + 3571 * k + s, nfev) for s in range(starts)]
            res = {'fixed': {}, 'cont': {}, 'region': {}}
            allc = {'fixed': [], 'cont': [], 'region': []}
            fns = [(job_fixed, jobs), (job_cont, jobs_c), (job_region, jobs_r)]
            for fn, jj in fns:
                for kind, tg, kk, key, c in pool.imap_unordered(fn, jj, chunksize=2):
                    res[kind][key] = min(res[kind].get(key, np.inf), c)
                    allc[kind].append(c)
            best = min(min(v.values()) for v in res.values() if v)
            hist = {kind: sorted(allc[kind])[:8] for kind in allc}
            out[str(k)] = {'table_min': rows[k]['min_residual2_over_region'], 'stress_min': best,
                           'ratio_stress_over_table': best / rows[k]['min_residual2_over_region'],
                           'by_method': res, 'lowest8_per_method': hist,
                           'starts': starts, 'nfev': nfev, 'cont_steps': csteps,
                           'P': P, 'edges_compressed': ce}
            json.dump(out, open(out_f, 'w'), indent=1)
            print(f'[{time.time()-t0:6.0f}s] {tag} core {k}: table {rows[k]["min_residual2_over_region"]:.6e} '
                  f'stress {best:.6e} ratio {best / rows[k]["min_residual2_over_region"]:.5f} | ' +
                  ' '.join(f'{kind}:{min(v.values()):.4e}' for kind, v in res.items() if v), flush=True)
