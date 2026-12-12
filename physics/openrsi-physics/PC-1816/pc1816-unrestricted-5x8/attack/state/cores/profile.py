#!/usr/bin/env python3
"""Fixed-state profiles: least squared residual over Alice's bases at a FIXED state.

For selected cores, f(s) = min over unitaries of the region_real residual with the
Schmidt amplitudes frozen at s = (1, s2, s3), on two lines of states:
  'diag'     : s = (1, 1, s3)          (g1 = g2, the 2m-edge corner P11 at s3 = 1/2m)
  'triangle' : s = (1, 1 - s3, s3)     (closed triangle edge; corner P10 at s3 = 1/2m)
s3 runs also below 1/(2m) (outside the admissible region) to show how the residual
behaves as the state degenerates.  `starts` random starts per state.
Usage: python profile.py SRC_TAG core[,core...] [starts] [workers]
"""
import json
import os
import sys
import time
from multiprocessing import Pool

import numpy as np
from scipy.optimize import least_squares

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import region_real as RR  # noqa: E402

NONMAX = os.path.normpath(os.path.join(HERE, '../../../nonmax'))
SRC = {'P4B11': os.path.join(NONMAX, 'results/cegar_P4B11_state.json'),
       'B8': os.path.join(NONMAX, 'results/cegar_B8_state.json')}
S3 = [1 / 200, 1 / 100, 1 / 50, 1 / 30, 1 / 26, 1 / 20, 1 / 15, float(np.exp(-2.5)), 0.12, 0.2, 0.35, 0.5]


class Fixed:
    def __init__(self, g):
        self.g = np.asarray(g, float)
        self.mode = 'closed'

    def state(self, t):
        return self.g, np.zeros((2, 3))


def work(args):
    P, ce, line, s3, seed, nfev = args
    s2 = 1.0 if line == 'diag' else 1.0 - s3
    if s2 < s3:
        return line, s3, np.nan
    pb = RR.Problem(P, ce, 15, 'closed')
    pb.region = Fixed([1.0, s2 * s2, s3 * s3])
    nv = pb.nvec
    z0 = pb.start(np.random.default_rng(seed), t=np.zeros(2))
    t = z0[6 * nv:]
    f = lambda y: pb.fun(np.concatenate([y, t]))
    j = lambda y: pb.jac(np.concatenate([y, t]))[:, :6 * nv]
    r = least_squares(f, z0[:6 * nv], jac=j, method='lm', xtol=1e-15, ftol=1e-15, gtol=1e-15, max_nfev=nfev)
    return line, s3, float(np.sum(f(r.x)[:pb.mcore] ** 2))


def compress(edges):
    parts = sorted({u[0] for e in edges for u in e})
    mp = {p: k for k, p in enumerate(parts)}
    return [((mp[u[0]], u[1]), (mp[v[0]], v[1])) for u, v in edges], len(parts)


if __name__ == '__main__':
    tag = sys.argv[1]
    ks = [int(k) for k in sys.argv[2].split(',')]
    starts = int(sys.argv[3]) if len(sys.argv) > 3 else 24
    workers = int(sys.argv[4]) if len(sys.argv) > 4 else 2
    cores = json.load(open(SRC[tag]))['cores']
    out_f = os.path.join(HERE, 'results', f'profile_{tag}.json')
    out = json.load(open(out_f)) if os.path.exists(out_f) else {}
    t0 = time.time()
    with Pool(workers) as pool:
        for k in ks:
            ce, P = compress([tuple(map(tuple, e)) for e in cores[k]])
            jobs = [(P, ce, line, s3, 7000 + s, 3000) for line in ('diag', 'triangle') for s3 in S3
                    for s in range(starts)]
            best = {}
            for line, s3, c in pool.imap_unordered(work, jobs, chunksize=2):
                key = f'{line}:{s3:.6g}'
                if not np.isnan(c):
                    best[key] = min(best.get(key, np.inf), c)
            out[str(k)] = {'starts_per_state': starts, 'nfev': 3000,
                           'profile': {key: best[key] for key in sorted(best, key=lambda q: (q.split(':')[0], float(q.split(':')[1])))}}
            json.dump(out, open(out_f, 'w'), indent=1)
            print(f'[{time.time()-t0:6.0f}s] {tag} core {k}: ' + ', '.join(
                f'{key}={best[key]:.1e}' for key in out[str(k)]['profile']), flush=True)
