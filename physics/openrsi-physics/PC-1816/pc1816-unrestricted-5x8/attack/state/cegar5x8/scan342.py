#!/usr/bin/env python3
"""Fixed-state scan of a borderline numerical core toward the excluded triangle edge.

f(s) = least squared residual over Alice's bases at the FIXED state s = (1, s2, s3)
(starts x nfev LM), for states strictly inside the region at triangle slack
delta = s2 + s3 - 1 decreasing to 0.  Uses A2's fixed-state helper (cores/profile.py).
Usage: python -B scan342.py results/state.json 342 --out results/scan342.json
"""
import argparse
import json
import os
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
sys.dont_write_bytecode = True
sys.path.insert(0, HERE)
from cegar5x8 import RR, CG, Pool, np  # noqa: E402
from scipy.optimize import least_squares  # noqa: E402
from profile import Fixed  # noqa: E402  (A2, ../cores/profile.py; path set by cegar5x8)


def fixed_job(args):
    P, ce, s2, s3, seed, nfev = args
    pb = RR.Problem(P, ce, 13, 'closed')
    pb.region = Fixed([1.0, s2 * s2, s3 * s3])
    nv = pb.nvec
    z0 = pb.start(np.random.default_rng(seed), t=np.zeros(2))
    t = z0[6 * nv:]
    f = lambda y: pb.fun(np.concatenate([y, t]))
    j = lambda y: pb.jac(np.concatenate([y, t]))[:, :6 * nv]
    r = least_squares(f, z0[:6 * nv], jac=j, method='lm', xtol=1e-15, ftol=1e-15, gtol=1e-15, max_nfev=nfev)
    return s2, s3, float(np.sum(f(r.x)[:pb.mcore] ** 2))


if __name__ == '__main__':
    ap = argparse.ArgumentParser()
    ap.add_argument('state')
    ap.add_argument('core', type=int)
    ap.add_argument('--starts', type=int, default=42)
    ap.add_argument('--nfev', type=int, default=5000)
    ap.add_argument('--workers', type=int, default=7)
    ap.add_argument('--out', required=True)
    a = ap.parse_args()
    st = json.load(open(a.state))
    C = [tuple(map(tuple, e)) for e in st['cores'][a.core]]
    ce, Pc, _ = CG.compress(C)
    lines = {'s3=1/26': [(1 - 1 / 26 + d, 1 / 26) for d in (1e-1, 3e-2, 1e-2, 3e-3, 1e-3, 3e-4, 1e-4, 1e-5, 1e-6)],
             's3=0.0668': [(1 - 0.0668 + d, 0.0668) for d in (1e-2, 1e-3, 1e-4, 1e-5, 1e-6)]}
    out = {'core': a.core, 'edges': C, 'starts': a.starts, 'nfev': a.nfev, 'lines': {}}
    t0 = time.time()
    with Pool(a.workers) as pool:
        for name, pts in lines.items():
            res = []
            for s2, s3 in pts:
                jobs = [(Pc, ce, s2, s3, 31_000 + k, a.nfev) for k in range(a.starts)]
                best = min(r[2] for r in pool.map(fixed_job, jobs))
                res.append({'s2': s2, 's3': s3, 'triangle_slack': s2 + s3 - 1, 'min_residual2': best})
                print(name, f'slack {s2 + s3 - 1:.1e}  min res^2 {best:.3e}', flush=True)
            out['lines'][name] = res
    out['time_s'] = time.time() - t0
    json.dump(out, open(a.out, 'w'), indent=1)
