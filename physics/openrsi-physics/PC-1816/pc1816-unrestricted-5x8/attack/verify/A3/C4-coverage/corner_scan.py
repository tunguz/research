#!/usr/bin/env python3
"""Fixed-state scan for numerically blocked cores whose best point sits at the triangle ^ 2m corner.

For a core of results/coincident_state.json, fix G = diag(1, s2^2, s3^2) on the 2m edge
s3 = 1/26 with triangle slack eps = s2 + s3 - 1, and minimise the squared residual over the
Alice vectors only (24 random LM starts, nfev 4000).  Also scans the triangle edge (eps = 0)
at s3 > 1/26 for comparison.  Numerical only.
Usage: python -B corner_scan.py IDX [IDX ...]
"""
import json
import os
import sys

for _v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'MKL_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS'):
    os.environ[_v] = '1'
import numpy as np  # noqa: E402
from scipy.optimize import least_squares  # noqa: E402

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.normpath(os.path.join(HERE, '../../../..'))
A3 = os.path.join(ROOT, 'attack/state/cegar5x8')
sys.dont_write_bytecode = True
sys.path.insert(0, os.path.join(ROOT, 'attack/state/cores'))
import region_real as RR  # noqa: E402


def compress(edges):
    parts = sorted({u[0] for e in edges for u in e})
    mp = {p: k for k, p in enumerate(parts)}
    return [((mp[u[0]], u[1]), (mp[v[0]], v[1])) for u, v in edges], max(len(parts), 1)


def min_at(ce, Pc, s2, s3, starts=24, nfev=4000, seed=0):
    g = np.array([1.0, s2 * s2, s3 * s3])
    pb = RR.Problem(Pc, ce, 13, 'closed')
    pb.region.state = lambda t: (g, np.zeros((2, 3)))
    nvar = 6 * pb.nvec
    best = np.inf
    rng = np.random.default_rng(seed)
    for k in range(starts):
        z0 = pb.start(rng)
        tt = z0[nvar:]
        f = lambda zv: pb.fun(np.concatenate([zv, tt]))
        J = lambda zv: pb.jac(np.concatenate([zv, tt]))[:, :nvar]
        r = least_squares(f, z0[:nvar], jac=J, method='lm', xtol=1e-15, ftol=1e-15, gtol=1e-15, max_nfev=nfev)
        c = pb.cost(np.concatenate([r.x, tt]))
        best = min(best, c)
    return best


def main():
    st = json.load(open(os.path.join(A3, 'results/coincident_state.json')))
    out = {}
    h = 1.0 / 26
    for idx in map(int, sys.argv[1:]):
        ce, Pc = compress(st['cores'][idx])
        rows = []
        for eps in (3e-2, 1e-2, 3e-3, 1e-3, 3e-4, 1e-4, 1e-5, 1e-6, 0.0):
            s2 = 1.0 - h + eps
            c = min_at(ce, Pc, s2, h, seed=idx)
            rows.append({'edge': '2m', 's2': s2, 's3': h, 'triangle_slack': eps, 'min_residual2': c})
            print(idx, rows[-1], flush=True)
        for s3 in (0.06, 0.1, 0.2):
            c = min_at(ce, Pc, 1.0 - s3, s3, seed=idx + 7)
            rows.append({'edge': 'triangle', 's2': 1.0 - s3, 's3': s3, 'triangle_slack': 0.0, 'min_residual2': c})
            print(idx, rows[-1], flush=True)
        out[str(idx)] = rows
        json.dump(out, open(os.path.join(HERE, 'corner_scan_' + '_'.join(sys.argv[1:]) + '.json'), 'w'), indent=1)


if __name__ == '__main__':
    main()
