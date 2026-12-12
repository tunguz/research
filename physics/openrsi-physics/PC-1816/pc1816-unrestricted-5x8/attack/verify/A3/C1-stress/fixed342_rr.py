#!/usr/bin/env python3
"""Core 342 at fixed interior states with the TRACK's own residual system (region_real.Problem,
A2's Fixed state helper), continuing the track's scan (results/scan342.json, s3 = 1/26 line) below
slack 1e-6: delta in {1e-6, 1e-7, 4e-8, 2e-8, 1.2e-8}.  Starts at delta = 1e-6 use the scan's seeds
31_000 + k; smaller delta are polished from the previous best (continuation).  Reports the loop's
cost (edges + orthonormality residuals) and the edge-only residual after exact polar
re-orthonormalization.  Writes fixed342_rr.json.  Usage: python -B fixed342_rr.py [starts]"""
import json
import os
import sys

for _v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'MKL_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS'):
    os.environ[_v] = '1'
import numpy as np  # noqa: E402
from scipy.optimize import least_squares  # noqa: E402

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.normpath(os.path.join(HERE, '../../../..'))
sys.dont_write_bytecode = True
sys.path.insert(0, os.path.join(ROOT, 'attack/state/cores'))
sys.path.insert(1, os.path.join(ROOT, 'nonmax'))
import region_real as RR  # noqa: E402
from profile import Fixed  # noqa: E402
import cegar as CG  # noqa: E402

st = json.load(open(os.path.join(ROOT, 'attack/state/cegar5x8/results/state.json')))
C = [tuple(map(tuple, e)) for e in st['cores'][342]]
ce, Pc, _ = CG.compress(C)


def setup(s2, s3):
    pb = RR.Problem(Pc, ce, 13, 'closed')
    pb.region = Fixed([1.0, s2 * s2, s3 * s3])
    return pb


def polish(pb, y0, nfev):
    nv = pb.nvec
    t = np.zeros(2)
    f = lambda y: pb.fun(np.concatenate([y, t]))
    j = lambda y: pb.jac(np.concatenate([y, t]))[:, :6 * nv]
    r = least_squares(f, y0, jac=j, method='lm', xtol=1e-15, ftol=1e-15, gtol=1e-15, max_nfev=nfev)
    return r.x, float(np.sum(f(r.x)[:pb.mcore] ** 2))


def edge_only_reorth(pb, y, g):
    nv = pb.nvec
    V = (y[:3 * nv] + 1j * y[3 * nv:6 * nv]).reshape(nv, 3)
    U = []
    for x in range(Pc):
        W, _, Vh = np.linalg.svd(V[3 * x:3 * x + 3].T)
        U.append(W @ Vh)
    return float(sum(abs(np.vdot(U[u[0]][:, u[1]], g * U[v[0]][:, v[1]])) ** 2 for u, v in ce))


def main():
    starts = int(sys.argv[1]) if len(sys.argv) > 1 else 16
    s3 = 1.0 / 26
    out = {'core': 342, 'lines': []}
    y_best = None
    for delta in [1e-6, 1e-7, 4e-8, 2e-8, 1.2e-8]:
        s2 = 1.0 - s3 + delta
        pb = setup(s2, s3)
        g = np.array([1.0, s2 * s2, s3 * s3])
        cands = []
        if y_best is None:
            for k in range(starts):
                z0 = pb.start(np.random.default_rng(31_000 + k), t=np.zeros(2))
                cands.append(polish(pb, z0[:6 * pb.nvec], 5000))
        else:
            cands.append(polish(pb, y_best, 20000))
        y_best, c = min(cands, key=lambda r: r[1])
        eo = edge_only_reorth(pb, y_best, g)
        rec = {'delta': delta, 'slack': s2 + s3 - 1, 'loop_cost_res2': c, 'edge_only_res2_after_polar': eo,
               'passes_loop_tol_and_interior': bool(c < RR.TOL and s2 + s3 - 1 > RR.INTERIOR),
               'c/delta^2': c / delta ** 2}
        out['lines'].append(rec)
        print(rec, flush=True)
        json.dump(out, open(os.path.join(HERE, 'fixed342_rr.json'), 'w'), indent=1)


if __name__ == '__main__':
    main()
