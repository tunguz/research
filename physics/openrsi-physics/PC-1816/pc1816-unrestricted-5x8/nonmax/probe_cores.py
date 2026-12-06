#!/usr/bin/env python3
"""Probe learned cores: long LM runs at several state-conditioning bounds.

For a genuinely unrealizable core the best residual shrinks as the bound on
G's eigenvalue ratios (SMAX) grows and the optimum sits at the bound (|tanh t|
-> 1): solutions exist only as the state degenerates.  A realizable core
reaches ~1e-25 with |tanh t| < 1.
"""
import json
import sys
from multiprocessing import Pool

import numpy as np

import real3 as R3


def work(args):
    P, edges, seed, smax, nfev = args
    R3.SMAX = smax
    pb = R3.Problem(P, edges)
    rng = np.random.default_rng(seed)
    z0 = pb.start(rng)
    from scipy.optimize import least_squares
    r = least_squares(pb.fun, z0, jac=pb.jac, method='lm', xtol=1e-15, ftol=1e-15, gtol=1e-15, max_nfev=nfev)
    t = r.x[-2:]
    return 2 * r.cost, float(np.max(np.abs(np.tanh(t))))


def compress(edges):
    parts = sorted({u[0] for e in edges for u in e})
    m = {p: k for k, p in enumerate(parts)}
    return [((m[u[0]], u[1]), (m[v[0]], v[1])) for u, v in edges], len(parts)


if __name__ == '__main__':
    st = json.load(open(sys.argv[1]))
    which = [int(a) for a in sys.argv[2:]] or range(len(st['cores']))
    with Pool(int(__import__("os").environ.get("PROBE_WORKERS", "24"))) as pool:
        for k in which:
            C = [tuple(map(tuple, e)) for e in st['cores'][k]]
            ce, P = compress(C)
            line = f'core {k}: {len(C)} edges on {P} settings |'
            for smax in (2.0, 4.0, 6.0, 9.0):
                out = pool.map(work, [(P, ce, 100 + s, smax, 20000) for s in range(48)])
                c, sat = min(out)
                line += f' SMAX {smax}: {c:.1e} (tanh {sat:.3f}) |'
            print(line, flush=True)
