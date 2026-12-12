#!/usr/bin/env python3
"""Consistency check (numerical, not a proof): for cores whose archived numerical evidence was
weakest (1 and 3), re-run the archived realizer (nonmax/real3.py, imported read-only) at SMAX = 9
and report the eigenvalue spread of G at the best near-solution.  An exact unrealizability proof
predicts that tiny residuals occur only with a strongly degenerate G (large g_max/g_min)."""
import json
import os
import sys
from multiprocessing import Pool

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.abspath(os.path.join(HERE, '../../../../nonmax')))
import real3 as R3  # noqa: E402
from scipy.optimize import least_squares  # noqa: E402


def compress(edges):
    parts = sorted({u[0] for e in edges for u in e})
    m = {p: k for k, p in enumerate(parts)}
    return [((m[u[0]], u[1]), (m[v[0]], v[1])) for u, v in edges], len(parts)


def work(args):
    P, edges, seed, smax, nfev = args
    R3.SMAX = smax
    pb = R3.Problem(P, edges)
    rng = np.random.default_rng(seed)
    z0 = pb.start(rng)
    r = least_squares(pb.fun, z0, jac=pb.jac, method='lm', xtol=1e-15, ftol=1e-15, gtol=1e-15, max_nfev=nfev)
    V, g, _ = pb.split(r.x)
    return float(2 * r.cost), [float(x) for x in g], seed


if __name__ == '__main__':
    st = json.load(open(sys.argv[1]))
    which = [int(a) for a in sys.argv[2].split(',')]
    nst = int(sys.argv[3]) if len(sys.argv) > 3 else 8
    out = {}
    with Pool(2) as pool:
        for k in which:
            C = [tuple(map(tuple, e)) for e in st['cores'][k]]
            ce, P = compress(C)
            for smax in (6.0, 9.0):
                res = pool.map(work, [(P, ce, 100 + s, smax, 20000) for s in range(nst)])
                res.sort()
                best = res[0]
                g = np.array(best[1])
                rec = {'core': k, 'smax': smax, 'best_res2': best[0], 'g': best[1],
                       'gmax_over_gmin': float(g.max() / g.min()),
                       'top3': [(r[0], float(max(r[1]) / min(r[1]))) for r in res[:3]]}
                print(json.dumps(rec), flush=True)
                out[f'{k}_{smax}'] = rec
    json.dump(out, open(os.path.join(HERE, 'probe_consistency.json'), 'w'), indent=1)
