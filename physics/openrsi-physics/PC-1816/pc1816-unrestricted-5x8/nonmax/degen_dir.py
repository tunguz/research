#!/usr/bin/env python3
"""Which way do near-realizations of a core degenerate?  Report sorted G
eigenvalue ratios of the best start at SMAX = 6: g1/g2 large with g2 ~ g3 means
one dominant Schmidt coefficient (the regime ruled out by the unbalanced-state
lemma when g1 > 4 g2); g2/g3 large means the smallest coefficient vanishes."""
import json
import sys
from multiprocessing import Pool

import numpy as np

import probe_cores as PCo
import real3 as R3


def work(args):
    P, edges, seed = args
    R3.SMAX = 6.0
    pb = R3.Problem(P, edges)
    from scipy.optimize import least_squares
    r = least_squares(pb.fun, pb.start(np.random.default_rng(seed)), jac=pb.jac, method='lm',
                      xtol=1e-15, ftol=1e-15, gtol=1e-15, max_nfev=20000)
    _, g, _ = pb.split(r.x)
    return 2 * r.cost, sorted(g, reverse=True)


if __name__ == '__main__':
    st = json.load(open(sys.argv[1]))
    ks = [int(k) for k in sys.argv[2:]]
    with Pool(8) as pool:
        for k in ks:
            ce, P = PCo.compress([tuple(map(tuple, e)) for e in st['cores'][k]])
            out = pool.map(work, [(P, ce, 500 + s) for s in range(16)])
            c, g = min(out, key=lambda t: t[0])
            print(f'core {k}: best residual^2 {c:.1e}; g1/g2 = {g[0]/g[1]:.3g}, g2/g3 = {g[1]/g[2]:.3g}', flush=True)
