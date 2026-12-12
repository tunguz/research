#!/usr/bin/env python3
"""Solver-independence check for the whole-W' pricing of the 5.31 dual: after
indep.price (Clarabel), take the heaviest generator sets E declared INFEASIBLE
over W' (closure weight above the cap U) and re-solve with CVXPY+SCS the
violation problem  t* = min t  s.t.  G in C(E), Tr G = 1, Tr(H_i G)/||H_i|| >= -t.
t* > 0 (clearly) confirms infeasibility.  Numerical.
Usage: check_heavy_infeasible.py MU.json CUTS.json U [K]"""
import json
import os
import sys
import time

import numpy as np
import cvxpy as cp

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import indep  # noqa: E402


def violation(geo, E, cuts):
    L, P = geo.gens(E)
    c = cp.Variable(len(L), nonneg=True) if L else None
    Xs = [cp.Variable((2, 2), hermitian=True) for _ in P]
    G = 0
    for k, l in enumerate(L):
        v = geo.lines[l]
        G = G + c[k] * np.outer(v, v.conj())
    for X, p in zip(Xs, P):
        B = geo.planes[p]
        G = G + B @ X @ B.conj().T
    t = cp.Variable()
    cons = [cp.real(cp.trace(G)) == 1] + [X >> 0 for X in Xs]
    for H in cuts:
        Hn = H / np.linalg.norm(H)
        cons.append(cp.real(cp.trace(Hn @ G)) >= -t)
    pr = cp.Problem(cp.Minimize(t), cons)
    pr.solve(solver=cp.SCS, eps=1e-9, max_iters=100000)
    return (float(t.value) if t.value is not None else None), pr.status


if __name__ == '__main__':
    muf, cutf, U = sys.argv[1], sys.argv[2], float(sys.argv[3])
    K = int(sys.argv[4]) if len(sys.argv) > 4 else 25
    t0 = time.time()
    geo = indep.Geo()
    mu = indep.load_mu(muf, geo.nw)
    cuts = indep.load_cuts(cutf)
    orc = indep.Rho(geo, cuts)
    best, bestE, T, nodes = indep.price(geo, mu, orc, np.inf)
    heavy = []
    for E, v in orc.cache.items():
        if np.isinf(v):
            wgt = float(sum(mu[i] for i in geo.closure(E)))
            if wgt > U + 1e-9:
                heavy.append((wgt, E))
    heavy.sort(key=lambda x: -x[0])
    res = []
    for wgt, E in heavy[:K]:
        tv, st = violation(geo, E, cuts)
        res.append({'closure_weight': wgt, 'scs_min_violation': tv, 'status': st})
    out = {'indep_max_weight': best, 'claimed_U': U, 'heavy_infeasible_sets': len(heavy), 'checked': res,
           'min_violation_over_checked': (min(r['scs_min_violation'] for r in res if r['scs_min_violation'] is not None)
                                          if res else None),
           'time': round(time.time() - t0, 1)}
    json.dump(out, open(os.path.join(HERE, 'results', 'heavy_infeasible_whole.json'), 'w'), indent=1)
    print(json.dumps(out)[:3000])
