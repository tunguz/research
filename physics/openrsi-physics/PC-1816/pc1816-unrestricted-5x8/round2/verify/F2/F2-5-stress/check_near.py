#!/usr/bin/env python3
"""Robustness of a pricing decision: after the independent pricing of a dual at
radius r (indep.price), list every generator set E whose closure weight exceeds
the claimed cap U but which was declared infeasible with rho(E) in (r, r+delta]
(i.e. a near miss), and re-solve those with a different solver (CVXPY + SCS,
complex Hermitian PSD formulation) to confirm rho(E) > r.
Usage: check_near.py TAG MU.json RADIUS CUTS.json|none U_claimed [delta]
Numerical.  Writes results/near_TAG.json."""
import json
import os
import sys
import time

import numpy as np
import cvxpy as cp

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import indep  # noqa: E402


def rho_cvx(geo, E, cuts):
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
    cons = [cp.real(cp.trace(G)) == 1] + [X >> 0 for X in Xs]
    if cuts:
        for H in cuts:
            cons.append(cp.real(cp.trace(H @ G)) >= 0)
    obj = cp.Minimize(cp.norm(3 * G - np.eye(3), 'fro'))
    pr = cp.Problem(obj, cons)
    try:
        pr.solve(solver=cp.SCS, eps=1e-9, max_iters=200000)
    except Exception as e:
        return None, repr(e)
    return (float(pr.value) if pr.value is not None else None), pr.status


if __name__ == '__main__':
    tag, muf, rad, cutf, U = sys.argv[1:6]
    delta = float(sys.argv[6]) if len(sys.argv) > 6 else 1e-3
    r = float(rad)
    U = float(U)
    t0 = time.time()
    geo = indep.Geo()
    mu = indep.load_mu(muf, geo.nw)
    cuts = indep.load_cuts(cutf) if cutf != 'none' else None
    orc = indep.Rho(geo, cuts)
    best, bestE, T, nodes = indep.price(geo, mu, orc, r)
    near = []
    for E, v in orc.cache.items():
        if np.isfinite(v) and r < v <= r + delta:
            wgt = float(sum(mu[i] for i in geo.closure(E)))
            if wgt > U + 1e-9:
                near.append((E, v, wgt))
    near.sort(key=lambda t: t[1])
    checked = []
    for E, v, wgt in near[:40]:
        rv, st = rho_cvx(geo, E, cuts)
        checked.append({'rho_clarabel': v, 'rho_scs': rv, 'scs_status': st, 'closure_weight': wgt,
                        'confirmed_infeasible_at_r': (rv is not None and rv > r)})
    out = {'tag': tag, 'radius': r, 'claimed_U': U, 'indep_max_weight': best, 'near_miss_heavy_sets': len(near),
           'checked': checked, 'time': round(time.time() - t0, 1)}
    json.dump(out, open(os.path.join(HERE, 'results', 'near_%s.json' % tag), 'w'), indent=1)
    print(json.dumps(out)[:3000])
