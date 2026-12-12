#!/usr/bin/env python3
"""Re-price a stored best dual (checkpoint mu) of a piece run with a FRESH
oracle (no cache carried over), to check the logged Farley bound
sum(mu)/max(1,U).  Then re-check the argmax word set's region feasibility
with an independent CVXPY formulation (different modelling path, SCS and
Clarabel through CVXPY).

Usage: reprice.py CKPT.json CUTS.json EXTRA.json OUT.json [node_budget]
Numerical (floating point).
"""
import json
import os
import sys
import time

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from geom import Geometry  # noqa: E402
from oracle import RegionOracle3, CompositeOracle, hmat  # noqa: E402
import cg  # noqa: E402


def cvx_check(geo, E, Hs):
    import cvxpy as cp
    L, Pl = geo.gens_of(E)
    G = cp.Variable((3, 3), hermitian=True)
    t = cp.Variable()
    cons = [cp.real(cp.trace(G)) == 1]
    expr = 0
    cs = cp.Variable(len(L), nonneg=True) if L else None
    if L:
        for k, g in enumerate(L):
            v = geo.lines_f[g]
            expr = expr + cs[k] * np.outer(v, v.conj())
    Xs = []
    for p in Pl:
        X = cp.Variable((2, 2), hermitian=True)
        cons.append(X >> 0)
        U = geo.planes_f[p]
        expr = expr + U @ X @ U.conj().T
        Xs.append(X)
    cons.append(G == expr)
    for H in Hs:
        Hn = H / np.linalg.norm(H)
        cons.append(cp.real(cp.trace(Hn @ G)) >= t)
    cons.append(t <= 1)
    prob = cp.Problem(cp.Maximize(t), cons)
    out = {}
    for solver in ('CLARABEL', 'SCS'):
        try:
            prob.solve(solver=solver)
            out[solver] = {'status': prob.status, 'max_min_cut_slack': float(t.value) if t.value is not None else None}
        except Exception as e:  # noqa: BLE001
            out[solver] = {'error': str(e)[:200]}
    return out


def main():
    ck, cutsf, extraf, outf = sys.argv[1:5]
    budget = int(sys.argv[5]) if len(sys.argv) > 5 else 20000
    geo = Geometry()
    d = json.load(open(ck))
    mu = np.zeros(geo.nw)
    for k, v in d['mu'].items():
        mu[int(k)] = v
    cuts = [hmat(c['H']) for c in json.load(open(cutsf))['cuts']]
    extra = [hmat(x) for x in json.load(open(extraf))] if extraf != 'none' else []
    reg = RegionOracle3(geo, cuts + extra)
    ro = CompositeOracle(geo, reg, [])
    t0 = time.time()
    best, bestE, U, nodes, exact = cg.price_best_first(geo, mu, ro, budget)
    t1 = time.time() - t0
    T = cg.mask_bits(geo.closure(bestE)) if bestE is not None else []
    muT = float(sum(mu[w] for w in T))
    res = {'ckpt': ck, 'logged_best_lb': d.get('best_lb'), 'logged_best_cap': d.get('best_cap'),
           'mu_sum': float(mu.sum()), 'n_support': int((mu > 1e-12).sum()),
           'fresh_price_best': float(best), 'fresh_U': float(U), 'exact': bool(exact), 'nodes': int(nodes),
           'fresh_farley': float(mu.sum() / max(1.0, U)), 'pricing_time_s': round(t1, 1),
           'oracle_stats': ro.stats, 'argmax_closure_size': len(T), 'mu_of_argmax_closure': muT}
    print(json.dumps(res), flush=True)
    if bestE is not None:
        res['cvxpy_feasibility_of_argmax'] = cvx_check(geo, bestE, cuts + extra)
    json.dump(res, open(outf, 'w'), indent=1)
    print(json.dumps(res), flush=True)


if __name__ == '__main__':
    main()
