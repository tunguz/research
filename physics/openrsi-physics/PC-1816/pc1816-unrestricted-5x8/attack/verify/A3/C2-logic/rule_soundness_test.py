#!/usr/bin/env python3
"""Numerical soundness test of the metric-power rules on real configurations (C2 audit).

For exact cores whose certificate needs distinct rays, a realization WITH coincident rays
exists (A3 sanity_exact).  Find one (residual^2 < 1e-25, moderate cond(G)), then:
  1. find_obstruction(..., distinct_rays=False) and indep_check.closure(..., distinct=False)
     must report NO contradiction (a realization exists, so a contradiction would expose
     an unsound rule);
  2. every fact derived by indep_check.closure(distinct=False) must hold numerically at the
     realization: O(a,b,m): |a^* K^m b| small; P(a,b,k): a parallel to K^k b.
Steered vectors s_u = sqrt(g) * conj(phi_u), K = diag(1/g).
"""
import json
import sys

import numpy as np
from scipy.optimize import least_squares

HERE = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8'
sys.path.insert(0, HERE + '/attack/verify/A3/C2-logic')
sys.path.insert(1, HERE + '/followup')
import attack_realize as A  # noqa: E402
import indep_check as I  # noqa: E402
from check_metric_power_cores import find_obstruction  # noqa: E402


def realize(core, seeds=40):
    Pc, E, pairs = A.setup(core)
    n = 18 * Pc + 2
    best = None
    for s in range(seeds):
        rng = np.random.default_rng(777 + s)
        z0 = np.concatenate([rng.normal(size=18 * Pc), rng.uniform(-1, 1, size=2)])
        lb = np.full(n, -np.inf); ub = np.full(n, np.inf)
        lb[-2:], ub[-2:] = -3, 3
        h = 1e-7

        def f(z):
            return A.resid_batch(z[None, :], Pc, E, pairs, 0, 0)[0]

        def jac(z):
            Z = np.repeat(z[None, :], n + 1, axis=0)
            Z[1:] += h * np.eye(n)
            R = A.resid_batch(Z, Pc, E, pairs, 0, 0)
            return (R[1:] - R[0]).T / h
        sol = least_squares(f, z0, jac=jac, bounds=(lb, ub), method='trf', max_nfev=600,
                            xtol=1e-15, ftol=1e-15, gtol=1e-15)
        r2 = float(sol.fun @ sol.fun)
        if best is None or r2 < best[0]:
            best = (r2, sol.x)
        if r2 < 1e-26:
            break
    return best


def check(core):
    parts = sorted({u[0] for e in core for u in e})
    pi = {x: k for k, x in enumerate(parts)}
    r2, z = realize(core)
    Pc = len(parts)
    U, g = A.unpack(z[None, :], Pc)
    U, g = U[0], g[0]
    K = np.diag(1 / g)
    vec = {}
    for x in range(5):
        for i in range(3):
            if x in pi:
                vec[(x, i)] = np.sqrt(g) * np.conj(U[pi[x]][:, i])
    ob = find_obstruction(5, core, 6, False)
    contra, just, order = I.closure(5, core, 6, False)
    worstO, worstP, nO, nP = 0.0, 0.0, 0, 0
    for f in just:
        kind, a, b, m = f
        if a not in vec or b not in vec:
            continue
        va, vb = vec[a], vec[b]
        Km = np.diag(np.diag(K) ** m)
        if kind == 'O':
            val = abs(np.conj(va) @ Km @ vb) / (np.linalg.norm(va) * np.linalg.norm(Km @ vb))
            worstO = max(worstO, val); nO += 1
        else:
            w = Km @ vb
            c = abs(np.conj(va) @ w) / (np.linalg.norm(va) * np.linalg.norm(w))
            worstP = max(worstP, 1 - c); nP += 1
    dmin = 1.0
    for a in range(Pc):
        for b in range(a + 1, Pc):
            dmin = min(dmin, float(1 - (np.abs(np.conj(U[a]).T @ U[b]) ** 2).max()))
    return {'res2': r2, 'condG': float(g.max() / g.min()), 'dmin': dmin,
            'find_obstruction_coincident': None if ob is None else ob['rule'],
            'indep_coincident_contra': None if contra is None else contra[0],
            'n_O_facts_checked': nO, 'worst_O_violation': worstO,
            'n_P_facts_checked': nP, 'worst_P_violation': worstP}


if __name__ == '__main__':
    st = json.load(open(sys.argv[1]))
    out = sys.argv[2]
    nmax = int(sys.argv[3])
    info = st['core_info']
    sel = [i for i, x in enumerate(info) if x['kind'] == 'exact' and not x.get('exact_coincident')]
    rng = np.random.default_rng(4242)
    sel = sorted(rng.choice(sel, nmax, replace=False).tolist())
    rows = []
    for i in sel:
        r = check(st['cores'][i])
        r['core'] = i
        rows.append(r)
        print(json.dumps(r), flush=True)
        json.dump(rows, open(out, 'w'), indent=1)
