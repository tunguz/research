#!/usr/bin/env python3
"""All heavy (closure weight > U) generator sets declared infeasible over W' in the
independent whole-W' pricing of the 5.31 dual: minimal normalized cut violation
with CVXPY+CLARABEL for every set, then CVXPY+SCS for the 15 smallest.
Numerical.  Writes results/heavy_infeasible_all.json."""
import json, os, sys, time
import numpy as np
import cvxpy as cp
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import indep  # noqa: E402

def violation(geo, E, cuts, solver):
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
    Hn = np.array([indep.phi(H / np.linalg.norm(H)) for H in cuts])
    s2 = np.sqrt(2.0)
    gv = cp.hstack([cp.real(G[0, 0]), cp.real(G[1, 1]), cp.real(G[2, 2]), s2 * cp.real(G[0, 1]), s2 * cp.imag(G[0, 1]),
                    s2 * cp.real(G[0, 2]), s2 * cp.imag(G[0, 2]), s2 * cp.real(G[1, 2]), s2 * cp.imag(G[1, 2])])
    cons = [cp.real(cp.trace(G)) == 1, Hn @ gv >= -t] + [X >> 0 for X in Xs]
    pr = cp.Problem(cp.Minimize(t), cons)
    if solver == 'SCS':
        pr.solve(solver=cp.SCS, eps=1e-9, max_iters=100000)
    else:
        pr.solve(solver=cp.CLARABEL)
    return (float(t.value) if t.value is not None else None), pr.status

if __name__ == '__main__':
    muf, cutf, U = sys.argv[1], sys.argv[2], float(sys.argv[3])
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
    rows = []
    for wgt, E in heavy:
        tv, st = violation(geo, E, cuts, 'CLARABEL')
        rows.append([wgt, E, tv, st])
    rows.sort(key=lambda r: (r[2] if r[2] is not None else -1))
    scs = []
    for wgt, E, tv, st in rows[:15]:
        t2, st2 = violation(geo, E, cuts, 'SCS')
        scs.append({'closure_weight': wgt, 'clarabel_violation': tv, 'clarabel_status': st, 'scs_violation': t2, 'scs_status': st2})
    vals = [r[2] for r in rows if r[2] is not None]
    out = {'indep_max_weight': best, 'claimed_U': U, 'heavy_infeasible_sets': len(heavy),
           'clarabel_min_violation': min(vals) if vals else None, 'clarabel_none': sum(1 for r in rows if r[2] is None),
           'clarabel_statuses': sorted(set(r[3] for r in rows)), 'smallest15_scs': scs, 'time': round(time.time() - t0, 1)}
    json.dump(out, open(os.path.join(HERE, 'results', 'heavy_infeasible_all.json'), 'w'), indent=1)
    print(json.dumps(out)[:3000])
