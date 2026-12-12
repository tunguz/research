#!/usr/bin/env python3
"""Numerical illustration of the K<=4 reduction (exact argument: for fixed B the minimal sum q is an LP
over direction measures with 4 moment constraints, so a basic optimum has <=4 atoms; the 4-atom data
give B' containing B).  For random K=8 configurations (and the best K=6 configs from search2):
build B on a grid, h_B(u) for a direction set (sphere grid + the configuration's own directions),
solve the LP with HiGHS (basic solution), rebuild a <=4-direction configuration, compare measures.
Writes results/caratheodory.json."""
import json, os
import numpy as np
from scipy.optimize import linprog
import badset as bs
H = os.path.dirname(os.path.abspath(__file__))

def sphere_grid(N):
    k = np.arange(N); z = -1 + (2 * k + 1) / N; ga = np.pi * (3 - np.sqrt(5)); ph = ga * k
    rr = np.sqrt(1 - z ** 2); return np.stack([rr * np.cos(ph), rr * np.sin(ph), z], axis=1)

G = bs.hemisphere_grid(100000); U0 = sphere_grid(1500)
rng = np.random.default_rng(3)
cases = []
for it in range(400):
    s = np.array([1.0, rng.uniform(0.1, 1.0), 0.0]); s[2] = rng.uniform(0.05, min(0.5, s[1]))
    K = 8
    Zr = np.zeros((K, 2)); Zr[0, 0] = Zr[1, 1] = 1.0; tt = rng.normal(size=K) * 2; tt[0] += 4
    x = np.concatenate([Zr.ravel(), np.zeros(2 * K), tt]) + rng.uniform(0.1, 0.8) * rng.normal(size=5 * K)
    a, q = bs.config_from_x(x, K, s)   # perturbations of the extremal frame with K=8 (non-empty B)
    # make the bad set non-trivial: move q onto the 3 outcomes with largest upward component
    inB = ((G @ a.T) - q[None, :]).max(axis=1) <= 0
    if inB.sum() < 10:
        continue
    S, D, r = s[0] + s[1], s[0] - s[1], s[2]
    U = np.vstack([U0, a / np.linalg.norm(a, axis=1)[:, None]])
    hB = np.clip((G[inB] @ U.T).max(axis=0), 0, None)
    res = linprog(hB, A_eq=np.vstack([np.ones(len(U)), U.T]), b_eq=np.concatenate([[1.0], [0, 0, D / S]]),
                  bounds=(0, None), method='highs-ds')
    w = res.x; supp = np.where(w > 1e-12)[0]
    a2 = S * w[supp, None] * U[supp]; q2 = S * w[supp] * hB[supp]
    slack = r - q2.sum(); q2 = q2 + slack / len(q2)     # distribute leftover budget (only enlarges B')
    ok = bs.check_config(a2, q2, s, tol=1e-7)
    b0 = bs.bad_measure_exact(a, q, 8192); b2 = bs.bad_measure_exact(a2, q2, 8192)
    cases.append(dict(s=s.tolist(), K=K, LP_cost_times_S=float(S * res.fun), r=r, n_atoms=int(len(supp)),
                      feasible=ok, b_original=b0, b_reduced=b2, reduced_ge_original=bool(b2 >= b0 - 2e-4)))
summ = dict(n=len(cases), max_atoms=max(c['n_atoms'] for c in cases), all_feasible=all(c['feasible'] for c in cases),
            all_LP_le_r=all(c['LP_cost_times_S'] <= c['r'] + 1e-9 for c in cases),
            all_reduced_ge_original=all(c['reduced_ge_original'] for c in cases),
            min_gain=min(c['b_reduced'] - c['b_original'] for c in cases))
print(summ)
json.dump(dict(summary=summ, cases=cases), open(os.path.join(H, 'results', 'caratheodory.json'), 'w'), indent=1)
