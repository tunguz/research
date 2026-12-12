#!/usr/bin/env python3
"""Side remark (a): for a fixed bad-set shape B in H, the cheapest s3 needed to realise it,
c_LP(a) = min { sum p_j max(0, max_B n.u_j) : p >= 0, sum p_j = 1 + a, sum p_j u_j = (1 - a) z }   (s1 = 1),
is non-increasing in a = s2/s1 (LP duality + convexity argument), so s1 = s2 is the hardest case.
Numerical check on random shapes B (intersections of cap complements with H), directions on a 2500-point grid."""
import numpy as np, sys, os, json
from scipy.optimize import linprog
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, os.path.join(HERE, 'repro'))
import frames as F
def fib(N):
    k = np.arange(N); z = -1 + (2 * k + 1) / N; ph = np.pi * (3 - np.sqrt(5)) * k; r = np.sqrt(1 - z * z)
    return np.stack([r * np.cos(ph), r * np.sin(ph), z], 1)
U = np.vstack([fib(2500), [[0, 0, 1.0], [0, 0, -1.0]]])
G = F.hemisphere_grid(60000, rotate=0.9)
rng = np.random.default_rng(5)
avals = [0.2, 0.5, 0.8, 0.95, 1.0]
viol, n, worst = 0, 0, 0.0
for it in range(150):
    J = int(rng.integers(1, 6)); H = rng.normal(size=(J, 3)); H[:, 2] += rng.uniform(0, 2)
    H /= np.linalg.norm(H, axis=1, keepdims=True); T = rng.uniform(0.0, 0.7, size=J)
    mask = (G @ H.T <= T[None, :]).all(1)
    if mask.sum() < 30: continue
    Phi = np.maximum(0, (G[mask] @ U.T).max(0))
    costs = []
    for a in avals:
        r = linprog(Phi, A_eq=np.vstack([np.ones(len(U)), U.T]), b_eq=[1 + a, 0, 0, 1 - a], bounds=(0, None), method='highs')
        costs.append(r.fun)
    d = np.diff(costs); n += 1
    worst = max(worst, float(d.max()))
    viol += int((d > 1e-9).any())
    if it < 3: print('mu=%.4f' % mask.mean(), ['%.5f' % c for c in costs])
res = dict(shapes=n, a_values=avals, shapes_with_increase_above_1e_minus_9=viol, max_increase=worst)
print(res); json.dump(res, open(os.path.join(HERE, 'results', 'monotone_check.json'), 'w'), indent=1)
