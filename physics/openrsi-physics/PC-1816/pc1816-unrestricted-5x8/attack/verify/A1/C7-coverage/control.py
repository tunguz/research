#!/usr/bin/env python3
"""Positive controls for the C7 search machinery.

P1 (detection power): run the same optimiser family (DE + Nelder-Mead, K=4, same parametrisation)
   on the RELAXED set R = {n in H : sum_k (n.a_k)^+ <= r}, which contains B.  If the machinery
   can find measures above r/s1 when they exist, it should find them here (the track states that
   two nearly parallel axes push R above r/s1).  Also evaluates an explicit two-tilted-axes family.
P2 (Track's part-C optimiser on R): the track's own smoothed-Powell routine is not re-run here;
   P1 uses this folder's optimiser.
Writes results/control.json.
"""
import json
import os
import time
import numpy as np
from scipy.optimize import differential_evolution, minimize
import badset as bs

HERE = os.path.dirname(os.path.abspath(__file__))


def tilted_pair(s, beta):
    """Up-vectors l(+-sin b,0,cos b), down-vector -(2 l cos b - D) z, plus a horizontal +-y pair
    to fix the total length; valid when the lengths are nonnegative."""
    S, D = s[0] + s[1], s[0] - s[1]
    l = s[0] / 2.0
    down = 2 * l * np.cos(beta) - D
    h = (S - 2 * l - down) / 2.0
    if down < 0 or h < -1e-12:
        return None
    a = [[l * np.sin(beta), 0, l * np.cos(beta)], [-l * np.sin(beta), 0, l * np.cos(beta)], [0, 0, -down]]
    if h > 1e-12:
        a += [[0, h, 0], [0, -h, 0]]
    return np.array(a)


def main():
    t0 = time.time()
    G = bs.hemisphere_grid(60000, rotate=0.17)
    Gf = bs.hemisphere_grid(400000)
    out = dict(P1=[])
    rng = np.random.default_rng(7)
    for s in (np.array([1.0, 1.0, 0.05]), np.array([1.0, 0.6, 0.05])):
        r = s[2]
        target = r / s[0]
        rec = dict(s=s.tolist(), r_over_s1=target)
        # explicit family
        fam = []
        for beta in np.linspace(0.0, 0.3, 31):
            a = tilted_pair(s, beta)
            if a is None:
                continue
            fam.append((float(beta), bs.relaxed_measure_grid(a, np.zeros(len(a)), Gf, r) / target))
        rec['tilted_pair_family_ratio_max'] = max(f[1] for f in fam)
        rec['tilted_pair_family_argmax_beta'] = max(fam, key=lambda f: f[1])[0]
        # optimiser on relaxed objective
        K = 4

        def f(x):
            a, q = bs.config_from_x(x, K, s)
            return -bs.relaxed_measure_grid(a, q, G, r)

        bounds = [(-2.5, 2.5)] * (4 * K) + [(-10, 10)] * K
        de = differential_evolution(f, bounds, maxiter=120, popsize=10, tol=1e-10, seed=3, polish=False, init='sobol')
        best_x, best_v = de.x, -de.fun
        loc = []
        for i in range(6):
            x0 = rng.normal(size=5 * K)
            o = minimize(f, x0, method='Nelder-Mead', options=dict(maxfev=2000, adaptive=True))
            loc.append(-o.fun / target)
            if -o.fun > best_v:
                best_x, best_v = o.x, -o.fun
        a, q = bs.config_from_x(best_x, K, s)
        rec['optimiser_relaxed_ratio_fine'] = bs.relaxed_measure_grid(a, q, Gf, r) / target
        rec['optimiser_relaxed_ratio_DE_coarse'] = -de.fun / target
        rec['optimiser_relaxed_ratio_local_coarse'] = loc
        rec['optimiser_true_B_ratio_same_config'] = bs.bad_measure_exact(a, q, 8192) / target
        rec['best_a'] = a.tolist()
        print(rec, flush=True)
        out['P1'].append(rec)
        json.dump(out, open(os.path.join(HERE, 'results', 'control.json'), 'w'), indent=1, default=float)
    out['seconds'] = time.time() - t0
    json.dump(out, open(os.path.join(HERE, 'results', 'control.json'), 'w'), indent=1, default=float)


if __name__ == '__main__':
    main()
