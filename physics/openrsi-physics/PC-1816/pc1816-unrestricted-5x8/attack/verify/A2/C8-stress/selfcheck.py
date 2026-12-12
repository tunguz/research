#!/usr/bin/env python3
"""Jacobian check (finite differences along the retraction), timing, and re-scoring of the
track's best points for cores 43/100/131 with this independent residual."""
import json
import sys
import time

import numpy as np

sys.path.insert(0, '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/attack/verify/A2/C8-stress')
import rlm  # noqa: E402

if __name__ == '__main__':
    rng = np.random.default_rng(3)
    for k in (43, 100, 131):
        edges, P = rlm.load_core(k)
        for fixed in (None, (0.97, 1 / 26)):
            c = rlm.Core(P, edges, 13, fixed)
            U, t = c.random_start(rng)
            J = c.jac(U, t)
            n = J.shape[1]
            Jn = np.zeros_like(J)
            h = 1e-6
            for p in range(n):
                d = np.zeros(n)
                d[p] = h
                U1, t1 = c.step(U, t, d)
                U2, t2 = c.step(U, t, -d)
                Jn[:, p] = (c.resid(U1, t1) - c.resid(U2, t2)) / (2 * h)
            print(k, 'fixed' if fixed else 'region', 'max|J-Jfd| =', f'{np.max(np.abs(J - Jn)):.2e}')
    # timing
    edges, P = rlm.load_core(43)
    c = rlm.Core(P, edges, 13, None)
    t0 = time.time()
    res = []
    for s in range(5):
        U, t = c.random_start(np.random.default_rng(s))
        U, t, cc, it = c.lm(U, t, iters=2000)
        res.append((cc, it, rlm.info(c, t)['s']))
    print('5 region starts on core 43: %.1fs' % (time.time() - t0), [(f'{a:.1e}', b, np.round(s, 4).tolist()) for a, b, s in res])
    # re-score the track's best points
    T = json.load(open(rlm.CORES_DIR + '/results/B8_table.json'))
    X = json.load(open(rlm.CORES_DIR + '/results/B8_extra_table.json'))
    for k in ('43', '100', '131'):
        for name, tab in (('table', T), ('extra', X)):
            r = tab[k]
            z = np.array(r['z_best'])
            edges, P = rlm.load_core(int(k))
            nv = 3 * P
            V = (z[:3 * nv] + 1j * z[3 * nv:6 * nv]).reshape(nv, 3)
            # polar-project each basis to an exact unitary, then score with the pure-adjacency residual
            U = []
            for x in range(P):
                W, _, Vh = np.linalg.svd(V[3 * x:3 * x + 3].T)
                U.append(W @ Vh)
            U = np.array(U)
            c = rlm.Core(P, edges, 13, None)
            t = z[6 * nv:6 * nv + 2]
            c0 = c.cost(U, t)
            U2, t2, c2, it = c.lm(U, t, iters=3000)
            print(k, name, f'track {r["best_residual2"]:.3e}; exact-unitary projection {c0:.3e}; '
                  f'after RLM {c2:.3e} ({it} it) s={np.round(rlm.info(c, t2)["s"], 6).tolist()} '
                  f'{rlm.info(c, t2).get("active")} dmin={rlm.min_ray_distance(U2):.1e}')
