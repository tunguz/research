#!/usr/bin/env python3
"""Self-tests for region_real: Jacobian vs finite differences, region map, timing, known patterns."""
import json
import os
import sys
import time
from multiprocessing import Pool

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import region_real as RR  # noqa: E402

CASES = [
    ('8-edge core (expect no)', [((0, 1), (1, 1)), ((0, 1), (2, 1)), ((0, 2), (2, 0)), ((0, 2), (2, 1)),
                                 ((1, 0), (2, 0)), ((1, 0), (2, 2)), ((1, 1), (2, 1)), ((1, 1), (2, 2))], 3),
    ('perfect matching (expect yes)', [((0, 0), (1, 0)), ((0, 1), (1, 1)), ((0, 2), (1, 2))], 2),
    ('5-edge path (expect yes)', [((0, 0), (1, 0)), ((0, 0), (1, 1)), ((0, 1), (1, 2)), ((0, 2), (1, 1)),
                                  ((0, 2), (1, 2))], 2),
    ('triangle (expect yes)', [((0, 0), (1, 0)), ((1, 0), (2, 0)), ((0, 0), (2, 0))], 3),
]


def fd_check():
    rng = np.random.default_rng(1)
    st = json.load(open(os.path.join(HERE, '../../../nonmax/results/cegar_B8_state.json')))
    C = [tuple(map(tuple, e)) for e in st['cores'][0]]
    for mode in ('closed', 'open'):
        pb = RR.Problem(5, C, 13, mode, lines=[0], line_alice=[((0, 1), 0)], line_line=())
        z = pb.start(rng)
        J = pb.jac(z)
        Jn = np.zeros_like(J)
        h = 1e-7
        for k in range(len(z)):
            e = np.zeros_like(z)
            e[k] = h
            Jn[:, k] = (pb.fun(z + e) - pb.fun(z - e)) / (2 * h)
        print(f'[{mode}] max |J - J_fd| = {np.max(np.abs(J - Jn)):.2e}  (|J|max {np.max(np.abs(J)):.2f})')
    # region corners
    for m in (13, 15):
        R = RR.Region(m, 'closed')
        for (u, v) in [(0, 0), (1, 0), (1, 1), (0, 1), (0.5, 0.5)]:
            inf = R.info(R.params(u, v))
            print(m, (u, v), np.round(inf['amplitudes_s1_1'], 6), inf['active'],
                  f"tri {inf['triangle_slack']:.3g} 2m {inf['bound_slack_2m']:.3g}")
        # random points satisfy constraints
        rr = np.random.default_rng(0)
        ok = True
        for _ in range(20000):
            inf = R.info(R.random_t(rr))
            s1, s2, s3 = inf['amplitudes_s1_1']
            ok &= (s1 >= s2 - 1e-15) and (s2 >= s3 - 1e-15) and (s1 <= s2 + s3 + 1e-15) and (s1 <= 2 * m * s3 + 1e-12)
        print(m, 'all random closed-mode points inside closure:', ok)


if __name__ == '__main__':
    fd_check()
    st = json.load(open(os.path.join(HERE, '../../../nonmax/results/cegar_B8_state.json')))
    C = [tuple(map(tuple, e)) for e in st['cores'][5]]
    pb = RR.Problem(5, C, 13, 'closed')
    z = pb.start(np.random.default_rng(0))
    t0 = time.time()
    for _ in range(500):
        pb.fun(z)
    t1 = time.time()
    for _ in range(500):
        pb.jac(z)
    t2 = time.time()
    print(f'fun {1e6*(t1-t0)/500:.0f} us, jac {1e6*(t2-t1)/500:.0f} us; n={pb.n} mres={pb.mres}')
    for nf in (500, 1500, 5000):
        t0 = time.time()
        cs = []
        for s in range(4):
            c, zz, nfe = pb.solve(s, nf)
            cs.append((c, nfe))
        print(f'max_nfev {nf}: {(time.time()-t0)/4:.2f}s per start; results {[(f"{c:.1e}", n) for c, n in cs]}')
    with Pool(8) as pool:
        for name, E, P in CASES:
            for mode in ('closed', 'open'):
                t = time.time()
                ok, c, z = RR.test(E, P, pool, 32, m=13, mode=mode, polish=2, polish_nfev=5000)
                inf = RR.Problem(P, E, 13, mode).describe(z, E)
                print(f'{name} [{mode}]: realizable={ok} residual^2={c:.2e} state={np.round(inf["amplitudes_s1_1"], 4)} '
                      f'active={inf["active"]} dmin={inf["min_ray_distance_across_settings"]:.2e} ({time.time()-t:.1f}s)',
                      flush=True)
