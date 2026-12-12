#!/usr/bin/env python3
"""Experiments 2-3 with the independent exact-unitary Riemannian LM, cores 43, 100, 131.

E3 (continuation): at fixed s2, solve at s3 = 0.5/26 (near-exact solutions exist there), then
   raise s3 in small steps up to 1.3/26, re-solving from the previous point; the residual of the
   tracked branches is recorded (scaling in s3, value at the 2m edge s3 = 1/26).
E2 (fixed-state grid): states on the 2m edge s3 = 1/26 for a grid of s2 (incl. just inside the
   triangle corner and g1 = g2) plus a few interior states; random starts + polish per state.
Usage: python stress_fixed.py STARTS IT1 IT2 core[,core...] [deadline_seconds]
"""
import json
import os
import sys
import time

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import rlm  # noqa: E402

H = 1.0 / 26
BEST_S2 = {43: 0.99884, 100: 0.97, 131: 1 - H + 1e-6}
EDGE_S2 = [1 - H + 1e-6, 0.9625, 0.965, 0.9675, 0.97, 0.975, 0.98, 0.985, 0.99, 0.995, 0.9988, 1.0]
INTERIOR = [(0.99, 0.045), (0.98, 0.06), (0.995, 0.1), (0.95, 0.2)]


def best_of(c, starts, it1, it2, seed0, keep=2):
    ends = []
    for s in range(starts):
        U, t = c.random_start(np.random.default_rng(seed0 + s))
        U, t, cc, _ = c.lm(U, t, iters=it1)
        ends.append((cc, U, t))
    ends.sort(key=lambda e: e[0])
    pol = []
    for cc, U, t in ends[:keep]:
        U2, t2, c2, _ = c.lm(U, t, iters=it2)
        pol.append((c2, U2))
    pol.sort(key=lambda p: p[0])
    return ends, pol


if __name__ == '__main__':
    STARTS, IT1, IT2 = (int(a) for a in sys.argv[1:4])
    ks = [int(k) for k in sys.argv[4].split(',')]
    deadline = float(sys.argv[5]) if len(sys.argv) > 5 else 1e9
    out_f = os.path.join(HERE, 'fixed_results.json')
    out = json.load(open(out_f)) if os.path.exists(out_f) else {}
    T0 = time.time()
    # ---- E3: continuation in s3
    for k in ks:
        edges, P = rlm.load_core(k)
        s2 = BEST_S2[k]
        s3_path = list(np.geomspace(0.5 * H, 1.3 * H, 25))
        c0 = rlm.Core(P, edges, 13, (s2, s3_path[0]))
        ends, pol = best_of(c0, STARTS, IT1, IT2, 500000 + 1000 * k, keep=4)
        branches = []
        for b, (cst, U) in enumerate(pol):
            path = [(float(s3_path[0]), float(cst))]
            for s3 in s3_path[1:]:
                c = rlm.Core(P, edges, 13, (s2, s3))
                U, _, cst, _ = c.lm(U, None, iters=3000)
                path.append((float(s3), float(cst)))
            branches.append(path)
        # log-log slope between consecutive points of the best branch
        cont = {'s2': s2, 'branches': branches}
        at_edge = []
        for path in branches:
            # value at s3 = 1/26 by interpolation in log-log between neighbours
            xs = np.log([p[0] for p in path])
            ys = np.log([max(p[1], 1e-300) for p in path])
            at_edge.append(float(np.exp(np.interp(np.log(H), xs, ys))))
            sl = np.polyfit(xs, ys, 1)[0]
            cont.setdefault('loglog_slope', []).append(float(sl))
        cont['interp_at_2m_edge'] = at_edge
        out.setdefault(str(k), {})['continuation'] = cont
        json.dump(out, open(out_f, 'w'))
        print(f'[{time.time()-T0:6.0f}s] core {k} continuation at s2={s2}: start costs {[f"{p[0][1]:.1e}" for p in branches]}; '
              f'at s3=1/26 (interp) {[f"{v:.2e}" for v in at_edge]}; slopes {[f"{v:.1f}" for v in cont["loglog_slope"]]}',
              flush=True)
        for path in branches[:2]:
            print('    path:', ', '.join(f'{p[0]*26:.3f}/26:{p[1]:.1e}' for p in path[::3]), flush=True)
    # ---- E2: fixed-state grid
    for k in ks:
        edges, P = rlm.load_core(k)
        grid = {}
        states = [(s2, H) for s2 in EDGE_S2] + INTERIOR
        for n, (s2, s3) in enumerate(states):
            if time.time() - T0 > deadline:
                break
            c = rlm.Core(P, edges, 13, (s2, s3))
            ends, pol = best_of(c, STARTS, IT1, IT2, 700000 + 1000 * k + 50 * n, keep=2)
            costs = np.array([e[0] for e in ends])
            grid[f'{s2:.6f},{s3:.6f}'] = {'stage1_min': float(costs.min()), 'stage1_median': float(np.median(costs)),
                                          'polished_min': float(pol[0][0]), 'inside_triangle': bool(s2 + s3 > 1),
                                          'dmin': rlm.min_ray_distance(pol[0][1])}
            out[str(k)]['grid'] = grid
            json.dump(out, open(out_f, 'w'))
            print(f'[{time.time()-T0:6.0f}s] core {k} state (1,{s2:.6f},{s3:.6f}) tri {s2+s3-1:+.1e}: stage1 min {costs.min():.2e}, '
                  f'polished {pol[0][0]:.3e}', flush=True)
