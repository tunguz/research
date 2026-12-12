#!/usr/bin/env python3
"""Experiment 1: free-state search over the admissible region (m = 13, closed mode) with the
independent exact-unitary Riemannian LM, cores 43, 100, 131 (+ positive control).

Per core: N random starts x IT1 iterations, then the best KEEP endpoints are polished for
IT2 iterations (cost history logged to see whether it plateaus).  Every endpoint is re-scored
with the track's own region_real.Problem.cost.  Checkpoints after each core.
Usage: python stress_free.py N IT1 KEEP IT2 core[,core...] [deadline_seconds]
"""
import json
import os
import sys
import time

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import rlm  # noqa: E402


def control_core(rng, s, n_edges=12, P=5):
    """Greedy random realizable edge set at state s (positive control)."""
    g = np.array([1.0, s[1] ** 2, s[2] ** 2])
    while True:
        U = [rlm.rand_unitary(rng)]
        edges = []
        ok = True
        for y in range(1, P):
            vecs = []
            for j in range(3):
                cap = 2 - j
                # pick up to cap constraints from earlier settings
                ncons = rng.integers(0, cap + 1) if cap > 0 else 0
                cons = []
                cand = [(x, i) for x in range(y) for i in range(3)]
                rng.shuffle(cand)
                for (x, i) in cand[:ncons]:
                    cons.append((x, i))
                rows = [v.conj() for v in vecs] + [(g * U[x][:, i]).conj() for (x, i) in cons]
                if rows:
                    M = np.array(rows)
                    _, S, Vh = np.linalg.svd(M)
                    null = Vh[len(rows):].conj().T     # basis of {v : M v = 0}
                    if null.shape[1] == 0:
                        ok = False
                        break
                    coef = rng.normal(size=null.shape[1]) + 1j * rng.normal(size=null.shape[1])
                    v = null @ coef
                else:
                    v = rng.normal(size=3) + 1j * rng.normal(size=3)
                v = v / np.linalg.norm(v)
                vecs.append(v)
                edges += [((x, i), (y, j)) for (x, i) in cons]
            if not ok:
                break
            U.append(np.array(vecs).T)
        if ok and len(edges) >= n_edges:
            return edges[:n_edges] if len(edges) > n_edges else edges, np.array(U)


if __name__ == '__main__':
    N, IT1, KEEP, IT2 = (int(a) for a in sys.argv[1:5])
    ks = sys.argv[5].split(',')
    deadline = float(sys.argv[6]) if len(sys.argv) > 6 else 1e9
    out_f = os.path.join(HERE, 'free_results.json')
    out = json.load(open(out_f)) if os.path.exists(out_f) else {}
    T0 = time.time()
    for kk in ks:
        if kk == 'control':
            rng = np.random.default_rng(12345)
            edges, Utrue = control_core(rng, (1.0, 0.975, 0.05))
            P = 5
            c = rlm.Core(P, edges, 13, None)
            gtrue = (1.0, 0.975, 0.05)
            ctrue = rlm.Core(P, edges, 13, (0.975, 0.05)).cost(Utrue, None)
            meta = {'edges': [list(map(list, e)) for e in edges], 'true_state': gtrue, 'cost_at_construction': ctrue}
        else:
            edges, P = rlm.load_core(int(kk))
            c = rlm.Core(P, edges, 13, None)
            meta = {}
        t0 = time.time()
        ends = []
        for s in range(N):
            if time.time() - T0 > deadline:
                break
            U, t = c.random_start(np.random.default_rng(900000 + 1000 * (int(kk) if kk.isdigit() else 7) + s))
            U, t, cc, it = c.lm(U, t, iters=IT1)
            ends.append((cc, s, U, t))
        ends.sort(key=lambda e: e[0])
        costs = np.array([e[0] for e in ends])
        pol = []
        for cc, s, U, t in ends[:KEEP]:
            if time.time() - T0 > deadline:
                break
            U2, t2, c2, it, hist = c.lm(U, t, iters=IT2, hist_every=max(1, IT2 // 10))
            rr, st = c.rr_cost(U2, t2)
            inf = rlm.info(c, t2)
            pol.append({'seed': int(s), 'stage1_cost': float(cc), 'polished_cost': float(c2), 'iters': int(it),
                        'region_real_cost': float(rr), 's': inf['s'], 'active': inf['active'],
                        'triangle_slack': inf['triangle_slack'], 'bound_slack_2m': inf['bound_slack_2m'],
                        'dmin': rlm.min_ray_distance(U2), 'history': [(int(a), float(b)) for a, b in hist],
                        'U': [[[ [float(z.real), float(z.imag)] for z in row] for row in Ux] for Ux in U2],
                        't': [float(v) for v in t2]})
        pol.sort(key=lambda p: p['polished_cost'])
        out[kk] = dict(meta, starts=len(ends), it1=IT1, keep=KEEP, it2=IT2,
                       stage1={'min': float(costs.min()), 'median': float(np.median(costs)),
                               'n_below_1e-16': int(np.sum(costs < 1e-16)), 'n_below_3e-17': int(np.sum(costs < 3e-17)),
                               'n_below_1e-20': int(np.sum(costs < 1e-20))},
                       polished=pol, seconds=time.time() - t0)
        json.dump(out, open(out_f, 'w'))
        b = pol[0] if pol else None
        print(f'[{time.time()-T0:6.0f}s] core {kk}: {len(ends)} starts, stage1 min {costs.min():.2e} median {np.median(costs):.2e} '
              f'#<3e-17 {int(np.sum(costs < 3e-17))}; best polished {b["polished_cost"]:.3e} (rr {b["region_real_cost"]:.3e}) '
              f's=(1,{b["s"][1]:.5f},{b["s"][2]:.5f}) {b["active"]} tri_slack {b["triangle_slack"]:.2e} dmin {b["dmin"]:.1e} '
              f'hist {[f"{h[1]:.1e}" for h in b["history"]]}', flush=True)
