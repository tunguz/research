#!/usr/bin/env python3
"""C8 stress: least residual of core 342 at FIXED states across the whole admissible region
(independent realizer rlm.py).  Region (s1 = 1): s3 >= 1/26, s3 <= s2 <= 1, s2 + s3 > 1.
States via A2's bilinear chart Q(u, v) (v = 0 is the excluded triangle edge), plus lines at
small triangle slack delta for many s3, plus random interior states.
Usage: python -B grid_scan.py OUT.json [--workers 2]
"""
import json, sys, time, os
import numpy as np
from multiprocessing import Pool
sys.dont_write_bytecode = True
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from rlm import solve_batch

M = 13
H = 1.0 / (2 * M)
P00, P10, P11, P01 = map(np.array, ([0.5, 0.5], [1 - H, H], [1.0, H], [1.0, 1.0]))


def Q(u, v):
    return (1 - u) * (1 - v) * P00 + u * (1 - v) * P10 + u * v * P11 + (1 - u) * v * P01


def job(args):
    tag, s2, s3, B, iters, seed = args
    t0 = time.time()
    c, U = solve_batch(5, EDGES, [1.0, s2 * s2, s3 * s3], B=B, iters=iters, seed=seed)
    c = np.sort(c)
    return {'tag': tag, 's2': float(s2), 's3': float(s3), 'triangle_slack': float(s2 + s3 - 1),
            's1_over_s3': float(1 / s3), 'min_res2': float(c[0]),
            'n_within_1pct_of_min': int(np.sum(c <= c[0] * 1.01 + 1e-300)),
            'quantiles': [float(q) for q in np.quantile(c, [0.1, 0.5, 0.9])], 'B': B, 'iters': iters,
            'time_s': time.time() - t0}


EDGES = json.load(open(os.path.join(HERE, 'core342.json')))['edges']

if __name__ == '__main__':
    out_f = sys.argv[1]
    workers = int(sys.argv[3]) if len(sys.argv) > 3 and sys.argv[2] == '--workers' else 2
    jobs = []
    us = [0.0, 0.1, 0.25, 0.4, 0.55, 0.7, 0.85, 0.95, 1.0]
    vs = [0.003, 0.01, 0.03, 0.1, 0.2, 0.35, 0.5, 0.7, 0.85, 1.0]
    k = 0
    for u in us:
        for v in vs:
            s2, s3 = Q(u, v)
            jobs.append((f'grid u={u} v={v}', s2, s3, 96, 2500, 1000 + k)); k += 1
    for s3 in [0.045, 0.055, 0.08, 0.1, 0.15, 0.2, 0.25, 0.3, 0.35, 0.4, 0.45, 0.495]:
        for d in [1e-2, 1e-3, 1e-4, 0.0]:
            jobs.append((f'edge s3={s3} d={d}', 1 - s3 + d, s3, 96, 2500, 1000 + k)); k += 1
    rng = np.random.default_rng(2026)
    for r in range(40):
        u, v = rng.uniform(0, 1), rng.uniform(0.002, 1)
        s2, s3 = Q(u, v)
        jobs.append((f'random u={u:.4f} v={v:.4f}', s2, s3, 64, 2500, 1000 + k)); k += 1
    res = []
    t0 = time.time()
    with Pool(workers) as pool:
        for r in pool.imap_unordered(job, jobs):
            res.append(r)
            print(f"[{time.time()-t0:6.0f}s] {r['tag']:<32} s=(1,{r['s2']:.6f},{r['s3']:.6f}) slack {r['triangle_slack']:.2e} min {r['min_res2']:.3e} n1% {r['n_within_1pct_of_min']}", flush=True)
            if len(res) % 5 == 0 or len(res) == len(jobs):
                json.dump({'core': 342, 'n_jobs': len(jobs), 'done': len(res), 'rows': res,
                           'time_s': time.time() - t0}, open(out_f, 'w'), indent=1)
