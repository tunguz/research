#!/usr/bin/env python3
"""C8 stress, part 2: LM with the STATE FREE but kept strictly inside the region.
 (a) line mode: s3 fixed on a fine grid, s2 = 1 - s3 + d0 + t^2 (triangle slack >= d0);
 (b) region mode: (u, v) free with v >= v0 (slack bounded below), random starts.
A zero (residual^2 < 1e-24) found here would be a realization strictly inside the region.
Usage: python -B free_scan.py OUT.json
"""
import json, sys, time, os
import numpy as np
from multiprocessing import Pool
sys.dont_write_bytecode = True
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from rlm_free import solve_free

EDGES = json.load(open(os.path.join(HERE, 'core342.json')))['edges']


def job(args):
    tag, line, v0, B, iters, seed = args
    t0 = time.time()
    c, U, X, s = solve_free(5, EDGES, B=B, iters=iters, seed=seed, v0=v0, line=line)
    k = int(np.argmin(c))
    s2, s3 = float(s[k, 0]), float(s[k, 1])
    order = np.argsort(c)[:5]
    return {'tag': tag, 'line': line, 'v0': v0, 'min_res2': float(c[k]), 'argmin_s2': s2, 'argmin_s3': s3,
            'argmin_triangle_slack': s2 + s3 - 1, 'argmin_s1_over_s3': 1 / s3,
            'best5': [[float(c[i]), float(s[i, 0]), float(s[i, 1])] for i in order],
            'B': B, 'iters': iters, 'time_s': time.time() - t0}


if __name__ == '__main__':
    out_f = sys.argv[1]
    jobs = []
    k = 0
    for s3 in [0.04, 0.07, 0.1, 0.12, 0.14, 0.16, 0.18, 0.2, 0.22, 0.24, 0.26, 0.28, 0.3, 0.35]:
        jobs.append((f'line s3={s3} d0=1e-5', (s3, 1e-5), None, 64, 3000, 5000 + k)); k += 1
    for r in range(10):
        jobs.append((f'region v0=1e-3 batch{r}', None, 1e-3, 64, 3000, 6000 + k)); k += 1
    res = []
    t0 = time.time()
    with Pool(2) as pool:
        for r in pool.imap_unordered(job, jobs):
            res.append(r)
            print(f"[{time.time()-t0:6.0f}s] {r['tag']:<26} min {r['min_res2']:.3e} at s=(1,{r['argmin_s2']:.6f},{r['argmin_s3']:.6f}) slack {r['argmin_triangle_slack']:.3e} s1/s3 {r['argmin_s1_over_s3']:.2f}", flush=True)
            json.dump({'core': 342, 'n_jobs': len(jobs), 'done': len(res), 'rows': res, 'time_s': time.time() - t0},
                      open(out_f, 'w'), indent=1)
