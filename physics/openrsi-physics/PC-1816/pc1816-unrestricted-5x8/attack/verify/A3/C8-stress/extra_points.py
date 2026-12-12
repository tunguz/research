#!/usr/bin/env python3
"""C8 stress, part 3: (i) independent reproduction of scan342 points at s3 = 0.0668;
(ii) states that satisfy the triangle condition but violate the 2m bound (s3 < 1/26), to see
whether the block of core 342 could rest on the 2m bound as well.  Fixed states, rlm.py."""
import json, sys, os, time
import numpy as np
from multiprocessing import Pool
sys.dont_write_bytecode = True
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from rlm import solve_batch
EDGES = json.load(open(os.path.join(HERE, 'core342.json')))['edges']


def job(a):
    tag, s2, s3, seed = a
    c, U = solve_batch(5, EDGES, [1.0, s2 * s2, s3 * s3], B=96, iters=3000, seed=seed)
    c = np.sort(c)
    return {'tag': tag, 's2': s2, 's3': s3, 'triangle_slack': s2 + s3 - 1, 's1_over_s3': 1 / s3,
            'min_res2': float(c[0]), 'n_within_1pct': int(np.sum(c <= 1.01 * c[0]))}


if __name__ == '__main__':
    jobs = [('s3=0.0668 d=1e-3', 1 - 0.0668 + 1e-3, 0.0668, 1), ('s3=0.0668 d=1e-6', 1 - 0.0668 + 1e-6, 0.0668, 2)]
    for s3 in (0.03, 0.02, 0.01):
        for d in (1e-2, 1e-3):
            jobs.append((f's3={s3} d={d} (2m violated)', 1 - s3 + d, s3, int(1e4 * s3 + 1e3 * d)))
    t0 = time.time()
    with Pool(2) as pool:
        res = pool.map(job, jobs)
    for r in res:
        print(f"{r['tag']:<30} s=(1,{r['s2']:.7f},{r['s3']}) slack {r['triangle_slack']:.1e} s1/s3 {r['s1_over_s3']:.1f} min {r['min_res2']:.3e} ratio/d^2 {r['min_res2']/r['triangle_slack']**2:.3e} n1% {r['n_within_1pct']}")
    json.dump({'rows': res, 'time_s': time.time() - t0}, open(os.path.join(HERE, 'results/extra_points.json'), 'w'), indent=1)
