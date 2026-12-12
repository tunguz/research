#!/usr/bin/env python3
"""C8 positive control: every single-edge deletion of core 342 (13 edges) should be realizable
strictly inside the region (the loop's deletion filter found each of them realizable there).
Free-state search with triangle slack bounded below (v >= 1e-3), independent realizer."""
import json, sys, os, time
import numpy as np
from multiprocessing import Pool
sys.dont_write_bytecode = True
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from rlm_free import solve_free
EDGES = json.load(open(os.path.join(HERE, 'core342.json')))['edges']


def job(k):
    sub = EDGES[:k] + EDGES[k + 1:]
    c, U, X, s = solve_free(5, sub, B=48, iters=2500, seed=900 + k, v0=1e-3)
    i = int(np.argmin(c))
    return {'deleted_edge': EDGES[k], 'min_res2': float(c[i]), 's2': float(s[i, 0]), 's3': float(s[i, 1]),
            'triangle_slack': float(s[i, 0] + s[i, 1] - 1), 'n_below_1e-24': int(np.sum(c < 1e-24))}


if __name__ == '__main__':
    t0 = time.time()
    with Pool(2) as pool:
        res = pool.map(job, range(len(EDGES)))
    for r in res:
        print(f"minus {r['deleted_edge']}: min {r['min_res2']:.2e} at s=(1,{r['s2']:.4f},{r['s3']:.4f}) slack {r['triangle_slack']:.3e} starts<1e-24: {r['n_below_1e-24']}/48")
    json.dump({'rows': res, 'time_s': time.time() - t0}, open(os.path.join(HERE, 'results/positive_control.json'), 'w'), indent=1)
