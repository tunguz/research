#!/usr/bin/env python3
"""K4-stress step 4: replay the track's part-A random stream (same seed, same calls as
test_bounds.part_A / recheck_A.py) and evaluate EVERY frame and rule with the independent adaptive
quadrature (the track re-evaluated only frames whose grid ratio exceeded 0.97, while its grid errors
reached +5%, so a true violation could have hidden below the 0.97 filter).
Writes results/replayA.json.  NUMERICAL.
"""
import json
import os
import sys
import time

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, 'repro'))
import core as C
import indep as I


def main():
    t0 = time.time()
    rng = np.random.default_rng(20261207)
    G = {True: C.sphere_grid(100000, True), False: C.sphere_grid(200000, False)}
    recs = []
    for it in range(600):
        u = rng.random()
        s3 = 10 ** rng.uniform(-2.5, -0.6)
        if u < 0.25:
            s2 = 1.0
        elif u < 0.5:
            s2 = 1.0 - rng.uniform(0, 1) * s3
        else:
            s2 = rng.uniform(max(s3, 0.3), 1.0)
        s = np.array([1.0, s2, s3])
        K = int(rng.integers(2, 7))
        V = C.structured_frame(rng.normal(size=5 * K), K, s) if rng.random() < 0.7 else \
            C.filtered_frame(C.random_povm(int(rng.integers(2, 8)), rng), s, 'B')[1]
        for r in C.RULES:
            bd = C.bound(r, s)
            assert abs(bd - I.bound(r, s)) < 1e-12 * max(1, bd)
            grid = C.bad_measure(V, G[C.is_hemi(r)], r, s) / bd
            mq, err = I.measure_quad(V, r, s)
            recs.append(dict(it=it, rule=r, s=list(s), rows=len(V), grid_ratio=grid, quad_ratio=mq / bd,
                             quad_err_ratio=err / bd))
    out = dict(n=len(recs), seconds=time.time() - t0)
    out['max_quad_ratio_by_rule'] = {r: max(d['quad_ratio'] for d in recs if d['rule'] == r) for r in C.RULES}
    out['max_grid_ratio_by_rule'] = {r: max(d['grid_ratio'] for d in recs if d['rule'] == r) for r in C.RULES}
    out['n_quad_ratio_above_1_plus_1e-9'] = sum(d['quad_ratio'] > 1 + 1e-9 for d in recs)
    out['n_quad_above_0.97_but_grid_below_0.97'] = sum(d['quad_ratio'] > 0.97 and d['grid_ratio'] <= 0.97 for d in recs)
    out['max_abs_grid_minus_quad_ratio'] = max(abs(d['grid_ratio'] - d['quad_ratio']) for d in recs)
    top = sorted(recs, key=lambda d: -d['quad_ratio'])[:12]
    out['top'] = top
    out['records'] = recs
    print(json.dumps({k: v for k, v in out.items() if k not in ('records',)}, default=float, indent=0), flush=True)
    json.dump(out, open(os.path.join(HERE, 'results', 'replayA.json'), 'w'), indent=1, default=float)


if __name__ == '__main__':
    main()
