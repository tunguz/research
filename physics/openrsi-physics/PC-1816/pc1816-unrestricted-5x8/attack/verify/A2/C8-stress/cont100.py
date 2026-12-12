#!/usr/bin/env python3
"""Continuation in s3 for a core at fixed s2, ending EXACTLY at the 2m edge s3 = 1/26:
many branches from near-exact solutions at s3 = 0.5/26, each tracked to s3 = 1/26 and polished.
Usage: python cont100.py CORE s2[,s2...] [starts] [branches]"""
import json
import os
import sys
import time

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import rlm  # noqa: E402

H = 1.0 / 26

if __name__ == '__main__':
    k = int(sys.argv[1])
    s2s = [float(x) for x in sys.argv[2].split(',')]
    starts = int(sys.argv[3]) if len(sys.argv) > 3 else 32
    nb = int(sys.argv[4]) if len(sys.argv) > 4 else 8
    edges, P = rlm.load_core(k)
    out_f = os.path.join(HERE, f'cont_core{k}.json')
    out = json.load(open(out_f)) if os.path.exists(out_f) else {}
    T0 = time.time()
    for s2 in s2s:
        path_s3 = list(np.geomspace(0.5 * H, H, 16))
        path_s3[-1] = H
        c0 = rlm.Core(P, edges, 13, (s2, path_s3[0]))
        ends = []
        for s in range(starts):
            U, _ = c0.random_start(np.random.default_rng(616000 + s))
            U, _, cc, _ = c0.lm(U, None, iters=1500)
            ends.append((cc, U))
        ends.sort(key=lambda e: e[0])
        res = []
        for cc, U in ends[:nb]:
            path = [(float(path_s3[0]), float(cc))]
            for s3 in path_s3[1:]:
                c = rlm.Core(P, edges, 13, (s2, s3))
                U, _, cst, _ = c.lm(U, None, iters=2500)
                path.append((float(s3), float(cst)))
            U, _, cend, _ = c.lm(U, None, iters=20000)
            res.append({'path': path, 'end_cost_at_2m_edge': float(cend), 'dmin': rlm.min_ray_distance(U)})
        res.sort(key=lambda r: r['end_cost_at_2m_edge'])
        out[f'{s2:.6f}'] = {'starts': starts, 'branches': res}
        json.dump(out, open(out_f, 'w'))
        print(f'[{time.time()-T0:5.0f}s] core {k} s2={s2}: branch start costs '
              f'{[f"{r["path"][0][1]:.1e}" for r in res]}; end costs at s3=1/26 '
              f'{[f"{r["end_cost_at_2m_edge"]:.2e}" for r in res]}', flush=True)
