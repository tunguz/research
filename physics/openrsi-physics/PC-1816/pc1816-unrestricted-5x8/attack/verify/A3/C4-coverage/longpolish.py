#!/usr/bin/env python3
"""Long LM polish of core IDX (coincident_state.json) at ONE fixed state (s2, s3), s1 = 1.
30 random starts (nfev 4000), then the best 2 are polished in stages of 50k evaluations; after
each stage the squared residual, the least ray distance across settings and the triangle slack
are printed, and the best vectors are saved (numerical evidence only).
Usage: python -B longpolish.py IDX S2 S3 STAGES
"""
import json
import os
import sys
import time

for _v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'MKL_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS'):
    os.environ[_v] = '1'
import numpy as np  # noqa: E402
from scipy.optimize import least_squares  # noqa: E402

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.normpath(os.path.join(HERE, '../../../..'))
A3 = os.path.join(ROOT, 'attack/state/cegar5x8')
sys.dont_write_bytecode = True
sys.path.insert(0, os.path.join(ROOT, 'attack/state/cores'))
import region_real as RR  # noqa: E402


def compress(edges):
    parts = sorted({u[0] for e in edges for u in e})
    mp = {p: k for k, p in enumerate(parts)}
    return [((mp[u[0]], u[1]), (mp[v[0]], v[1])) for u, v in edges], max(len(parts), 1)


def main():
    idx, s2, s3, stages = int(sys.argv[1]), float(sys.argv[2]), float(sys.argv[3]), int(sys.argv[4])
    st = json.load(open(os.path.join(A3, 'results/coincident_state.json')))
    ce, Pc = compress(st['cores'][idx])
    g = np.array([1.0, s2 * s2, s3 * s3])
    pb = RR.Problem(Pc, ce, 13, 'closed')
    pb.region.state = lambda t: (g, np.zeros((2, 3)))
    nvar = 6 * pb.nvec
    rng = np.random.default_rng(idx + 99)
    tt = np.zeros(2)
    f = lambda zv: pb.fun(np.concatenate([zv, tt]))
    J = lambda zv: pb.jac(np.concatenate([zv, tt]))[:, :nvar]
    lm = lambda x, n: least_squares(f, x, jac=J, method='lm', xtol=1e-15, ftol=1e-15, gtol=1e-15, max_nfev=n).x
    cost = lambda x: pb.cost(np.concatenate([x, tt]))
    cands = []
    for k in range(30):
        x = lm(pb.start(rng)[:nvar], 4000)
        cands.append((cost(x), x))
    cands.sort(key=lambda r: r[0])
    out = {'idx': idx, 's2': s2, 's3': s3, 'triangle_slack': s2 + s3 - 1, 's3_minus_bound_1/26': s3 - 1 / 26,
           'tol': RR.TOL, 'runs': []}
    path = os.path.join(HERE, f'longpolish_{idx}_{s2}_{s3}.json')
    for c0, x in cands[:2]:
        run = {'start': c0, 'stages': []}
        out['runs'].append(run)
        for s in range(stages):
            t0 = time.time()
            x = lm(x, 50_000)
            d = pb.describe(np.concatenate([x, tt]), ce)
            run['stages'].append({'cost': cost(x), 'min_ray_dist': d['min_ray_distance_across_settings'],
                                  'max_edge_res_after_polar': d['max_edge_residual_after_polar'],
                                  'max_orthonormality_defect': d['max_orthonormality_defect'], 't': time.time() - t0})
            run['x'] = x.tolist()
            print(json.dumps({'start': c0, 'stage': s, **run['stages'][-1]}), flush=True)
            json.dump(out, open(path, 'w'))


if __name__ == '__main__':
    main()
