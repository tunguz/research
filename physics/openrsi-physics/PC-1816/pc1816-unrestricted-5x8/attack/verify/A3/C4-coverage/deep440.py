#!/usr/bin/env python3
"""Deeper numerical look at core 440 of coincident_state.json (it 281; loop residual 4.2e-17 on the
2m edge).  Mode 'free': region-closed LM (state free) from 60 starts, then long polishes (nfev 150k)
of the best 4, reporting residual and state after each polish stage.  Mode 'fixed': fixed interior
states (inside the 2m bound and the strict triangle condition) and on the 2m edge, 30 starts
nfev 4000, then long polish (nfev 150k) of the best 2.  Numerical only.
Usage: python -B deep440.py free|fixed IDX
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


def lm(f, J, z0, nfev):
    r = least_squares(f, z0, jac=J, method='lm', xtol=1e-15, ftol=1e-15, gtol=1e-15, max_nfev=nfev)
    return r.x


def main():
    mode, idx = sys.argv[1], int(sys.argv[2])
    st = json.load(open(os.path.join(A3, 'results/coincident_state.json')))
    ce, Pc = compress(st['cores'][idx])
    out = {'idx': idx, 'mode': mode, 'rows': []}
    path = os.path.join(HERE, f'deep{idx}_{mode}.json')
    t0 = time.time()
    if mode == 'free':
        pb = RR.Problem(Pc, ce, 13, 'closed')
        res = []
        for k in range(60):
            c, z, _ = pb.solve(123_000 + k, 3000)
            res.append((c, z))
        res.sort(key=lambda r: r[0])
        for c0, z in res[:4]:
            row = {'start_cost': c0, 'start_state': pb.state_info(z)['amplitudes_s1_1'], 'stages': []}
            for stage in range(3):
                z = lm(pb.fun, pb.jac, z, 50_000)
                inf = pb.state_info(z)
                row['stages'].append({'cost': pb.cost(z), 'state': inf['amplitudes_s1_1'], 'active': inf['active'],
                                      'triangle_slack': inf['triangle_slack']})
            out['rows'].append(row)
            print(json.dumps(row), flush=True)
            json.dump(out, open(path, 'w'), indent=1)
    else:
        pts = [(0.99, 1 / 26), (0.97, 0.05), (0.95, 0.06), (0.995, 0.045), (0.9815, 1 / 26)]
        for s2, s3 in pts:
            g = np.array([1.0, s2 * s2, s3 * s3])
            pb = RR.Problem(Pc, ce, 13, 'closed')
            pb.region.state = lambda t, g=g: (g, np.zeros((2, 3)))
            nvar = 6 * pb.nvec
            rng = np.random.default_rng(idx)
            cands = []
            for k in range(30):
                z0 = pb.start(rng)
                tt = z0[nvar:]
                f = lambda zv, tt=tt: pb.fun(np.concatenate([zv, tt]))
                J = lambda zv, tt=tt: pb.jac(np.concatenate([zv, tt]))[:, :nvar]
                x = lm(f, J, z0[:nvar], 4000)
                cands.append((pb.cost(np.concatenate([x, tt])), x, tt))
            cands.sort(key=lambda r: r[0])
            row = {'s2': s2, 's3': s3, 'triangle_slack': s2 + s3 - 1, 's3_minus_bound': s3 - 1 / 26,
                   'best_after_4000': cands[0][0], 'polished': []}
            for c0, x, tt in cands[:2]:
                f = lambda zv, tt=tt: pb.fun(np.concatenate([zv, tt]))
                J = lambda zv, tt=tt: pb.jac(np.concatenate([zv, tt]))[:, :nvar]
                seq = []
                for stage in range(3):
                    x = lm(f, J, x, 50_000)
                    seq.append(pb.cost(np.concatenate([x, tt])))
                row['polished'].append({'from': c0, 'after_50k_100k_150k': seq})
            out['rows'].append(row)
            print(json.dumps(row), flush=True)
            json.dump(out, open(path, 'w'), indent=1)
    out['time_s'] = time.time() - t0
    json.dump(out, open(path, 'w'), indent=1)


if __name__ == '__main__':
    main()
