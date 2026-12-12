#!/usr/bin/env python3
"""Fixed-state scan along the closed conditioning edge s3 = s1/(2m) (and just off it), plus an
independent optimizer (TRF, x_scale='jac') polishing the table's best point.

For each core: f(s2, s3) = least squared residual over Alice's bases at the FIXED state
s = (1, s2, s3), `starts` random starts x `nfev` LM evaluations each.
Usage: python edge_scan.py TAG M core[,core...] [starts] [nfev] [workers]
"""
import json
import os
import sys
import time
from multiprocessing import Pool

import numpy as np
from scipy.optimize import least_squares

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import region_real as RR  # noqa: E402
from profile import Fixed  # noqa: E402


def fixed_job(args):
    k, P, ce, s2, s3, seed, nfev = args
    pb = RR.Problem(P, ce, 15, 'closed')
    pb.region = Fixed([1.0, s2 * s2, s3 * s3])
    nv = pb.nvec
    z0 = pb.start(np.random.default_rng(seed), t=np.zeros(2))
    t = z0[6 * nv:]
    f = lambda y: pb.fun(np.concatenate([y, t]))
    j = lambda y: pb.jac(np.concatenate([y, t]))[:, :6 * nv]
    r = least_squares(f, z0[:6 * nv], jac=j, method='lm', xtol=1e-15, ftol=1e-15, gtol=1e-15, max_nfev=nfev)
    return k, s2, s3, float(np.sum(f(r.x)[:pb.mcore] ** 2))


def trf_job(args):
    k, P, ce, m, z = args
    pb = RR.Problem(P, ce, m, 'closed')
    r = least_squares(pb.fun, np.asarray(z), jac=pb.jac, method='trf', x_scale='jac', xtol=1e-15, ftol=1e-15,
                      gtol=1e-15, max_nfev=20000)
    return k, pb.cost(r.x), pb.state_info(r.x)['amplitudes_s1_1'], float(np.max(np.abs(r.grad)))


if __name__ == '__main__':
    tag, m = sys.argv[1], int(sys.argv[2])
    ks = [int(x) for x in sys.argv[3].split(',')]
    starts = int(sys.argv[4]) if len(sys.argv) > 4 else 48
    nfev = int(sys.argv[5]) if len(sys.argv) > 5 else 5000
    workers = int(sys.argv[6]) if len(sys.argv) > 6 else 6
    h = 1.0 / (2 * m)
    table = json.load(open(os.path.join(HERE, 'results', f'{tag}_table.json')))
    out_f = os.path.join(HERE, 'results', f'{tag}_edge_scan.json')
    out = json.load(open(out_f)) if os.path.exists(out_f) else {}
    t0 = time.time()
    with Pool(workers) as pool:
        for k in ks:
            r = table[str(k)]
            ce = [tuple(map(tuple, e)) for e in r['edges_compressed']]
            sb = r['best']['amplitudes_s1_1'][1]
            states = [(s2, h) for s2 in sorted({1 - h + 1e-9, 0.97, 0.98, 0.99, 0.995, round(sb, 6), 1.0})]
            states += [(round(sb, 6), s3) for s3 in (0.6 * h, 0.8 * h, 1.2 * h, 1.5 * h)]
            jobs = [(k, r['P'], ce, s2, s3, 31000 + s, nfev) for s2, s3 in states for s in range(starts)]
            best = {}
            for kk, s2, s3, c in pool.imap_unordered(fixed_job, jobs, chunksize=2):
                key = f'{s2:.6f},{s3:.6f}'
                best[key] = min(best.get(key, np.inf), c)
            tk, tc, ts, tg = trf_job((k, r['P'], ce, m, r['z_best']))
            out[str(k)] = {'starts_per_state': starts, 'nfev': nfev, 'edge_s3': h, 'scan': best,
                           'trf_from_best': {'residual2': tc, 'state': ts, 'max_grad': tg},
                           'lm_best': r['best_residual2']}
            json.dump(out, open(out_f, 'w'), indent=1)
            print(f'[{time.time()-t0:5.0f}s] core {k}: LM best {r["best_residual2"]:.2e}; TRF from best {tc:.2e} '
                  f'(max grad {tg:.1e}); fixed-state minima: ' +
                  ', '.join(f'({key})={v:.1e}' for key, v in sorted(best.items())), flush=True)
