#!/usr/bin/env python3
"""Open-mode consistency check: the triangle edge is only approached as a limit.

For each core of a closed-mode table: (i) continue LM in 'open' mode from the
closed-mode minimizer moved just inside (v >= 1e-6); (ii) `starts` fresh random
open-mode starts.  The open-mode infimum must be >= the closed-mode minimum
(the open region lies in the closure) and should approach it.
Usage: python crosscheck_open.py TAG M [starts] [workers]
"""
import json
import os
import sys
import time
from multiprocessing import Pool

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import region_real as RR  # noqa: E402


def job(args):
    kind, P, ce, m, payload, nfev = args
    pb = RR.Problem(P, ce, m, 'open')
    if kind == 'cont':
        z0 = RR.switch_mode(np.asarray(payload), pb.nvec, m, 'closed', 'open', vmin=1e-6)
        c, z, _ = pb.solve(max_nfev=nfev, z0=z0)
    else:
        c, z, _ = pb.solve(payload, nfev)
    inf = pb.state_info(z)
    return kind, c, inf['triangle_slack'], inf['amplitudes_s1_1'], inf['active']


if __name__ == '__main__':
    tag, m = sys.argv[1], int(sys.argv[2])
    starts = int(sys.argv[3]) if len(sys.argv) > 3 else 30
    workers = int(sys.argv[4]) if len(sys.argv) > 4 else 1
    table = json.load(open(os.path.join(HERE, 'results', f'{tag}_table.json')))
    out_f = os.path.join(HERE, 'results', f'{tag}_open_crosscheck.json')
    out = {}
    t0 = time.time()
    with Pool(workers) as pool:
        for k in sorted(table, key=int):
            r = table[k]
            ce = [tuple(map(tuple, e)) for e in r['edges_compressed']]
            jobs = [('cont', r['P'], ce, m, r['z_best'], 25000)] + \
                   [('rand', r['P'], ce, m, 900000 + 1000 * int(k) + s, 1500) for s in range(starts)]
            res = list(pool.imap_unordered(job, jobs))
            cont = [x for x in res if x[0] == 'cont'][0]
            best = min(res, key=lambda x: x[1])
            out[k] = {'closed_min': r['best_residual2'], 'open_continuation': cont[1],
                      'open_continuation_triangle_slack': cont[2], 'open_best': best[1],
                      'open_best_triangle_slack': best[2], 'open_best_state': best[3], 'open_best_active': best[4],
                      'open_random_min': min(x[1] for x in res if x[0] == 'rand'), 'random_starts': starts}
            json.dump(out, open(out_f, 'w'), indent=1)
            ratio = best[1] / r['best_residual2']
            print(f'[{time.time()-t0:5.0f}s] core {k}: closed {r["best_residual2"]:.3e} | open cont {cont[1]:.3e} '
                  f'(slack {cont[2]:.1e}) | open random min {out[k]["open_random_min"]:.3e} | ratio {ratio:.4f}',
                  flush=True)
