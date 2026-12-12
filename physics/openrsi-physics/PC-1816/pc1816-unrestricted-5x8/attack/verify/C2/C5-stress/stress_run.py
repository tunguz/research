#!/usr/bin/env python3
"""C5 stress test, step 2: rerun the track's own bound procedures on the
lowest-bound configurations (and two positive controls) with the generous,
instrumented cone of robust_cone.py.  Modes:
  fast : survivors/fast_lb.job  (subset-first Farley bounds, same seed 11)
  cg   : survivors/cg_batch.job (column generation, stop at LB > 7)
  full : cgx.column_generation_x to convergence (as cg_full.py), capped time
Output: JSONL, one record per configuration, with the bound obtained under
the generous cone and the SDP-margin statistics."""
import json
import os
import sys
import time
import warnings
from multiprocessing import get_context

warnings.filterwarnings('ignore')
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)


def run(arg):
    import warnings
    warnings.filterwarnings('ignore')
    mode, lib, idx, recorded, tl = arg
    import robust_cone as RC
    RC.install()
    RC.INSTANCES.clear()
    t = time.time()
    rec = {'mode': mode, 'lib': lib, 'idx': idx, 'recorded': recorded}
    try:
        if mode == 'fast':
            import fast_lb
            r = fast_lb.job((lib, tuple(idx), (150, 250, 400), 7.0, 400))
            rec.update({'lb': r.get('lb'), 'method': r.get('method'), 'subset_tries': r.get('subset_tries'),
                        'full': r.get('full'), 'err': r.get('err')})
        elif mode == 'cg':
            import cg_batch
            r = cg_batch.job((lib, tuple(idx), 400_000, 400, 7.0, False))
            rec.update({'lb': r.get('lb'), 'status': r.get('status'), 'lp_upper': r.get('lp_upper'),
                        'iters': r.get('iters'), 'err': r.get('err'), 'hist': r.get('hist')})
        elif mode == 'full':
            from common import alice_from
            from cgx import column_generation_x
            res, cols, cone, C = column_generation_x(alice_from(lib, idx), node_limit=2_000_000, time_limit=tl,
                                                     max_iter=2000)
            rec.update({'lb': res['lb'], 'status': res['status'], 'lp_upper': res['lp_upper'],
                        'iters': res['iters'], 'hist': res['hist'], 'nwords': len(C.words), 'err': None})
    except Exception:
        import traceback
        rec['err'] = traceback.format_exc()[-800:]
    rec['sdp_stats'] = RC.stats(RC.INSTANCES)
    rec['time'] = time.time() - t
    return rec


JOBS = [
    # positive controls (5-basis): Cabello e57 (9 settings known -> value must be <= 9);
    # real analogue (exact: needs 11 settings, fractional >= 10.5 by the review's certificate)
    ('full', 'e57', [0, 10, 13, 18, 21], 'control: <= 9', 500),
    ('full', 'real2', [0, 22, 23, 24, 25], 'control: in [10.5, 11]', 500),
    # the three real2 records whose early-stopped bound was 7.000000000000001 (ties)
    ('full', 'real2', [0, 8, 22, 23, 24, 25], 10.5, 500),
    ('full', 'real2', [1, 5, 14, 16, 20, 21], 14.0, 500),
    ('full', 'real2', [1, 2, 5, 8, 10, 22], 15.6667, 500),
    # smallest early-stopped bounds per family
    ('fast', 'u12', [1, 3, 7, 19, 45, 57], 7.025, 0),
    ('fast', 'gauss2', [0, 3, 9, 15, 17, 30], 7.0909, 0),
    ('cg', 'real2', [1, 2, 4, 7, 8, 24], 7.0526, 0),
    ('fast', 'u12', [1, 3, 7, 19, 45, 61], 7.0312, 0),
    ('fast', 'gauss2', [0, 3, 9, 15, 17, 55], 7.1111, 0),
    ('cg', 'real2', [1, 5, 8, 11, 19, 21], 7.1111, 0),
    ('fast', 'u12', [1, 2, 7, 9, 23, 45], 7.0351, 0),
    ('fast', 'gauss2', [0, 3, 9, 15, 17, 57], 7.1176, 0),
    ('cg', 'real2', [0, 1, 5, 8, 19, 21], 7.1429, 0),
    ('fast', 'u12', [1, 3, 7, 19, 20, 45], 7.0435, 0),
    ('fast', 'gauss2', [0, 1, 9, 15, 23, 35], 7.1333, 0),
    ('cg', 'real2', [2, 8, 9, 15, 18, 21], 7.1429, 0),
    ('fast', 'u12', [1, 3, 7, 15, 22, 23], 7.0526, 0),
    ('fast', 'gauss2', [0, 3, 6, 15, 17, 27], 7.1429, 0),
    ('cg', 'real2', [1, 2, 8, 16, 18, 20], 7.1429, 0),
    ('fast', 'u12', [1, 3, 7, 13, 21, 23], 7.0602, 0),
    ('cg', 'real2', [2, 3, 8, 9, 18, 21], 7.1429, 0),
]

if __name__ == '__main__':
    out = os.path.join(HERE, 'stress_results.jsonl')
    done = set()
    if os.path.exists(out):
        for l in open(out):
            r = json.loads(l)
            done.add((r['mode'], r['lib'], tuple(r['idx'])))
    todo = [j for j in JOBS if (j[0], j[1], tuple(j[2])) not in done]
    print('todo', len(todo), flush=True)
    t0 = time.time()
    ctx = get_context('spawn')
    with open(out, 'a') as f, ctx.Pool(2, maxtasksperchild=1) as P:
        for r in P.imap_unordered(run, todo):
            f.write(json.dumps(r) + '\n'); f.flush()
            s = r['sdp_stats']
            print('%.0fs' % (time.time() - t0), r['mode'], r['lib'], r['idx'], 'recorded', r['recorded'],
                  'LB', r.get('lb'), r.get('status', r.get('method')), 'min_d_infeas', s['min_dist_among_infeasible'],
                  'flagged', s['n_flagged'], s['status_counts'], (r.get('err') or '')[:300], flush=True)
    print('done %.0fs' % (time.time() - t0), flush=True)
