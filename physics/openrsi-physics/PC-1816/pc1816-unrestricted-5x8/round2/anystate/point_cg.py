#!/usr/bin/env python3
"""Converged fractional POVM cover at selected points of W (track N, step 3).

For (lib, idx) and the flagged points of results/wcover.jsonl (or all
sampled points with --all), run column generation at the point G until the
pricing is exact (complete) or the time cap: Farley lower bound (valid at
any iteration), restricted LP (an upper bound on the fractional cover at G
once all columns are feasible at G), and the integer cover of the generated
columns (MILP; an upper bound on the number of Bob settings at G using only
these columns).  Seeds: the G = I columns that are feasible at G, and the
first pricing round uses the I weights.  NUMERICAL.
Usage: point_cg.py lib i,j,... [seconds_per_point] [--all]
Output: results/pointcg_<lib>_<idx>.json
"""
import json
import os
import sys
import time

for v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS', 'MKL_NUM_THREADS'):
    os.environ[v] = '1'
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)

import numpy as np  # noqa: E402
import core  # noqa: E402
import fastcg as FG  # noqa: E402
import povm_check as PC  # noqa: E402
from cover import milp_min_cover, popcount  # noqa: E402


def main():
    lib, idx = sys.argv[1], [int(t) for t in sys.argv[2].split(',')]
    secs = float(sys.argv[3]) if len(sys.argv) > 3 and not sys.argv[3].startswith('--') else 120
    allp = '--all' in sys.argv
    tag = '%s_%s' % (lib, '-'.join(map(str, idx)))
    rec_in = cov = None
    for l in open(os.path.join(HERE, 'results', 'classify.jsonl')):
        r = json.loads(l)
        if r['lib'] == lib and r['idx'] == idx:
            rec_in = r
    for l in open(os.path.join(HERE, 'results', 'wcover.jsonl')):
        r = json.loads(l)
        if r['lib'] == lib and r['idx'] == idx:
            cov = r
    al = core.alice_from(lib, idx)
    C = PC.Config(al)
    nb = len(C.words)
    T = 44 // len(idx)
    cone = FG.FastCone(C, G=np.eye(3))
    res = FG.run_cg(C, cone, seconds=300, seed_proj=True)
    colsI = res.pop('cols')
    val, muI = PC.lp_dual(colsI, nb)
    out = {'lib': lib, 'idx': idx, 'T': T, 'cover_I': res['best_lb'], 'cover_I_complete': res['complete'], 'points': []}
    # rebuild the sampled points exactly as wcover.py does
    centre = np.eye(3, dtype=complex) / 3
    ext = [np.array([[complex(*z) for z in row] for row in P]) for P in rec_in['extreme_points'] if P is not None]
    uniq = []
    for P in ext:
        if all(np.linalg.norm(P - Q) > 1e-5 for Q in uniq) and np.linalg.norm(P - centre) > 1e-5:
            uniq.append(P)
    uniq.sort(key=lambda P: -np.linalg.norm(P - centre))
    names = {'ext%d' % k: P for k, P in enumerate(uniq)}
    want = [c['point'] for c in cov['covers'] if c['point'] != 'centre' and (allp or c['lb'] <= T + 1e-6)]
    want = [w for w in want if w in names]
    logf = open(os.path.join(HERE, 'logs', 'pointcg_%s.log' % tag), 'w')
    for nm in want:
        P = names[nm]
        P = (P + P.conj().T) / 2
        P = P / np.trace(P).real
        cone = FG.FastCone(C, G=P)
        r = FG.run_cg(C, cone, seconds=secs, init_cols=colsI, filter_seeds=True, mu0=muI, node_budget=10 ** 7, log=logf)
        cols = r.pop('cols')
        k, sol = milp_min_cover(cols, nb, time_limit=60)
        info = {'point': nm, 'lb': r['best_lb'], 'complete': r['complete'], 'lp_restricted': r['lp_restricted'],
                'iters': r['iters'], 'time': r['time'], 'int_cover_upper_from_columns': k,
                'schmidt': core.schmidt_info(P)}
        out['points'].append(info)
        print(json.dumps(info), file=logf, flush=True)
        json.dump(out, open(os.path.join(HERE, 'results', 'pointcg_%s.json' % tag), 'w'), indent=1)
    print(json.dumps(out))


if __name__ == '__main__':
    main()
