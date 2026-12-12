#!/usr/bin/env python3
"""Solver cross-check of the fractional POVM cover lower bound: rerun the
column generation with SCS instead of Clarabel for the cone feasibility SDPs
(and optionally with the conservative seeding).  Input: JSON list of
[lib, idx]; output JSONL."""
import argparse
import json
import os
import time
import warnings
from multiprocessing import Pool

warnings.filterwarnings('ignore')


def job(arg):
    import warnings
    warnings.filterwarnings('ignore')
    lib, idx, solver, stop_lb, initc = arg
    import cvxpy as cp
    if solver == 'SCS':
        cp.CLARABEL = cp.SCS          # Cone.feasible reads cp.CLARABEL at call time
    from common import alice_from
    from cgx import column_generation_x
    t = time.time()
    try:
        res, cols, cone, C = column_generation_x(alice_from(lib, idx), node_limit=400_000, time_limit=900,
                                                 stop_lb=stop_lb, init_conservative=initc)
        res.update({'lib': lib, 'idx': list(idx), 'solver': solver, 'init_conservative': initc, 'err': None})
    except Exception as e:
        res = {'lib': lib, 'idx': list(idx), 'solver': solver, 'err': repr(e), 'time': time.time() - t}
    return res


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('infile')
    ap.add_argument('--out', required=True)
    ap.add_argument('--solver', default='SCS')
    ap.add_argument('--stop-lb', type=float, default=None)
    ap.add_argument('--init-conservative', action='store_true')
    ap.add_argument('--procs', type=int, default=2)
    args = ap.parse_args()
    jobs = [(l, tuple(i), args.solver, args.stop_lb, args.init_conservative) for l, i in json.load(open(args.infile))]
    t = time.time()
    with open(args.out, 'a') as f, Pool(args.procs) as P:
        for n, r in enumerate(P.imap_unordered(job, jobs)):
            f.write(json.dumps(r) + '\n'); f.flush()
            print(n, '%.0fs' % (time.time() - t), r['idx'], r.get('lb'), r.get('lp_upper'), r.get('status'), r.get('err'), flush=True)


if __name__ == '__main__':
    main()
