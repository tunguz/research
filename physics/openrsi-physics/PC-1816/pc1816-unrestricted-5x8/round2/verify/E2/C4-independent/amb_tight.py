#!/usr/bin/env python3
"""Verifier C4: tighter-tolerance full-W dual bounds for the two ambiguous orbits in all 16
directions (tolerances 1e-11 and 1e-12; the bound is valid whatever the solver status).
Keeps, per direction, the smallest rigorous upper bound found over tolerances (incl. 1e-10 run).
Numerical (floating-point rigorous up to rounding)."""
import itertools, json, os, sys
for _v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS'):
    os.environ[_v] = '1'
import numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import wlib, full_bound as FB
out = 'amb_tight_bounds.jsonl'
for idx in ([0, 1, 4, 10, 11, 12, 14], [1, 2, 10, 11, 13, 17, 20]):
    cfg = wlib.Config(idx)
    blocks = sorted(set(cfg.word_rays(w) for w in itertools.product(range(3), repeat=7)))
    built = FB.build(cfg, blocks)
    for (k, s, d) in wlib.gellmann16():
        for tol in (1e-11, 1e-12):
            r = FB.solve_dir(cfg, blocks, built, d, wlib.x2h(d), tol)
            r.pop('g')
            rec = {'idx': idx, 'k': k, 'sign': s, 'tol': tol}
            rec.update(r)
            with open(out, 'a') as f:
                f.write(json.dumps(rec) + '\n')
            print(idx, k, s, tol, 'primal %.3g UB %.3g' % (r['primal_ext'], r['upper_bound']), r['status'], flush=True)
