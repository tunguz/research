#!/usr/bin/env python3
"""Verifier C4-stress positive/negative controls for the independent oracle:
dead-at-I orbits (E2 dead7_exact.jsonl) must show unexcludable words at I/3
(worst primal distance clearly > 0), and E2's certified word must be among them.
Numerical."""
import json, os, sys, random, ast
for v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS'):
    os.environ[v] = '1'
import numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import indep_lib as L
E2 = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round2/e57/seven/results/'
rays, bases = L.load_library()
orc = L.Oracle(rays)
rows = [json.loads(l) for l in open(E2 + 'dead7_exact.jsonl')]
random.seed(1)
sample = random.sample(rows, 12)
out = []
for r in sample:
    idx = tuple(r['idx'])
    B7 = [bases[b] for b in idx]
    leaves, nc = L.max_violation(orc, B7, L.coords(np.eye(3) / 3))
    bad = [x for x in leaves if x[0] > 1e-6]
    cw = r.get('certified_word')
    if isinstance(cw, str):
        import ast
        cw = ast.literal_eval(cw)
    cwt = tuple(cw['word']) if isinstance(cw, dict) and 'word' in cw else (tuple(cw) if isinstance(cw, list) else None)
    rec = {'idx': list(idx), 'n_dead_numerical_E2': r.get('n_dead_numerical'), 'n_words_dist_gt_1e-6': len(bad),
           'worst_dist': leaves[0][0] if leaves else 0.0,
           'certified_word': list(cwt) if cwt else None,
           'certified_word_found': (cwt in [x[3] for x in bad]) if cwt else None}
    out.append(rec)
    print(rec, flush=True)
json.dump(out, open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'controls_dead.json'), 'w'), indent=1)
