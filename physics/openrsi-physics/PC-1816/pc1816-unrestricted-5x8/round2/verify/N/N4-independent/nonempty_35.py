#!/usr/bin/env python3
"""Verifier N4 (numerical): for the 35 E57 six-basis orbits among C2's 314 'bound > 7'
orbits that have NO W-emptiness certificate, check with my formulation (CVXPY + Clarabel,
complex 2x2 Hermitian blocks) that W is nonempty: max lambda_min(G) over W.
Usage: python -B nonempty_35.py PART NPARTS OUT.jsonl"""
import json
import os
import sys
import time
import warnings

os.environ.setdefault('OMP_NUM_THREADS', '1')
warnings.filterwarnings('ignore')
import numpy as np
import cvxpy as cp

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from wshape import build  # noqa: E402

if __name__ == '__main__':
    part, nparts, out = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3]
    sets = json.load(open(os.path.join(HERE, 'sets_check.json')))
    todo = sets['e57_six']['gt7_not_certified']
    for n, idx in enumerate(todo):
        if n % nparts != part:
            continue
        t0 = time.time()
        G, cons, nw = build('e57', idx)
        t = cp.Variable()
        prob = cp.Problem(cp.Maximize(t), cons + [G - t * np.eye(3) >> 0])
        try:
            prob.solve(solver=cp.CLARABEL)
            rec = {'idx': idx, 'status': prob.status, 'max_lambda_min': None if t.value is None else float(t.value)}
        except Exception as ex:
            rec = {'idx': idx, 'status': 'error: %s' % ex, 'max_lambda_min': None}
        rec['time'] = round(time.time() - t0, 1)
        with open(out, 'a') as f:
            f.write(json.dumps(rec) + '\n')
        print(json.dumps(rec), flush=True)
