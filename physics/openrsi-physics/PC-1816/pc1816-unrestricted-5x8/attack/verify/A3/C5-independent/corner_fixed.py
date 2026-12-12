#!/usr/bin/env python3
"""Random multistart with the state FIXED at the corner (s2, s3) = (25/26, 1/26) (exact-unitary solver).
Usage: python -B corner_fixed.py STATE.json OUT.json CORE NSTARTS"""
import json, sys, time
import numpy as np
from mlm import Core
from recount import compress

st = json.load(open(sys.argv[1])); k = int(sys.argv[3]); n = int(sys.argv[4])
ce, P = compress(st['cores'][k]); core = Core(ce, P, 13)
rng = np.random.default_rng(424242 + k)
res = []; t0 = time.time()
for s in range(n):
    U, _, _ = core.random_start(rng)
    f, U, p, w, nit = core.solve(U, core.c, 0.0, iters=6000, stall=1500, fix_state=True)
    res.append(f)
    if time.time() - t0 > 110: break
res.sort()
out = {'core': k, 'state': [1.0, 25 / 26, 1 / 26], 'n': len(res), 'best': res[0], 'q': [res[0], res[len(res) // 4], res[len(res) // 2]],
       'below_1e-20': sum(r < 1e-20 for r in res), 'time': time.time() - t0, 'reported_loop': st['core_info'][k]['residual2']}
json.dump(out, open(sys.argv[2], 'w'), indent=1); print(json.dumps(out))
