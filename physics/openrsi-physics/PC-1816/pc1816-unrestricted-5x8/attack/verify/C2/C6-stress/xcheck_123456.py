#!/usr/bin/env python3
"""Second-solver cross-check that rep [1,2,3,4,5,6] (packing LP = 10 exactly)
needs 11 projective Bob bases with the conservative mask family:
HiGHS MILP (status must be optimal) and Glucose4 with a totalizer encoding."""
import json, os, sys, time
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
import eis, c6lib as L
from scipy.optimize import milp, LinearConstraint, Bounds
from pysat.card import CardEnc, EncType
from pysat.solvers import Solver
R, B = eis.e57_library()
out = {}
for idx in [(1, 2, 3, 4, 5, 6)]:
    mm = L.config_masks(R, B, idx); nb = 729
    A = L.incidence(mm, nb)
    res = milp(c=np.ones(len(mm)), constraints=LinearConstraint(A, lb=np.ones(nb), ub=np.inf),
               integrality=np.ones(len(mm)), bounds=Bounds(0, 1), options={'mip_rel_gap': 0.0, 'time_limit': 600})
    cl = [[] for _ in range(nb)]
    for j, m in enumerate(mm):
        x = m
        while x:
            low = x & -x; cl[low.bit_length() - 1].append(j + 1); x ^= low
    r = {}
    for k in (10, 11):
        card = CardEnc.atmost(lits=list(range(1, len(mm) + 1)), bound=k, top_id=len(mm), encoding=EncType.totalizer)
        t = time.time()
        with Solver(name='glucose4', bootstrap_with=cl + card.clauses) as s:
            r[k] = (s.solve(), round(time.time() - t, 2))
    out[str(list(idx))] = {'nmasks_maximal': len(mm), 'milp_status': int(res.status), 'milp_min_cover': float(res.fun),
                           'glucose_totalizer_le10': r[10], 'glucose_totalizer_le11': r[11]}
    print(out, flush=True)
json.dump(out, open(os.path.join(HERE, 'results', 'xcheck_123456.json'), 'w'), indent=1)
