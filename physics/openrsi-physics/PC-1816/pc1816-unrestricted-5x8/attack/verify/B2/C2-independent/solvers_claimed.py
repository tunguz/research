#!/usr/bin/env python3
"""C2: re-run the cross-check solvers named in the claim (glucose4, maplechrono, minisat22) on the archived
CNF (one process, sequential).  usage: solvers_claimed.py CNF OUT_JSON"""
import json, sys, time
from pysat.formula import CNF
from pysat.solvers import Solver
f = CNF(from_file=sys.argv[1])
res = {'vars': f.nv, 'clauses': len(f.clauses)}
for name in ('glucose4', 'maplechrono', 'minisat22'):
    t0 = time.time()
    with Solver(name=name, bootstrap_with=f.clauses) as s:
        ok = s.solve()
    res[name] = {'result': {True: 'SAT', False: 'UNSAT', None: '?'}[ok], 'seconds': round(time.time() - t0, 1)}
    print(name, res[name], flush=True)
json.dump(res, open(sys.argv[2], 'w'), indent=1)
