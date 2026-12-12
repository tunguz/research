#!/usr/bin/env python3
"""For each core k of the minimal UNSAT subset: is the model SAT with ALL other cores blocked?
If yes, core k belongs to every UNSAT subset (the 4x11 verdict needs it).
Usage: python -B essential_cores.py results/P4B11_region_state.json results/P4B11_unsat_subset.json
"""
import json
import os
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
sys.dont_write_bytecode = True
sys.path.insert(0, os.path.normpath(os.path.join(HERE, '../../../../../nonmax')))
import cegar as CG  # noqa: E402
import graph_sat as GS  # noqa: E402
import symbreak  # noqa: E402
from pysat.solvers import Solver  # noqa: E402

st = json.load(open(sys.argv[1]))
sub = json.load(open(sys.argv[2]))['minimal_subset']
P, B = 4, 11
cnf, ids, V, cross = GS.build(P, B, None, True, False)
s = Solver(name='cadical195', bootstrap_with=cnf.clauses)
ev = lambda u, v: ids.id(('e',) + CG.canon((u, v)))
for c in symbreak.clauses(P, ev, ids):
    s.add_clause(c)
sel = []
for k, C in enumerate(st['cores']):
    lit = ids.id(('sel', k))
    sel.append(lit)
    for img in CG.images([tuple(map(tuple, e)) for e in C], P):
        s.add_clause([-lit] + [-ev(u, v) for u, v in img])
res = {}
for k in sub:
    t = time.time()
    r = s.solve(assumptions=[sel[j] for j in range(len(sel)) if j != k])
    res[k] = 'SAT' if r else 'UNSAT'
    print(f'all cores except {k}: {res[k]} ({time.time()-t:.1f}s)', flush=True)
ess = [k for k in sub if res[k] == 'SAT']
print('essential (in every UNSAT subset):', ess)
json.dump({'subset': sub, 'all_but_k': res, 'essential': ess},
          open(os.path.join(HERE, 'results', 'P4B11_essential_cores.json'), 'w'), indent=1)
