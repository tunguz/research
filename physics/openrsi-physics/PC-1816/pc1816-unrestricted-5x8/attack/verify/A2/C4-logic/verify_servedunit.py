#!/usr/bin/env python3
"""Robustness check for C4: is the 15-core subset UNSAT WITHOUT any symmetry breaking?
(graph_sat.build(4, 11, None, True, symbreak=False), no symbreak.py lex clauses, blocking clauses of
all relabellings of the 15 cores only.)  The lex-leader clauses are sound if the clause set is
invariant under relabellings, so the expected answer is UNSAT; this removes that dependency.
Usage: python -B verify_nolex.py [solver]
"""
import json
import os
import sys
import time

sys.dont_write_bytecode = True
HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.normpath(os.path.join(HERE, '../../../..'))
sys.path.insert(0, os.path.join(ROOT, 'nonmax'))
import graph_sat as GS  # noqa: E402
import cegar as CG  # noqa: E402
from pysat.solvers import Solver  # noqa: E402

SUB = [0, 2, 4, 5, 6, 8, 10, 13, 15, 16, 17, 18, 24, 26, 27]

if __name__ == '__main__':
    name = sys.argv[1] if len(sys.argv) > 1 else 'cadical195'
    cores = json.load(open(os.path.join(ROOT, 'nonmax/results/cegar_P4B11_state.json')))['cores']
    cnf, ids, V, cross = GS.build(4, 11, None, True, True)
    s = Solver(name=name, bootstrap_with=cnf.clauses)
    ev = lambda u, v: ids.id(('e',) + CG.canon((u, v)))
    n = 0
    for k in SUB:
        for img in CG.images([tuple(map(tuple, e)) for e in cores[k]], 4):
            s.add_clause([-ev(u, v) for u, v in img])
            n += 1
    print(f'{n} blocking clauses, solver {name}, symmetry breaking = served[(0,0)] unit only', flush=True)
    t = time.time()
    r = s.solve()
    dt = time.time() - t
    print('RESULT', 'SAT' if r else 'UNSAT', f'{dt:.1f}s', flush=True)
    json.dump({'solver': name, 'symmetry_breaking': 'served(0,0) unit only', 'cores': SUB, 'result': 'SAT' if r else 'UNSAT',
               'seconds': round(dt, 1)}, open(os.path.join(HERE, 'results', f'verify_servedunit_{name}.json'), 'w'), indent=1)
