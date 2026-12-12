#!/usr/bin/env python3
"""Solve a (gzipped) DIMACS CNF with a python-sat solver under a wall-time limit (track B2).
Used for the no-lex re-solves (proof/P4B11_B2_nolex.cnf.gz) with solvers other than CaDiCaL.

With --served00 the unit clause "vertex (0,0) is served" of graph_sat.build(..., symbreak=True)
is added (the archived model's own, weaker symmetry breaking: some vertex must be served, relabel).

usage: solve_cnf.py CNF_GZ SOLVER SECONDS [--out result.json] [--served00]
"""
import gzip
import json
import sys
import threading
import time


def main():
    path, name, limit = sys.argv[1], sys.argv[2], float(sys.argv[3])
    out = sys.argv[sys.argv.index('--out') + 1] if '--out' in sys.argv else None
    from pysat.solvers import Solver
    clauses = []
    with gzip.open(path, 'rt') as f:
        for line in f:
            if line[0] in 'cp':
                continue
            lits = [int(x) for x in line.split()]
            assert lits[-1] == 0
            clauses.append(lits[:-1])
    extra = None
    if '--served00' in sys.argv:
        import b2util  # noqa: F401  (paths)
        import graph_sat as GS
        cnf, ids, V, cross = GS.build(4, 11, None, True, False)
        extra = ids.id(('s', (0, 0)))
        clauses.append([extra])
    t0 = time.time()
    s = Solver(name=name, bootstrap_with=clauses)
    timer = threading.Timer(limit, lambda: s.interrupt())
    timer.start()
    ok = s.solve_limited(expect_interrupt=True)
    timer.cancel()
    res = {'cnf': path, 'solver': name, 'clauses': len(clauses),
           'result': {True: 'SAT', False: 'UNSAT', None: 'interrupted'}[ok], 'seconds': round(time.time() - t0, 1),
           'time_limit': limit, 'served00_unit': extra}
    print(json.dumps(res), flush=True)
    if out:
        with open(out, 'w') as f:
            json.dump(res, f)


if __name__ == '__main__':
    main()
