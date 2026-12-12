#!/usr/bin/env python3
"""Brute-force check of nonmax/symbreak.lex_leq (track B2): for vectors of length n <= 5 over
distinct variables (and with some positions sharing one variable, x_k = y_k), the clauses with
their auxiliary variables are satisfiable exactly when xs <=_lex ys."""
import itertools
import json

import b2util as U
import symbreak
from pysat.formula import IDPool
from pysat.solvers import Solver

tested = 0
bad = []
for n in range(1, 6):
    for same in itertools.product([False, True], repeat=n):
        pool = IDPool()
        xs = [pool.id(('x', k)) for k in range(n)]
        ys = [xs[k] if same[k] else pool.id(('y', k)) for k in range(n)]
        cls = symbreak.lex_leq(xs, ys, pool, 'L')
        free = sorted({abs(v) for v in xs + ys})
        with Solver(name='cadical195', bootstrap_with=cls) as s:
            for vals in itertools.product([0, 1], repeat=len(free)):
                asg = dict(zip(free, vals))
                X = [asg[v] for v in xs]
                Y = [asg[v] for v in ys]
                want = X <= Y          # Python list comparison is lexicographic
                got = s.solve(assumptions=[v if asg[v] else -v for v in free])
                tested += 1
                if got != want:
                    bad.append({'n': n, 'same': same, 'X': X, 'Y': Y, 'cnf': got})
print(json.dumps({'assignments_tested': tested, 'mismatches': len(bad), 'examples': bad[:5]}))
