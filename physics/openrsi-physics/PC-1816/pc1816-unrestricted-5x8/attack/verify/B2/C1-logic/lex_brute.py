#!/usr/bin/env python3
"""Brute force: symbreak.lex_leq(xs, ys) is satisfiable (over its auxiliaries) iff xs <=_lex ys (False < True),
for ys a permutation of the variables of xs (as produced by a relabelling)."""
import itertools, json, os, random, sys
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.abspath(os.path.join(HERE, '..', '..', '..', '..', 'nonmax')))
import symbreak
from pysat.formula import IDPool
from pysat.solvers import Solver
rng = random.Random(11)
tested = bad = 0
for n in (3, 4, 5, 6):
    for rep in range(12):
        xs = list(range(1, n + 1))
        ys = xs[:]; rng.shuffle(ys)
        pool = IDPool(start_from=n + 1)
        cls = symbreak.lex_leq(xs, ys, pool, 'L')
        with Solver(name='cadical195', bootstrap_with=cls) as s:
            for bits in itertools.product([0, 1], repeat=n):
                val = {i + 1: bits[i] for i in range(n)}
                X = [val[v] for v in xs]; Y = [val[v] for v in ys]
                r = s.solve(assumptions=[v if val[v] else -v for v in xs])
                tested += 1
                if r != (X <= Y):
                    bad += 1
print(json.dumps({'assignments_tested': tested, 'mismatches': bad}))
