#!/usr/bin/env python3
"""Brute-force tests of the hand-written encodings in indep_sat.py:
  * Sinz sequential counter (sum <= k) on all assignments of n <= 7 inputs;
  * lex_leq_full on all assignments of short vectors, incl. repeated/shared variables;
  * orbit enumeration: orbit size * stabilizer size == |group| for a few random edge sets.
"""
import itertools
import random
import sys
import os

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import indep_sat as IS
from pysat.solvers import Solver


def sat_with(cls, assumptions):
    with Solver(name='minisat22', bootstrap_with=cls) as s:
        return s.solve(assumptions=assumptions)


def test_counter():
    for n in range(1, 8):
        for k in range(0, n + 1):
            vm = IS.Vars()
            lits = [vm.new() for _ in range(n)]
            cls = IS.seq_counter_atmost(lits, k, vm)
            for bits in itertools.product([0, 1], repeat=n):
                ass = [l if b else -l for l, b in zip(lits, bits)]
                ok = sat_with(cls, ass) if cls else True
                assert ok == (sum(bits) <= k), (n, k, bits, ok)
    print('counter OK')


def test_lex():
    rnd = random.Random(1)
    for trial in range(300):
        n = rnd.randint(1, 6)
        nv = rnd.randint(1, 6)
        vm = IS.Vars()
        base = [vm.new() for _ in range(nv)]
        xs = [rnd.choice(base) for _ in range(n)]
        ys = [rnd.choice(base) for _ in range(n)]
        cls = IS.lex_leq_full(xs, ys, vm)
        for bits in itertools.product([0, 1], repeat=nv):
            val = dict(zip(base, bits))
            X = [val[x] for x in xs]
            Y = [val[y] for y in ys]
            truth = X <= Y  # python list comparison is lexicographic
            ass = [l if b else -l for l, b in zip(base, bits)]
            ok = sat_with(cls, ass) if cls else True
            assert ok == truth, (xs, ys, bits, ok, truth)
    print('lex OK')


def test_orbit():
    P = 4
    G = IS.group_elements(P)
    assert len(G) == 24 * 6 ** 4
    V = [(x, i) for x in range(P) for i in range(3)]
    pairs = [(u, v) for u, v in itertools.combinations(V, 2) if u[0] != v[0]]
    rnd = random.Random(2)
    for trial in range(5):
        C = rnd.sample(pairs, rnd.randint(3, 9))
        Cs = frozenset(IS.cedge(u, v) for u, v in C)
        ob = IS.orbit(C, G)
        stab = sum(1 for g in G if frozenset(IS.cedge(g[u], g[v]) for u, v in Cs) == Cs)
        assert len(ob) * stab == len(G), (len(ob), stab)
    print('orbit OK')


if __name__ == '__main__':
    test_counter()
    test_lex()
    test_orbit()
