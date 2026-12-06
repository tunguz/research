#!/usr/bin/env python3
"""Graphs with no independent transversal (every Alice word contains a
G-adjacent pair), under the local rules of graph_sat.py.  Prints the fewest
edges that are combinatorially possible, and optionally enumerates solutions.
"""
import itertools
import json
import sys

from pysat.card import CardEnc, EncType
from pysat.formula import CNF, IDPool
from pysat.solvers import Solver


def build(P, E):
    V = [(x, i) for x in range(P) for i in range(3)]
    pool = IDPool()
    cnf = CNF()

    def e(u, v):
        if u > v:
            u, v = v, u
        return pool.id(('e', u, v))

    cross = [(u, v) for u, v in itertools.combinations(V, 2) if u[0] != v[0]]
    for quad in itertools.combinations(V, 4):
        a, b, c, d = quad
        for p, q, r, s in ((a, b, c, d), (a, b, d, c), (a, c, b, d)):
            pairs = [(p, q), (q, r), (r, s), (s, p)]
            if all(x[0] != y[0] for x, y in pairs):
                cnf.append([-e(x, y) for x, y in pairs])
    for u in V:
        for x in range(P):
            if x != u[0]:
                cnf.append([-e(u, (x, i)) for i in range(3)])
    for x, y in itertools.combinations(range(P), 2):
        for perm in itertools.permutations(range(3)):
            cnf.append([-e((x, i), (y, j)) for i in range(3) for j in range(3) if j != perm[i]])
    for t in itertools.product(range(3), repeat=P):
        word = [(x, t[x]) for x in range(P)]
        cnf.append([e(u, v) for u, v in itertools.combinations(word, 2)])
    card = CardEnc.atmost(lits=[e(u, v) for u, v in cross], bound=E, vpool=pool, encoding=EncType.seqcounter)
    cnf.extend(card.clauses)
    import symbreak
    cnf.extend(symbreak.clauses(P, e, pool))
    return cnf, pool, cross


if __name__ == '__main__':
    P = int(sys.argv[1])
    for E in range(6, 40):
        cnf, pool, cross = build(P, E)
        with Solver(name='cadical195', bootstrap_with=cnf.clauses) as s:
            if s.solve():
                m = set(l for l in s.get_model() if l > 0)
                edges = [(u, v) for u, v in cross if pool.id(('e', min(u, v), max(u, v))) in m]
                print(f'P={P}: no independent transversal is possible with {E} edges:', edges, flush=True)
                json.dump(edges, open(f'results/nit_P{P}_min.json', 'w'))
                break
            print(f'P={P}: impossible with <= {E} edges', flush=True)
