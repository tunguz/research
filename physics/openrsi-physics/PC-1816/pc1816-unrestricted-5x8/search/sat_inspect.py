#!/usr/bin/env python3
"""Solve the C4-free relaxation and print the Alice/Bob type matrix of a model."""
import sys, itertools, time
sys.path.insert(0, __import__('os').path.dirname(__file__))
from sat_proj import build, decode
from pysat.solvers import Solver


def types(Om, Em, m, n):
    T = []
    for x in range(m):
        row = []
        for y in range(n):
            A = [3 * x + o for o in range(3)]
            B = [3 * m + 3 * y + b for b in range(3)]
            z = sum(Om[a][b] for a in A for b in B)
            eq = sum(Em[a][b] for a in A for b in B)
            row.append({0: '.', 1: '1', 4: 'S', 6: 'B'}.get(z, '?%d' % z) if eq in (0, 1, 3) else '!')
        T.append(''.join(row))
    return T


def main():
    m, n = int(sys.argv[1]), int(sys.argv[2])
    cnf, pool, O, E = build(m, n)
    with Solver(name='cadical195', bootstrap_with=cnf.clauses) as s:
        print(s.solve())
        Om, Em = decode(s.get_model(), pool, m, n, O, E)
    for r in types(Om, Em, m, n):
        print(r)
    S = 3 * (m + n)
    aa = sum(Om[p][q] for p in range(3 * m) for q in range(3 * m) if p // 3 != q // 3) // 2
    bb = sum(Om[p][q] for p in range(3 * m, S) for q in range(3 * m, S) if p // 3 != q // 3) // 2
    print('cross-basis orthogonal pairs: Alice-Alice', aa, 'Bob-Bob', bb)


if __name__ == '__main__':
    main()
