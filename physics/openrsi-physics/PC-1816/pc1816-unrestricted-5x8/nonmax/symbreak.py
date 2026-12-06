#!/usr/bin/env python3
"""Lex-leader symmetry breaking for the G-adjacency SAT models.

The formulas are invariant under relabelling Alice settings and outcomes
(all learned cores are blocked under every relabelling).  For each generator
sigma (adjacent transpositions of outcomes within a setting, and of settings)
we add  e <=_lex sigma(e)  on the edge variables in a fixed order.  The lex-least
member of every orbit satisfies all of them, so no orbit is lost.
"""
import itertools


def lex_leq(xs, ys, pool, tag):
    """CNF for xs <=_lex ys (lists of literals)."""
    cls = []
    a = [pool.id((tag, k)) for k in range(len(xs) + 1)]
    cls.append([a[0]])
    for k, (x, y) in enumerate(zip(xs, ys)):
        if x == y:
            cls.append([-a[k], a[k + 1]])
            continue
        cls.append([-a[k], -x, y])
        cls.append([-a[k], x, y, a[k + 1]])
        cls.append([-a[k], -x, -y, a[k + 1]])
    return cls


def clauses(P, ev, pool):
    """ev(u, v) -> edge variable.  Returns lex-leader clauses for the generators."""
    V = [(x, i) for x in range(P) for i in range(3)]
    order = [(u, v) for u, v in itertools.combinations(V, 2) if u[0] != v[0]]
    xs = [ev(u, v) for u, v in order]
    gens = []
    for x in range(P):
        for i in range(2):
            gens.append({(x, i): (x, i + 1), (x, i + 1): (x, i)})
    for x in range(P - 1):
        m = {}
        for i in range(3):
            m[(x, i)] = (x + 1, i)
            m[(x + 1, i)] = (x, i)
        gens.append(m)
    out = []
    for k, m in enumerate(gens):
        s = lambda w: m.get(w, w)
        ys = [ev(s(u), s(v)) for u, v in order]
        out += lex_leq(xs, ys, pool, ('lex', k))
    return out
