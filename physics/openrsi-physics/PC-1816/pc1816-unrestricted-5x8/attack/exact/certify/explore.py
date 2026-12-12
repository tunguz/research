#!/usr/bin/env python3
"""Exploration (sympy): reduce a core to polynomial equations in K's matrix B.

Coordinates: the reference setting R is K-orthonormal; write vectors in that
basis.  Then K acts as the Hermitian PD matrix B and
    a^* K^m b = 0   <=>   a_vec^* B^(m-1) b_vec = 0.
Same-setting pairs: m = 1 (standard orthogonality); edges: m = 0 (B^{-1} -> adj B).
Vertex expressions V(v) satisfy V(v) = lambda v_vec for a scalar lambda (maybe 0).
"""
import itertools
import json
import sys

import sympy as sp

d0, d1, d2 = sp.symbols('d0 d1 d2', positive=True)
a01, b01, a02, b02, a12, b12 = sp.symbols('a01 b01 a02 b02 a12 b12', real=True)
SYMS = [d0, d1, d2, a01, b01, a02, b02, a12, b12]
I = sp.I
B = sp.Matrix([[d0, a01 + I * b01, a02 + I * b02],
               [a01 - I * b01, d1, a12 + I * b12],
               [a02 - I * b02, a12 - I * b12, d2]])
ADJ = B.adjugate().applyfunc(sp.expand)
DET = sp.expand(B.det())
M01 = sp.expand(d0 * d1 - a01**2 - b01**2)
M02 = sp.expand(d0 * d2 - a02**2 - b02**2)
M12 = sp.expand(d1 * d2 - a12**2 - b12**2)
ATOMS = {'d0': d0, 'd1': d1, 'd2': d2, 'm01': M01, 'm02': M02, 'm12': M12, 'det': DET}


def conjv(v):
    return sp.Matrix([sp.expand(sp.conjugate(x)) for x in v])


def cross(x, y):
    return sp.Matrix([x[1] * y[2] - x[2] * y[1], x[2] * y[0] - x[0] * y[2], x[0] * y[1] - x[1] * y[0]]).applyfunc(sp.expand)


def herm(x, y):
    return sp.expand(sum(sp.conjugate(x[i]) * y[i] for i in range(3)))


def strip_positive(exprs):
    """Divide a list of polynomials by their common factors that are positive atoms."""
    exprs = [sp.expand(e) for e in exprs]
    removed = []
    changed = True
    while changed:
        changed = False
        for name, at in ATOMS.items():
            if all(e == 0 for e in exprs):
                return exprs, removed
            ok = True
            qs = []
            for e in exprs:
                if e == 0:
                    qs.append(0)
                    continue
                q, r = sp.div(sp.Poly(e, *SYMS), sp.Poly(at, *SYMS))
                if not r.is_zero:
                    ok = False
                    break
                qs.append(q.as_expr())
            if ok:
                exprs = [sp.expand(q) for q in qs]
                removed.append(name)
                changed = True
    # numeric content
    return exprs, removed


def mvec(m, v):
    if m == 1:
        return v
    if m == 0:
        return (ADJ * v).applyfunc(sp.expand)
    raise ValueError


def degree(v):
    return max((sp.Poly(x, *SYMS).total_degree() if x != 0 else 0) for x in v)


def reduce_core(P, edges, ref, verbose=False):
    V = [(x, i) for x in range(P) for i in range(3)]
    rel = {}
    for x in range(P):
        for i, j in itertools.combinations(range(3), 2):
            rel.setdefault((x, i), []).append(((x, j), 1))
            rel.setdefault((x, j), []).append(((x, i), 1))
    for u, v in edges:
        u, v = tuple(u), tuple(v)
        rel.setdefault(u, []).append((v, 0))
        rel.setdefault(v, []).append((u, 0))
    has_edge = {tuple(w) for e in edges for w in e}
    expr = {}
    steps = []
    for i in range(3):
        e = sp.zeros(3, 1)
        e[i] = 1
        expr[(ref, i)] = e
    while True:
        best = None
        for v in V:
            if v in expr:
                continue
            srcs = [(w, m) for (w, m) in rel.get(v, []) if w in expr]
            if len(srcs) < 2:
                continue
            for s1, s2 in itertools.combinations(srcs, 2):
                c1 = mvec(s1[1], expr[s1[0]])
                c2 = mvec(s2[1], expr[s2[0]])
                cand = conjv(cross(c1, c2))
                if all(x == 0 for x in cand):
                    continue
                cand2, removed = strip_positive(list(cand))
                cand2 = sp.Matrix(cand2)
                deg = degree(cand2)
                if best is None or deg < best[0]:
                    best = (deg, v, s1, s2, cand2, removed)
        if best is None:
            break
        deg, v, s1, s2, cand2, removed = best
        expr[v] = cand2
        steps.append({'v': v, 'from': [s1, s2], 'removed': removed, 'deg': deg})
        if verbose:
            print('  ', v, 'from', s1, s2, 'deg', deg, 'removed', removed, list(cand2))
    unknown = [v for v in V if v not in expr and v in has_edge]
    residuals = []
    for v in V:
        for (w, m) in rel.get(v, []):
            if v < w and v in expr and w in expr:
                r = herm(expr[v], mvec(m, expr[w]))
                if r != 0:
                    rr, removed = strip_positive([r])
                    residuals.append({'pair': (v, w, m), 'poly': rr[0], 'removed': removed})
    return expr, steps, unknown, residuals


if __name__ == '__main__':
    f = sys.argv[1]
    P = int(sys.argv[2])
    idx = [int(a) for a in sys.argv[3:]]
    st = json.load(open(f))
    for k in idx:
        C = st['cores'][k]
        parts = sorted({u[0] for e in C for u in e})
        print('core', k, 'edges', C)
        for ref in parts:
            expr, steps, unknown, residuals = reduce_core(P, C, ref, verbose=False)
            print(' ref', ref, 'unknown', unknown, 'nres', len(residuals),
                  'degs', [sp.Poly(r['poly'], *SYMS).total_degree() for r in residuals])
            for r in residuals:
                print('    ', r['pair'], r['removed'], sp.factor(r['poly']) if len(str(r['poly'])) < 400 else str(r['poly'])[:400])
