"""Exact (sympy, Q(omega)) check of the integer cover columns that use only special lines:
rationalise the LP weights c, verify sum_l c_l |l><l| / <l|l> = I exactly with c >= 0, and verify
exactly that every line is orthogonal to some ray of every word claimed excluded."""
import json, itertools
import numpy as np
import sympy as sp
from scipy.optimize import linprog
from fractions import Fraction
import closed_sets as CS
from mub_common import WORDS

w = sp.Rational(-1, 2) + sp.sqrt(3) * sp.I / 2
Fm = sp.Matrix([[1, 1, 1], [1, w, w**2], [1, w**2, w]])
Bs = [sp.eye(3), Fm, sp.diag(1, 1, w) * Fm, sp.diag(1, 1, w**2) * Fm]   # unnormalised columns
R = [[Bs[x][:, j] for j in range(3)] for x in range(4)]


def ip(u, v):
    return sp.nsimplify(sp.expand((u.H * v)[0]))


def cross_conj(u, v):
    c = u.conjugate().cross(v.conjugate())
    return sp.Matrix([sp.expand(t) for t in c])


# exact special lines, matched to numeric CS lines
ex_lines = []
for (x, i), (y, j) in itertools.combinations([(x, i) for x in range(4) for i in range(3)], 2):
    c = cross_conj(R[x][i], R[y][j])
    cn = np.array([complex(t) for t in c]); cn /= np.linalg.norm(cn)
    for k, L in enumerate(CS.lines):
        if abs(abs(np.vdot(L, cn)) - 1) < 1e-9 and k not in [e[0] for e in ex_lines]:
            ex_lines.append((k, c))
ex = dict(ex_lines)
assert len(ex) == len(CS.lines), len(ex)
d = json.load(open('closed_sets.json'))
allok = True
for col in d['int_cols']:
    T = int(col)
    E = CS.E_of(T)
    if any(CS.GENS[g][0] == 'P' for g in E):
        print('column uses planes -> skipped exact check'); allok = False; continue
    Ls = [g for g in E]
    A = np.array([CS.herm_vec(np.outer(CS.lines[g], CS.lines[g].conj())) for g in Ls]).T
    r = linprog(np.ones(len(Ls)), A_eq=A, b_eq=CS.herm_vec(np.eye(3)), bounds=[(0, None)] * len(Ls), method='highs')
    S = sp.zeros(3, 3)
    cs = []
    for k, g in enumerate(Ls):
        c = sp.Rational(Fraction(r.x[k]).limit_denominator(1000).numerator, Fraction(r.x[k]).limit_denominator(1000).denominator)
        if c == 0:
            continue
        v = ex[g]
        S += c * (v * v.H) / ip(v, v)
        cs.append((g, c))
    S = S.applyfunc(lambda t: sp.nsimplify(sp.expand(t)))
    okI = (S - sp.eye(3)).applyfunc(sp.simplify) == sp.zeros(3, 3)
    okexc = True
    for k in range(81):
        if (T >> k) & 1:
            for g, c in cs:
                if not any(ip(ex[g], R[x][WORDS[k][x]]) == 0 for x in range(4)):
                    okexc = False
    print('column %d words: exact POVM sum=I %s, weights %s, exact exclusion %s' % (bin(T).count('1'), okI, [str(c) for _, c in cs], okexc))
    allok &= okI and okexc
print('ALL EXACT OK' if allok else 'NOT all exact-verified')
