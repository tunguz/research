#!/usr/bin/env python3
"""Independent exact check of the track's dead-word certificates for the 16
E57 six-basis orbits of hard_e57_six.jsonl.  For the certified word w of each
orbit: (1) the listed exact rays (p + q*w, w = exp(2 pi i/3)) must be the
library rays of that word (compared numerically to LS.RAYS up to phase);
(2) H must be Hermitian over Q(w); (3) tr H < 0; (4) for every ray a of the
word, B^H H B >= 0 for an exact basis B of a^perp (2x2 Hermitian: diagonal
>= 0 and det >= 0).  Then no Bob POVM excludes w at G = I (Farkas lemma:
every element of an excluding rank-one POVM lies in some a^perp)."""
import json
import sys
from fractions import Fraction as F
import numpy as np

sys.path.insert(0, '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/search')
import library_sweep as LS

R = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/attack/povm/survivors/results/'
W = np.exp(2j * np.pi / 3)


def add(x, y): return (x[0] + y[0], x[1] + y[1])
def mul(x, y):
    a, b = x; c, d = y
    return (a * c - b * d, a * d + b * c - b * d)
def conj(x): return (x[0] - x[1], -x[1])
def nrm(x): return x[0] * x[0] - x[0] * x[1] + x[1] * x[1]
def neg(x): return (-x[0], -x[1])
Z = (F(0), F(0))


def to_c(x): return complex(x[0]) + complex(x[1]) * W


def perp_basis(a):
    ca = [conj(t) for t in a]
    cands = [(ca[1], neg(ca[0]), Z), (ca[2], Z, neg(ca[0])), (Z, ca[2], neg(ca[1]))]
    cands = [v for v in cands if any(t != Z for t in v)]
    for i in range(len(cands)):
        for j in range(i + 1, len(cands)):
            u, v = np.array([to_c(t) for t in cands[i]]), np.array([to_c(t) for t in cands[j]])
            if np.linalg.matrix_rank(np.array([u, v]), tol=1e-9) == 2:
                return cands[i], cands[j]
    raise ValueError


def herm_form(u, H, v):  # u^H H v
    s = Z
    for i in range(3):
        for j in range(3):
            s = add(s, mul(mul(conj(u[i]), H[i][j]), v[j]))
    return s


LS.init('e57')
hard = [json.loads(l) for l in open(R + 'hard_e57_six.jsonl')]
cert = {tuple(c['idx']): c for c in json.load(open(R + 'exact_dead_words.json'))}
nok = 0
for h in hard:
    idx = tuple(h['idx'])
    c = cert.get(idx)
    if c is None:
        print(idx, 'NO CERTIFICATE'); continue
    cw = c['certified_word']
    w = cw['word']
    rays = [tuple((F(p), F(q)) for p, q in r) for r in cw['rays']]
    ok = True
    # (1) rays match the library
    for x, r in enumerate(rays):
        lib = LS.RAYS[LS.BASES[idx[x]][w[x]]]
        v = np.array([to_c(t) for t in r]); v = v / np.linalg.norm(v)
        if abs(abs(np.vdot(v, lib)) - 1) > 1e-9:
            ok = False; print(idx, 'ray mismatch at', x)
    H = [[(F(e[0]), F(e[1])) for e in row] for row in cw['certificate']['H']]
    for i in range(3):
        for j in range(3):
            if H[j][i] != conj(H[i][j]):
                ok = False; print(idx, 'not Hermitian', i, j)
    tr = add(add(H[0][0], H[1][1]), H[2][2])
    if not (tr[1] == 0 and tr[0] < 0):
        ok = False; print(idx, 'trace not negative', tr)
    for r in rays:
        u, v = perp_basis(r)
        m00, m11, m01 = herm_form(u, H, u), herm_form(v, H, v), herm_form(u, H, v)
        if m00[1] != 0 or m11[1] != 0:
            ok = False; print(idx, 'diag not real')
        if not (m00[0] >= 0 and m11[0] >= 0 and m00[0] * m11[0] - nrm(m01) >= 0):
            ok = False; print(idx, 'compression not PSD', float(m00[0]), float(m11[0]))
    nok += ok
    print(idx, 'word', w, 'trace %.5f' % float(tr[0]), 'EXACT-OK' if ok else 'FAIL')
print('verified', nok, 'of', len(hard))
