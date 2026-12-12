#!/usr/bin/env python3
"""EXACT dead-word certificates for the Gaussian / real libraries (gauss2,
real2, u12 is not supported) in rational arithmetic over Q(i).

Same lemma as exact_dead_words.py: a Hermitian H with tr(H) < 0 whose 2x2
compressions to a_x^perp are PSD for every ray a_x of an Alice word w shows
that no Bob POVM excludes w at G = I, so the Alice configuration admits no
pseudo-telepathy game at the maximally entangled state, for any number of
Bob settings.  Rays are recovered exactly (Gaussian rationals) from the
library and checked to be parallel to the floating-point rays.
Usage: exact_dead_words_qi.py LIB IDX[,IDX...] [more configs...]
Writes results/exact_dead_words_<lib>.json"""
import itertools
import json
import os
import sys
from fractions import Fraction as F

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', '..', '..', 'search'))
import library_sweep as LS            # noqa: E402

DEN = 10 ** 6


def add(x, y): return (x[0] + y[0], x[1] + y[1])
def sub(x, y): return (x[0] - y[0], x[1] - y[1])
def mul(x, y): return (x[0] * y[0] - x[1] * y[1], x[0] * y[1] + x[1] * y[0])
def conj(x): return (x[0], -x[1])
def nrm(x): return x[0] * x[0] + x[1] * x[1]
ZERO = (F(0), F(0))


def exact_ray(v):
    v = np.asarray(v, dtype=complex)
    k = next(i for i in range(3) if abs(v[i]) > 1e-9)
    v = v / v[k]
    out = tuple((F(c.real).limit_denominator(12), F(c.imag).limit_denominator(12)) for c in v)
    z = np.array([complex(float(a), float(b)) for a, b in out])
    assert abs(abs(np.vdot(z / np.linalg.norm(z), v / np.linalg.norm(v))) - 1) < 1e-12, 'ray not recovered'
    return out


def cross(x, y):
    return (sub(mul(x[1], y[2]), mul(x[2], y[1])),
            sub(mul(x[2], y[0]), mul(x[0], y[2])),
            sub(mul(x[0], y[1]), mul(x[1], y[0])))


def perp_basis(a):
    E = [((F(1), F(0)), ZERO, ZERO), (ZERO, (F(1), F(0)), ZERO), (ZERO, ZERO, (F(1), F(0)))]
    cands = []
    for e in E:
        c = tuple(conj(t) for t in cross(a, e))
        if any(t != ZERO for t in c):
            cands.append(c)
    for b1, b2 in itertools.combinations(cands, 2):
        if any(t != ZERO for t in cross(b1, b2)):
            return b1, b2
    raise ValueError


def form(H, x, y):
    s = ZERO
    for i in range(3):
        for j in range(3):
            s = add(s, mul(mul(conj(x[i]), H[i][j]), y[j]))
    return s


def certify(rays_e, rays_c, margin=2e-3):
    import cvxpy as cp
    H = cp.Variable((3, 3), hermitian=True)
    cons = [H << np.eye(3), H >> -np.eye(3)]
    for a in rays_c:
        _, _, vh = np.linalg.svd(a.conj()[None, :])
        U = np.array([vh[1].conj(), vh[2].conj()]).T
        cons.append(U.conj().T @ H @ U >> margin * np.eye(2))
    p = cp.Problem(cp.Minimize(cp.real(cp.trace(H))), cons)
    p.solve(solver=cp.CLARABEL)
    if p.status not in ('optimal', 'optimal_inaccurate') or p.value > -1e-6:
        return None
    Hn = H.value
    Hx = [[None] * 3 for _ in range(3)]
    for i in range(3):
        Hx[i][i] = (F(round(Hn[i, i].real * DEN), DEN), F(0))
        for j in range(i + 1, 3):
            Hx[i][j] = (F(round(Hn[i, j].real * DEN), DEN), F(round(Hn[i, j].imag * DEN), DEN))
            Hx[j][i] = conj(Hx[i][j])
    tr = Hx[0][0][0] + Hx[1][1][0] + Hx[2][2][0]
    if not tr < 0:
        return None
    I3 = [[(F(int(i == j)), F(0)) for j in range(3)] for i in range(3)]
    for a in rays_e:
        b1, b2 = perp_basis(a)
        assert form(I3, a, b1) == ZERO and form(I3, a, b2) == ZERO
        m11, m22, m12 = form(Hx, b1, b1), form(Hx, b2, b2), form(Hx, b1, b2)
        assert m11[1] == 0 and m22[1] == 0
        if not (m11[0] > 0 and m22[0] > 0 and m11[0] * m22[0] - nrm(m12) >= 0):
            return None
    return {'trace': str(tr), 'H': [[[str(Hx[i][j][0]), str(Hx[i][j][1])] for j in range(3)] for i in range(3)]}


def main():
    import warnings
    warnings.filterwarnings('ignore')
    import cvxpy as cp
    lib = sys.argv[1]
    LS.init(lib)
    ER = [exact_ray(v) for v in LS.RAYS]
    configs = [[int(t) for t in a.split(',')] for a in sys.argv[2:]]
    report = []
    for idx in configs:
        bases = [LS.BASES[b] for b in idx]
        found, tried = None, 0
        for word in itertools.product(range(3), repeat=len(idx)):
            rays_c = [LS.RAYS[bases[x][word[x]]] for x in range(len(idx))]
            Xs = [cp.Variable((2, 2), hermitian=True) for _ in rays_c]
            expr = 0
            for X, a in zip(Xs, rays_c):
                _, _, vh = np.linalg.svd(a.conj()[None, :])
                U = np.array([vh[1].conj(), vh[2].conj()]).T
                expr = expr + U @ X @ U.conj().T
            pr = cp.Problem(cp.Minimize(0), [expr == np.eye(3)] + [X >> 0 for X in Xs])
            pr.solve(solver=cp.CLARABEL)
            if pr.status in ('optimal', 'optimal_inaccurate'):
                continue
            tried += 1
            rays_e = [ER[bases[x][word[x]]] for x in range(len(idx))]
            cert = certify(rays_e, rays_c)
            if cert is not None:
                found = {'word': list(word), 'certificate': cert}
                break
            if tried >= 10:
                break
        report.append({'lib': lib, 'idx': idx, 'certified_word': found, 'tried': tried})
        print(lib, idx, ('EXACT certificate word %s tr(H) = %s' % (found['word'], found['certificate']['trace']))
              if found else 'no certificate (tried %d)' % tried, flush=True)
    json.dump(report, open(os.path.join(HERE, 'results', 'exact_dead_words_%s.json' % lib), 'w'), indent=1)


if __name__ == '__main__':
    main()
