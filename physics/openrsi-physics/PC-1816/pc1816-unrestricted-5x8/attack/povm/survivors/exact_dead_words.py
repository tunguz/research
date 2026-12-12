#!/usr/bin/env python3
"""EXACT certificates (rational arithmetic in Q(w), w = exp(2 pi i/3)) that a
given Alice word cannot be excluded by any Bob POVM at the maximally
entangled state (G = I), for Alice configurations from the E57 library.

Lemma (Farkas).  If a Hermitian H satisfies  B_x^dag H B_x >= 0  (PSD) for a
basis B_x of a_x^perp, for every ray a_x of the word w, and tr(H) < 0, then no
Bob POVM excludes w: each rank-one element b b^dag of an excluding POVM has b
orthogonal to some a_x, so b^dag H b >= 0, and the elements sum to I, giving
tr(H) >= 0.  A configuration with such a word admits no pseudo-telepathy
game at G = I for ANY number of Bob settings (a classical strategy answering
with w on Alice's side always finds a compatible Bob outcome).

The numerical dual SDP (with a margin) is rounded to Q(w) with denominator
DEN and then verified exactly: tr(H) < 0 and, for each ray, the 2x2 Hermitian
compression has positive diagonal and nonnegative determinant (all rational).
Alice rays are exact Z[w] vectors recovered from the library and checked
against the floating-point rays used by the search.
Usage: exact_dead_words.py IDX[,IDX...] [more configs...]
       exact_dead_words.py --jsonl results/hard_e57_six.jsonl"""
import itertools
import json
import os
import sys
from fractions import Fraction as F

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', '..', '..', 'search'))
import library_sweep as LS            # noqa: E402
from zw import UNITS                  # noqa: E402

DEN = 10 ** 6
W = np.exp(2j * np.pi / 3)


# ---- exact Q(w) arithmetic on pairs (p, q) = p + q w ----------------------
def add(x, y): return (x[0] + y[0], x[1] + y[1])
def sub(x, y): return (x[0] - y[0], x[1] - y[1])
def mul(x, y):
    a, b = x; c, d = y
    return (a * c - b * d, a * d + b * c - b * d)
def conj(x): return (x[0] - x[1], -x[1])
def nrm(x): return x[0] * x[0] - x[0] * x[1] + x[1] * x[1]
def is_real(x): return x[1] == 0
ZERO = (F(0), F(0))


def exact_ray(v):
    v = np.asarray(v, dtype=complex)
    k = next(i for i in range(3) if abs(v[i]) > 1e-9)
    v = v / v[k]
    out = []
    for c in v:
        if abs(c) < 1e-9:
            out.append((0, 0))
            continue
        assert abs(abs(c) - 1) < 1e-9
        j = int(round(np.angle(c) / (np.pi / 3))) % 6
        assert abs(c - np.exp(1j * np.pi * j / 3)) < 1e-9
        out.append(UNITS[j])
    return tuple(out)


def to_c(x): return complex(x[0]) + complex(x[1]) * W


def cross(x, y):
    return (sub(mul(x[1], y[2]), mul(x[2], y[1])),
            sub(mul(x[2], y[0]), mul(x[0], y[2])),
            sub(mul(x[0], y[1]), mul(x[1], y[0])))


def perp_basis(a):
    """Two independent exact vectors orthogonal (Hermitian) to a."""
    E = [((1, 0), (0, 0), (0, 0)), ((0, 0), (1, 0), (0, 0)), ((0, 0), (0, 0), (1, 0))]
    cands = []
    for e in E:
        c = tuple(conj(t) for t in cross(a, e))        # conj(a x e) is orthogonal to a
        if any(t != (0, 0) for t in c):
            cands.append(c)
    for b1, b2 in itertools.combinations(cands, 2):
        cr = cross(b1, b2)
        if any(t != (0, 0) for t in cr):
            return b1, b2
    raise ValueError('no basis')


def herm_form(H, x, y):
    """x^dag H y (exact)."""
    s = ZERO
    for i in range(3):
        for j in range(3):
            s = add(s, mul(mul(conj(x[i]), H[i][j]), y[j]))
    return s


def rationalize(z):
    q = F(round(z.imag / (np.sqrt(3) / 2) * DEN), DEN)
    p = F(round((z.real + float(q) / 2) * DEN), DEN)
    return (p, q)


def dual_numeric(rays_c, margin=2e-3):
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
    return H.value


def certify(rays_exact, rays_c):
    Hn = dual_numeric(rays_c)
    if Hn is None:
        return None
    H = [[None] * 3 for _ in range(3)]
    for i in range(3):
        H[i][i] = (F(round(Hn[i, i].real * DEN), DEN), F(0))
        for j in range(i + 1, 3):
            H[i][j] = rationalize(Hn[i, j])
            H[j][i] = conj(H[i][j])
    tr = add(add(H[0][0], H[1][1]), H[2][2])
    assert is_real(tr)
    if not tr[0] < 0:
        return None
    for a in rays_exact:
        ae = tuple((F(t[0]), F(t[1])) for t in a)
        b1, b2 = perp_basis(ae)
        # orthogonality of the basis to a (exact)
        for b in (b1, b2):
            assert herm_form([[(F(int(i == j)), F(0)) for j in range(3)] for i in range(3)], ae, b) == ZERO
        m11 = herm_form(H, b1, b1); m22 = herm_form(H, b2, b2); m12 = herm_form(H, b1, b2)
        assert is_real(m11) and is_real(m22)
        det = m11[0] * m22[0] - nrm(m12)
        if not (m11[0] > 0 and m22[0] > 0 and det >= 0):
            return None
    return {'trace': str(tr[0]), 'H': [[[str(H[i][j][0]), str(H[i][j][1])] for j in range(3)] for i in range(3)]}


def main():
    LS.init('e57')
    ER = [exact_ray(v) for v in LS.RAYS]
    for ev, v in zip(ER, LS.RAYS):
        z = np.array([to_c(c) for c in ev]); z /= np.linalg.norm(z)
        assert abs(abs(np.vdot(z, v)) - 1) < 1e-9
    args = sys.argv[1:]
    if args and args[0] == '--jsonl':
        configs = [json.loads(l)['idx'] for l in open(args[1]) if l.strip()]
    else:
        configs = [[int(t) for t in a.split(',')] for a in args]
    import warnings
    warnings.filterwarnings('ignore')
    import cvxpy as cp
    report = []
    for idx in configs:
        bases = [LS.BASES[b] for b in idx]
        found = None
        tried = 0
        for word in itertools.product(range(3), repeat=len(idx)):
            rays_e = [ER[bases[x][word[x]]] for x in range(len(idx))]
            rays_c = [LS.RAYS[bases[x][word[x]]] for x in range(len(idx))]
            # quick numerical primal test: is I in sum of PSD(a^perp)?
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
            cert = certify(rays_e, rays_c)
            if cert is not None:
                found = {'word': list(word), 'rays': [list(map(list, r)) for r in rays_e], 'certificate': cert}
                break
            if tried >= 10:
                break
        report.append({'idx': idx, 'certified_word': found, 'numerically_unexcludable_tried': tried})
        print(idx, 'EXACT certificate for word %s, tr(H) = %s' % (found['word'], found['certificate']['trace'])
              if found else 'no exact certificate found (tried %d)' % tried, flush=True)
    out = os.path.join(HERE, 'results', 'exact_dead_words.json')
    json.dump(report, open(out, 'w'), indent=1)
    print('wrote', out)


if __name__ == '__main__':
    main()
