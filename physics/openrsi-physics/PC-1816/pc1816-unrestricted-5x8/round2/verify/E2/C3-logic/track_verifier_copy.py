#!/usr/bin/env python3
"""Independent EXACT re-verification of the dead-word certificates in
attack/povm/survivors/results/exact_dead5.jsonl (claim C3, track C2).

For each record (lib, idx, word, H):
  * rays a_x = LS.RAYS[LS.BASES[idx[x]][word[x]]] are converted to exact
    vectors over Q(sqrt(d)) (d = -3 for e57, d = -1 for gauss2/real2) by an
    entrywise rational fit, checked against the floats to 1e-12;
  * each basis LS.BASES[idx[x]] is checked to be exactly orthogonal;
  * H (given by the track as p + q*omega for e57, re + im*i otherwise) is
    converted to the same field, checked Hermitian, tr H < 0;
  * PSD of H on each plane a_x^perp is checked by a DIFFERENT method than
    the track's (which used a 2x2 compression in a cross-product basis):
    M_x = Q H Q with Q = (a^dag a) I - a a^dag, and all principal minors of
    the 3x3 Hermitian M_x must be >= 0 (exact).
Farkas: such H shows no Bob POVM excludes the word at G = I.
Usage: verify_dead_exact.py [path/to/exact_dead5.jsonl]"""
import itertools
import json
import os
import sys
from fractions import Fraction as F

import numpy as np

ROOT = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8'
sys.path.insert(0, os.path.join(ROOT, 'search'))
import library_sweep as LS  # noqa: E402


class QF:
    """Element a + b*s of Q(s), s^2 = d (d < 0), exact."""
    __slots__ = ('a', 'b', 'd')

    def __init__(self, a, b, d):
        self.a = F(a); self.b = F(b); self.d = d

    def __add__(self, o): return QF(self.a + o.a, self.b + o.b, self.d)
    def __sub__(self, o): return QF(self.a - o.a, self.b - o.b, self.d)
    def __mul__(self, o): return QF(self.a * o.a + self.b * o.b * self.d, self.a * o.b + self.b * o.a, self.d)
    def conj(self): return QF(self.a, -self.b, self.d)
    def is_zero(self): return self.a == 0 and self.b == 0
    def __eq__(self, o): return self.a == o.a and self.b == o.b
    def to_c(self): return complex(float(self.a), float(self.b) * np.sqrt(-self.d))


def exact_entry(c, d):
    s = np.sqrt(-d)
    a = F(c.real).limit_denominator(24)
    b = F(c.imag / s).limit_denominator(24)
    z = QF(a, b, d)
    assert abs(z.to_c() - c) < 1e-12, ('entry not recovered', c, d)
    return z


def exact_ray(v, d):
    v = np.asarray(v, dtype=complex)
    k = next(i for i in range(3) if abs(v[i]) > 1e-9)
    v = v / v[k]
    e = [exact_entry(c, d) for c in v]
    z = np.array([x.to_c() for x in e])
    assert abs(abs(np.vdot(z / np.linalg.norm(z), v / np.linalg.norm(v))) - 1) < 1e-12
    return e


def hdot(x, y, d):
    s = QF(0, 0, d)
    for i in range(3):
        s = s + x[i].conj() * y[i]
    return s


def matmul(A, B, d):
    return [[sum((A[i][k] * B[k][j] for k in range(3)), QF(0, 0, d)) for j in range(3)] for i in range(3)]


def real_of(z):
    assert z.b == 0, 'expected real'
    return z.a


def principal_minors_ok(M):
    # 1x1
    for i in range(3):
        if real_of(M[i][i]) < 0:
            return False, '1x1'
    for i, j in itertools.combinations(range(3), 2):
        if real_of(M[i][i] * M[j][j] - M[i][j] * M[j][i]) < 0:
            return False, '2x2'
    det = (M[0][0] * (M[1][1] * M[2][2] - M[1][2] * M[2][1])
           - M[0][1] * (M[1][0] * M[2][2] - M[1][2] * M[2][0])
           + M[0][2] * (M[1][0] * M[2][1] - M[1][1] * M[2][0]))
    if real_of(det) < 0:
        return False, 'det'
    return True, None


def H_from_record(Hs, lib, d):
    H = [[None] * 3 for _ in range(3)]
    for i in range(3):
        for j in range(3):
            p, q = F(Hs[i][j][0]), F(Hs[i][j][1])
            if lib == 'e57':        # p + q*omega, omega = -1/2 + (1/2) sqrt(-3)
                H[i][j] = QF(p - q / 2, q / 2, d)
            else:                   # p + q*i
                H[i][j] = QF(p, q, d)
    return H


def main():
    path = sys.argv[1] if len(sys.argv) > 1 else os.path.join(
        ROOT, 'attack/povm/survivors/results/exact_dead5.jsonl')
    recs = [json.loads(l) for l in open(path) if l.strip()]
    out = {'records': len(recs), 'verified': 0, 'failed': [], 'uncertified': [], 'by_lib': {}}
    cache = {}
    for r in recs:
        lib, idx = r['lib'], r['idx']
        cw = r.get('certified_word')
        if not cw:
            out['uncertified'].append([lib, idx])
            continue
        d = -3 if lib in ('e57',) else -1
        if lib not in cache:
            LS.init(lib)
            cache[lib] = (list(LS.RAYS), [list(b) for b in LS.BASES], {})
        RAYS, BASES, ER = cache[lib]

        def ex(i):
            if i not in ER:
                ER[i] = exact_ray(RAYS[i], d)
            return ER[i]
        ok = True
        why = None
        # each basis exactly orthogonal, 3 rays
        for b in idx:
            B = BASES[b]
            if len(B) != 3:
                ok, why = False, 'basis size'
            for i, j in itertools.combinations(B, 2):
                if not hdot(ex(i), ex(j), d).is_zero():
                    ok, why = False, 'basis not orthogonal'
        word = cw['word']
        if len(word) != len(idx) or any(not (0 <= t < 3) for t in word):
            ok, why = False, 'bad word'
        H = H_from_record(cw['certificate']['H'], lib, d)
        for i in range(3):
            for j in range(3):
                if not (H[j][i] == H[i][j].conj()):
                    ok, why = False, 'H not Hermitian'
        tr = H[0][0] + H[1][1] + H[2][2]
        if tr.b != 0 or not tr.a < 0:
            ok, why = False, 'trace not negative'
        if F(cw['certificate']['trace']) != tr.a:
            ok, why = False, 'trace mismatch'
        if ok:
            for x in range(len(idx)):
                a = ex(BASES[idx[x]][word[x]])
                n = hdot(a, a, d)
                Q = [[(n if i == j else QF(0, 0, d)) - a[i] * a[j].conj() for j in range(3)] for i in range(3)]
                M = matmul(matmul(Q, H, d), Q, d)
                good, w = principal_minors_ok(M)
                if not good:
                    ok, why = False, 'not PSD on plane of setting %d (%s)' % (x, w)
                    break
        if ok:
            out['verified'] += 1
            out['by_lib'][lib] = out['by_lib'].get(lib, 0) + 1
        else:
            out['failed'].append([lib, idx, why])
    print(json.dumps({k: (v if k != 'failed' else v[:20]) for k, v in out.items()}, indent=1))
    json.dump(out, open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'verify_dead_exact_copy_out.json'), 'w'), indent=1)


if __name__ == '__main__':
    main()
