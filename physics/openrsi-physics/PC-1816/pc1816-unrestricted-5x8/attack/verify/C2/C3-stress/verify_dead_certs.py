#!/usr/bin/env python3
"""C3-stress: independent EXACT re-verification of the dead-word certificates
in attack/povm/survivors/results/exact_dead5.jsonl.

Independent of the track's code: exact rays are rebuilt from the library
definition (the first unnormalized representative in the enumeration order of
library_sweep.library, entries 0 / 6th roots of unity / {0,+-1,+-2} /
{0,+-1,+-i,+-1+-i}); arithmetic is in Q(sqrt(-d)) (d = 3 for e57, d = 1 for
Q(i)) with a + b*sqrt(-d) representation (the track used p + q*omega);
PSD of the compression to a^perp is tested via ALL principal minors of the
3x3 matrix P H P, P = I - a a^dag / (a^dag a) (no basis of a^perp is built).

Lemma checked: tr H < 0 and P_a H P_a >= 0 for every ray a of the word
=> no Bob POVM excludes the word at G = I (every rank-one excluding element
b b^dag has b in some a^perp, so b^dag H b = b^dag P H P b >= 0; summing over a
POVM resolving I gives tr H >= 0, contradiction)."""
import itertools
import json
import os
import sys
from fractions import Fraction as Fr

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, '..', '..', '..', '..'))
CR = os.path.join(ROOT, 'attack', 'povm', 'survivors', 'results')


class Q:
    """a + b*sqrt(-d), a, b rational."""
    __slots__ = ('a', 'b', 'd')

    def __init__(self, a, b, d):
        self.a = Fr(a); self.b = Fr(b); self.d = d

    def __add__(s, o): return Q(s.a + o.a, s.b + o.b, s.d)
    def __sub__(s, o): return Q(s.a - o.a, s.b - o.b, s.d)
    def __mul__(s, o): return Q(s.a * o.a - s.d * s.b * o.b, s.a * o.b + s.b * o.a, s.d)
    def conj(s): return Q(s.a, -s.b, s.d)
    def inv(s):
        n = s.a * s.a + s.d * s.b * s.b
        return Q(s.a / n, -s.b / n, s.d)
    def iszero(s): return s.a == 0 and s.b == 0
    def isreal(s): return s.b == 0
    def __complex__(s): return complex(float(s.a), float(s.b) * np.sqrt(s.d))
    def __repr__(s): return '(%s + %s*sqrt(-%d))' % (s.a, s.b, s.d)


def vals_exact(lib):
    if lib == 'e57':
        d = 3
        h = Fr(1, 2)
        # exp(2 pi i k/6), k = 0..5
        units = [Q(1, 0, d), Q(h, h, d), Q(-h, h, d), Q(-1, 0, d), Q(-h, -h, d), Q(h, -h, d)]
        return d, [Q(0, 0, d)] + units
    if lib == 'real2':
        d = 1
        return d, [Q(x, 0, d) for x in (0, 1, -1, 2, -2)]
    if lib == 'gauss2':
        d = 1
        return d, [Q(re, im, d) for re, im in ((0, 0), (1, 0), (-1, 0), (0, 1), (0, -1), (1, 1), (1, -1), (-1, 1), (-1, -1))]
    raise ValueError(lib)


def exact_library(lib):
    d, vals = vals_exact(lib)
    rays_f, rays_e = [], []
    for v in itertools.product(vals, repeat=3):
        vf = np.array([complex(c) for c in v])
        n = np.linalg.norm(vf)
        if n < 1e-9:
            continue
        vf = vf / n
        if not any(abs(abs(np.vdot(vf, r)) - 1) < 1e-9 for r in rays_f):
            rays_f.append(vf)
            rays_e.append(tuple(v))
    return d, rays_f, rays_e


def herm_inner(x, y, d):
    s = Q(0, 0, d)
    for i in range(3):
        s = s + x[i].conj() * y[i]
    return s


def check_cert(H, rays, d):
    """H: 3x3 list of Q; rays: list of exact 3-vectors. Returns (ok, reason)."""
    for i in range(3):
        if not H[i][i].isreal():
            return False, 'diag not real'
        for j in range(3):
            hij, hji = H[i][j], H[j][i].conj()
            if not (hij.a == hji.a and hij.b == hji.b):
                return False, 'not Hermitian'
    tr = H[0][0] + H[1][1] + H[2][2]
    if not tr.a < 0:
        return False, 'trace not negative'
    for a in rays:
        na = herm_inner(a, a, d)            # real positive
        inv = na.inv()
        # P = I - a a^dag / na
        P = [[(Q(1 if i == j else 0, 0, d) - a[i] * a[j].conj() * inv) for j in range(3)] for i in range(3)]
        PH = [[sum((P[i][k] * H[k][j] for k in range(3)), Q(0, 0, d)) for j in range(3)] for i in range(3)]
        M = [[sum((PH[i][k] * P[k][j] for k in range(3)), Q(0, 0, d)) for j in range(3)] for i in range(3)]
        # M a = 0 exactly
        for i in range(3):
            if not sum((M[i][k] * a[k] for k in range(3)), Q(0, 0, d)).iszero():
                return False, 'P not annihilating a'
        # all principal minors >= 0
        for i in range(3):
            if not (M[i][i].isreal() and M[i][i].a >= 0):
                return False, 'diag minor negative'
        for i, j in itertools.combinations(range(3), 2):
            m2 = M[i][i] * M[j][j] - M[i][j] * M[j][i]
            if not (m2.isreal() and m2.a >= 0):
                return False, '2x2 minor negative'
        det = (M[0][0] * (M[1][1] * M[2][2] - M[1][2] * M[2][1])
               - M[0][1] * (M[1][0] * M[2][2] - M[1][2] * M[2][0])
               + M[0][2] * (M[1][0] * M[2][1] - M[1][1] * M[2][0]))
        if not (det.isreal() and det.a >= 0):
            return False, 'det negative'
    return True, 'ok'


def H_from_record(cert, lib, d):
    H = [[None] * 3 for _ in range(3)]
    for i in range(3):
        for j in range(3):
            p, q = (Fr(t) for t in cert['H'][i][j])
            if lib == 'e57':
                # p + q*omega, omega = -1/2 + sqrt(-3)/2
                H[i][j] = Q(p - q / 2, q / 2, d)
            else:
                H[i][j] = Q(p, q, d)      # p + q i
    return H


def main():
    sys.path.insert(0, os.path.join(ROOT, 'search'))
    import library_sweep as LS
    libs = {}
    jobs = {(l, tuple(i)) for l, i in json.load(open(os.path.join(CR, 'jobs_5x8_cg.json')))}
    recs = [json.loads(l) for l in open(os.path.join(CR, 'exact_dead5.jsonl')) if l.strip()]
    summary = {'records': len(recs), 'verified': 0, 'failed': [], 'not_in_jobs': 0, 'by_lib': {},
               'word_ray_patterns': {}}
    from collections import Counter
    pat = Counter()
    for r in recs:
        lib = r['lib']
        if lib not in libs:
            d, rf, re_ = exact_library(lib)
            LS.init(lib)
            assert len(LS.RAYS) == len(rf)
            for a, b in zip(LS.RAYS, rf):
                assert abs(abs(np.vdot(a, b)) - 1) < 1e-12
            # bases: recompute from exact orthogonality and compare with LS.BASES
            n = len(re_)
            orth = [[herm_inner(re_[i], re_[j], d).iszero() for j in range(n)] for i in range(n)]
            bases = [(i, j, k) for i in range(n) for j in range(i + 1, n) for k in range(j + 1, n)
                     if orth[i][j] and orth[i][k] and orth[j][k]]
            assert bases == [tuple(b) for b in LS.BASES], 'basis list differs'
            libs[lib] = (d, re_, bases)
        d, re_, bases = libs[lib]
        idx = tuple(r['idx'])
        if (lib, idx) not in jobs:
            summary['not_in_jobs'] += 1
        cw = r['certified_word']
        if cw is None:
            summary['failed'].append([lib, list(idx), 'no certificate'])
            continue
        word = cw['word']
        assert len(word) == len(idx) == 5 and all(w in (0, 1, 2) for w in word)
        ray_ids = [bases[b][w] for b, w in zip(idx, word)]
        rays = [re_[k] for k in ray_ids]
        H = H_from_record(cw['certificate'], lib, d)
        ok, why = check_cert(H, rays, d)
        tr = H[0][0] + H[1][1] + H[2][2]
        if lib == 'e57' or True:
            # recorded trace must match
            if Fr(cw['certificate']['trace']) != tr.a:
                ok, why = False, 'trace mismatch'
        if ok:
            summary['verified'] += 1
            summary['by_lib'][lib] = summary['by_lib'].get(lib, 0) + 1
            pat[len(set(ray_ids))] += 1
        else:
            summary['failed'].append([lib, list(idx), why])
    summary['word_ray_patterns'] = {'distinct rays in certified word -> count': dict(pat)}
    json.dump(summary, open(os.path.join(HERE, 'verify_dead_certs.json'), 'w'), indent=1)
    print(json.dumps(summary, indent=1)[:3000])


if __name__ == '__main__':
    main()
