#!/usr/bin/env python3
"""Independent EXACT verifier for anystate_certs.py (no code shared with the
generator; exact rationals over Q(sqrt(-3)) / Q(i), NumPy only to read the
float library).

Claim per record (lib, idx, 7-word clique): for every pair (w1, w2) of clique
words, H0 and matrices H_w (w words of the configuration) satisfy
  (a) v^dag H0 v >= 0 for v = conj(a1 x a2), a1 in w1, a2 in w2 not parallel,
      and Q H0 Q >= 0 (Q = (a^dag a) I - a a^dag) for parallel (shared) rays;
  (b) Q H_w Q >= 0 for every ray a of w;
  (c) -(H0 + sum_w H_w) is positive definite (Sylvester, exact).
Then no nonzero G is simultaneously in C(w1, w2) and in every K_w, so the
pair is incompatible at every admissible state (every admissible marginal
lies in all K_w).  All 21 pairs => >= 7 Bob settings at every state with
marginal in W; outside W no game exists.  Hence no 7x6 game at any state.
Usage: verify_anystate.py results/anystate_certs.jsonl"""
import itertools
import json
import os
import sys
from fractions import Fraction as Fr

import numpy as np

ROOT = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8'
sys.path.insert(0, os.path.join(ROOT, 'search'))
import library_sweep as LS  # noqa: E402


class Q:
    __slots__ = ('a', 'b', 'd')

    def __init__(self, a, b, d):
        self.a = Fr(a); self.b = Fr(b); self.d = d

    def __add__(self, o): return Q(self.a + o.a, self.b + o.b, self.d)
    def __sub__(self, o): return Q(self.a - o.a, self.b - o.b, self.d)
    def __mul__(self, o): return Q(self.a * o.a + self.b * o.b * self.d, self.a * o.b + self.b * o.a, self.d)
    def cj(self): return Q(self.a, -self.b, self.d)
    def zero(self): return self.a == 0 and self.b == 0
    def eq(self, o): return self.a == o.a and self.b == o.b
    def c(self): return complex(float(self.a), float(self.b) * np.sqrt(-self.d))


def fit(c, d):
    z = Q(Fr(c.real).limit_denominator(36), Fr(c.imag / np.sqrt(-d)).limit_denominator(36), d)
    assert abs(z.c() - c) < 1e-12
    return z


def ray(v, d):
    v = np.asarray(v, complex)
    k = next(i for i in range(3) if abs(v[i]) > 1e-9)
    v = v / v[k]
    e = [fit(x, d) for x in v]
    z = np.array([x.c() for x in e])
    assert abs(abs(np.vdot(z / np.linalg.norm(z), v / np.linalg.norm(v))) - 1) < 1e-12
    return e


def dot(x, y, d):
    s = Q(0, 0, d)
    for i in range(3):
        s = s + x[i].cj() * y[i]
    return s


def cross(x, y):
    return [x[1] * y[2] - x[2] * y[1], x[2] * y[0] - x[0] * y[2], x[0] * y[1] - x[1] * y[0]]


def mat(Hs, lib, d):
    H = [[None] * 3 for _ in range(3)]
    for i in range(3):
        for j in range(3):
            p, q = Fr(Hs[i][j][0]), Fr(Hs[i][j][1])
            H[i][j] = Q(p - q / 2, q / 2, d) if lib == 'e57' else Q(p, q, d)
    for i in range(3):
        for j in range(3):
            assert H[j][i].eq(H[i][j].cj()), 'not Hermitian'
    return H


def mm(A, B, d):
    return [[sum((A[i][k] * B[k][j] for k in range(3)), Q(0, 0, d)) for j in range(3)] for i in range(3)]


def re(z):
    assert z.b == 0
    return z.a


def det3(M):
    return (M[0][0] * (M[1][1] * M[2][2] - M[1][2] * M[2][1]) - M[0][1] * (M[1][0] * M[2][2] - M[1][2] * M[2][0])
            + M[0][2] * (M[1][0] * M[2][1] - M[1][1] * M[2][0]))


def psd_on_plane(H, a, d):
    n = dot(a, a, d)
    Qm = [[(n if i == j else Q(0, 0, d)) - a[i] * a[j].cj() for j in range(3)] for i in range(3)]
    M = mm(mm(Qm, H, d), Qm, d)
    if any(re(M[i][i]) < 0 for i in range(3)):
        return False
    if any(re(M[i][i] * M[j][j] - M[i][j] * M[j][i]) < 0 for i, j in itertools.combinations(range(3), 2)):
        return False
    return re(det3(M)) >= 0


def form(H, v, d):
    s = Q(0, 0, d)
    for i in range(3):
        for j in range(3):
            s = s + v[i].cj() * H[i][j] * v[j]
    return s


def main():
    path = sys.argv[1]
    recs = [json.loads(l) for l in open(path) if l.strip()]
    out = {'records': len(recs), 'verified': [], 'failed': [], 'skipped': []}
    cache = {}
    for r in recs:
        lib, idx = r['lib'], r['idx']
        if r.get('err') or not r.get('all_pairs_certified'):
            out['skipped'].append([lib, idx])
            continue
        d = -3 if lib == 'e57' else -1
        if lib not in cache:
            LS.init(lib)
            cache[lib] = (list(LS.RAYS), [list(b) for b in LS.BASES], {})
        RAYS, BASES, ER = cache[lib]

        def ex(i):
            if i not in ER:
                ER[i] = ray(RAYS[i], d)
            return ER[i]
        why = None
        m = len(idx)
        for b in idx:
            for i, j in itertools.combinations(BASES[b], 2):
                if not dot(ex(i), ex(j), d).zero():
                    why = 'basis not orthogonal'
        clique = [tuple(w) for w in r['clique']]
        if len(clique) < 7 or len(set(clique)) != len(clique):
            why = 'clique too small or repeated'

        def valid(w):
            return len(w) == m and all(0 <= o < 3 for o in w)
        if not all(valid(w) for w in clique):
            why = 'bad clique word'
        certs = {frozenset((tuple(p['pair'][0]), tuple(p['pair'][1]))): p.get('certificate') for p in r['pairs']}
        for p in itertools.combinations(clique, 2):
            if why:
                break
            c = certs.get(frozenset(p))
            if not c:
                why = 'missing pair certificate'
                break
            w1, w2 = p
            r1 = [ex(BASES[idx[x]][o]) for x, o in enumerate(w1)]
            r2 = [ex(BASES[idx[x]][o]) for x, o in enumerate(w2)]
            H0 = mat(c['H0'], lib, d)
            for a in r1:
                for b in r2:
                    cr = cross(a, b)
                    if all(t.zero() for t in cr):
                        if not psd_on_plane(H0, a, d):
                            why = 'H0 not PSD on shared plane'
                    else:
                        v = [t.cj() for t in cr]
                        f = form(H0, v, d)
                        if f.b != 0 or f.a < 0:
                            why = 'H0 negative on a common perpendicular'
            Ssum = [[H0[i][j] for j in range(3)] for i in range(3)]
            for w, Hs in c['words']:
                w = tuple(w)
                if not valid(w):
                    why = 'bad word in certificate'
                    break
                H = mat(Hs, lib, d)
                rays = [ex(BASES[idx[x]][o]) for x, o in enumerate(w)]
                for a in rays:
                    if not psd_on_plane(H, a, d):
                        why = 'H_w not PSD on a plane of its word'
                        break
                for i in range(3):
                    for j in range(3):
                        Ssum[i][j] = Ssum[i][j] + H[i][j]
            N = [[Q(0, 0, d) - Ssum[i][j] for j in range(3)] for i in range(3)]
            m1 = re(N[0][0]); m2 = re(N[0][0] * N[1][1] - N[0][1] * N[1][0]); m3 = re(det3(N))
            if not (m1 > 0 and m2 > 0 and m3 > 0):
                why = 'sum not negative definite'
        if why is None:
            out['verified'].append([lib, idx])
        else:
            out['failed'].append([lib, idx, why])
    summ = {'records': out['records'], 'verified': len(out['verified']), 'failed': out['failed'], 'skipped': out['skipped']}
    print(json.dumps(summ, indent=1))
    tag = os.path.splitext(os.path.basename(path))[0]
    json.dump(out, open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'verify_anystate_out_%s.json' % tag), 'w'), indent=1)


if __name__ == '__main__':
    main()
