#!/usr/bin/env python3
"""Independent EXACT verifier for the pairwise-incompatibility certificates
of clique_lb.py (no code shared with the generator; standard library +
NumPy for reading the float library only).

Claim per record (lib, idx, clique of k words): no Bob POVM excludes two
of the k words at G = I, hence at least k Bob settings are needed.
For each pair (w1, w2) of clique words, with H from the record:
  * rays are rebuilt exactly over Q(sqrt(d)) (d = -3 for e57, -1 for
    gauss2) by an entrywise rational fit of search/library_sweep's floats
    (checked to 1e-12), bases are checked exactly orthogonal;
  * H is Hermitian with tr H < 0;
  * for every a1 in w1, a2 in w2: if a1, a2 are parallel (exact cross
    product zero), Q H Q >= 0 with Q = (a^dag a) I - a a^dag (all principal
    minors >= 0); otherwise v = conj(a1 x a2) satisfies v^dag H v >= 0.
Farkas: an excluding POVM refined to rank one has every element along some
such v or inside such a^perp, and the elements sum to I, so tr H >= 0 would
follow - contradiction.
Usage: verify_cliques.py results/clique7.jsonl [min_k]"""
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
    """a + b*s, s^2 = d < 0, exact rationals."""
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
    s = np.sqrt(-d)
    z = Q(Fr(c.real).limit_denominator(36), Fr(c.imag / s).limit_denominator(36), d)
    assert abs(z.c() - c) < 1e-12, ('fit failed', c)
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


def form(H, v, d):
    s = Q(0, 0, d)
    for i in range(3):
        for j in range(3):
            s = s + v[i].cj() * H[i][j] * v[j]
    return s


def psd3(M):
    def re(z):
        assert z.b == 0
        return z.a
    for i in range(3):
        if re(M[i][i]) < 0:
            return False
    for i, j in itertools.combinations(range(3), 2):
        if re(M[i][i] * M[j][j] - M[i][j] * M[j][i]) < 0:
            return False
    det = (M[0][0] * (M[1][1] * M[2][2] - M[1][2] * M[2][1]) - M[0][1] * (M[1][0] * M[2][2] - M[1][2] * M[2][0])
           + M[0][2] * (M[1][0] * M[2][1] - M[1][1] * M[2][0]))
    return re(det) >= 0


def H_of(Hs, lib, d):
    H = [[None] * 3 for _ in range(3)]
    for i in range(3):
        for j in range(3):
            p, q = Fr(Hs[i][j][0]), Fr(Hs[i][j][1])
            H[i][j] = Q(p - q / 2, q / 2, d) if lib == 'e57' else Q(p, q, d)
    return H


def check_pair(H, r1, r2, d):
    for i in range(3):
        for j in range(3):
            if not H[j][i].eq(H[i][j].cj()):
                return 'H not Hermitian'
    tr = H[0][0] + H[1][1] + H[2][2]
    if tr.b != 0 or not tr.a < 0:
        return 'trace not negative'
    for a in r1:
        for b in r2:
            cr = cross(a, b)
            if all(t.zero() for t in cr):
                n = dot(a, a, d)
                Qm = [[(n if i == j else Q(0, 0, d)) - a[i] * a[j].cj() for j in range(3)] for i in range(3)]
                QH = [[sum((Qm[i][k] * H[k][j] for k in range(3)), Q(0, 0, d)) for j in range(3)] for i in range(3)]
                M = [[sum((QH[i][k] * Qm[k][j] for k in range(3)), Q(0, 0, d)) for j in range(3)] for i in range(3)]
                if not psd3(M):
                    return 'not PSD on shared plane'
            else:
                v = [t.cj() for t in cr]
                assert dot(v, a, d).zero() and dot(v, b, d).zero()
                f = form(H, v, d)
                if f.b != 0 or f.a < 0:
                    return 'negative on a common perpendicular'
    return None


def main():
    path = sys.argv[1]
    min_k = int(sys.argv[2]) if len(sys.argv) > 2 else 7
    recs = [json.loads(l) for l in open(path) if l.strip()]
    out = {'records': len(recs), 'verified': [], 'failed': [], 'skipped': []}
    cache = {}
    for r in recs:
        lib, idx = r['lib'], r['idx']
        if r.get('err') or not r.get('all_pairs_certified') or (r.get('k_exact') or 0) < min_k:
            out['skipped'].append([lib, idx, r.get('k_numeric'), r.get('k_exact')])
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
        for b in idx:
            if len(BASES[b]) != 3:
                why = 'basis size'
            for i, j in itertools.combinations(BASES[b], 2):
                if not dot(ex(i), ex(j), d).zero():
                    why = 'basis not orthogonal'
        clique = [tuple(w) for w in r['clique_numeric']]
        k = len(clique)
        if len(set(clique)) != k:
            why = 'repeated word'
        for w in clique:
            if len(w) != len(idx) or any(not (0 <= o < 3) for o in w):
                why = 'bad word'
        pairs = {}
        for pc in r['pair_certificates']:
            a, b = tuple(pc['pair'][0]), tuple(pc['pair'][1])
            pairs[frozenset((a, b))] = pc['certificate']
        need = [frozenset(p) for p in itertools.combinations(clique, 2)]
        if any(p not in pairs or pairs[p] is None for p in need):
            why = 'missing pair certificate'
        if why is None:
            for p in need:
                w1, w2 = tuple(p)
                r1 = [ex(BASES[idx[x]][o]) for x, o in enumerate(w1)]
                r2 = [ex(BASES[idx[x]][o]) for x, o in enumerate(w2)]
                c = pairs[p]
                H = H_of(c['H'], lib, d)
                if Fr(c['trace']) != (H[0][0] + H[1][1] + H[2][2]).a:
                    why = 'trace mismatch'
                    break
                why = check_pair(H, r1, r2, d)
                if why:
                    break
        if why is None:
            out['verified'].append([lib, idx, k])
        else:
            out['failed'].append([lib, idx, why])
    summ = {'records': out['records'], 'verified': len(out['verified']), 'failed': out['failed'],
            'skipped': len(out['skipped']), 'k_hist': {}}
    for _, _, k in out['verified']:
        summ['k_hist'][k] = summ['k_hist'].get(k, 0) + 1
    print(json.dumps(summ, indent=1))
    tag = os.path.splitext(os.path.basename(path))[0]
    json.dump(out, open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'verify_cliques_out_%s.json' % tag), 'w'), indent=1)


if __name__ == '__main__':
    main()
