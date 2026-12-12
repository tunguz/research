#!/usr/bin/env python3
"""Independent re-verification of the track-C2 "dead word" certificates.

Written from scratch for the adversarial audit of claim C2 (does not reuse the
track's exact_ray / perp_basis / certify code).

What is checked, in exact rational arithmetic:
  * The ray libraries e57 / gauss2 / real2 are rebuilt EXACTLY in Q(sqrt(-d))
    (d = 3 for e57, d = 1 for gauss2/real2), in the same enumeration order as
    search/library_sweep.library(), with exact projective de-duplication; the
    bases are rebuilt with exact orthogonality.  The exact library is compared
    index-by-index with the floating-point library used by the search
    (parallelism to 1e-9; identical basis lists).
  * For every certificate record: H (stored over Q(w) as p + q w for e57, and
    over Q(i) as re + im i otherwise) is converted to the x + y sqrt(-d)
    representation; H is Hermitian; tr H < 0; and for each ray a of the word,
    M = Q H Q with Q = (a^dag a) I - a a^dag (a scaled projector onto a^perp)
    is PSD, tested by ALL principal minors (1x1, 2x2, 3x3) being >= 0
    (valid PSD criterion for Hermitian matrices).  This is a different test
    from the track's (2x2 compression in a cross-product basis).

Usage: verify_c2_exact.py  (paths are fixed below)
"""
import itertools
import json
import os
import sys
from fractions import Fraction as F

import numpy as np

ROOT = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8'
SURV = os.path.join(ROOT, 'attack', 'povm', 'survivors', 'results')
sys.path.insert(0, os.path.join(ROOT, 'search'))


class QF:
    """Arithmetic in Q(sqrt(-d)); element (x, y) means x + y*sqrt(-d)."""

    def __init__(self, d):
        self.d = d
        self.zero = (F(0), F(0))
        self.one = (F(1), F(0))

    def add(self, a, b): return (a[0] + b[0], a[1] + b[1])
    def sub(self, a, b): return (a[0] - b[0], a[1] - b[1])
    def mul(self, a, b): return (a[0] * b[0] - self.d * a[1] * b[1], a[0] * b[1] + a[1] * b[0])
    def conj(self, a): return (a[0], -a[1])
    def is_zero(self, a): return a[0] == 0 and a[1] == 0
    def to_c(self, a): return complex(float(a[0]), float(a[1]) * np.sqrt(self.d))

    def inner(self, u, v):      # u^dag v
        s = self.zero
        for a, b in zip(u, v):
            s = self.add(s, self.mul(self.conj(a), b))
        return s

    def parallel(self, u, v):
        for i in range(3):
            for j in range(i + 1, 3):
                if not self.is_zero(self.sub(self.mul(u[i], v[j]), self.mul(u[j], v[i]))):
                    return False
        return True

    def matmul(self, A, B):
        n, m, p = len(A), len(B), len(B[0])
        C = [[self.zero] * p for _ in range(n)]
        for i in range(n):
            for j in range(p):
                s = self.zero
                for k in range(m):
                    s = self.add(s, self.mul(A[i][k], B[k][j]))
                C[i][j] = s
        return C

    def det2(self, a, b, c, d):
        return self.sub(self.mul(a, d), self.mul(b, c))

    def det3(self, M):
        s = self.zero
        for (i, j, k), sg in (((0, 1, 2), 1), ((1, 2, 0), 1), ((2, 0, 1), 1),
                              ((0, 2, 1), -1), ((2, 1, 0), -1), ((1, 0, 2), -1)):
            t = self.mul(self.mul(M[0][i], M[1][j]), M[2][k])
            s = self.add(s, t) if sg > 0 else self.sub(s, t)
        return s


def lib_values(lib):
    h = F(1, 2)
    if lib == 'e57':
        d = 3
        # e^{2 pi i k/6} = cos(pi k/3) + i sin(pi k/3);  i*sqrt3*y with y = sin/sqrt3
        vals = [(F(0), F(0)), (F(1), F(0)), (h, h), (-h, h), (F(-1), F(0)), (-h, -h), (h, -h)]
    elif lib == 'gauss2':
        d = 1
        raw = [(0, 0), (1, 0), (-1, 0), (0, 1), (0, -1), (1, 1), (1, -1), (-1, 1), (-1, -1)]
        vals = [(F(a), F(b)) for a, b in raw]
    elif lib == 'real2':
        d = 1
        vals = [(F(a), F(0)) for a in (0, 1, -1, 2, -2)]
    else:
        raise ValueError(lib)
    return d, vals


def exact_library(lib):
    d, vals = lib_values(lib)
    K = QF(d)
    rays = []
    for v in itertools.product(vals, repeat=3):
        if all(K.is_zero(c) for c in v):
            continue
        if any(K.parallel(v, r) for r in rays):
            continue
        rays.append(tuple(v))
    n = len(rays)
    orth = [[K.is_zero(K.inner(rays[i], rays[j])) for j in range(n)] for i in range(n)]
    bases = []
    for i in range(n):
        for j in range(i + 1, n):
            if not orth[i][j]:
                continue
            for k in range(j + 1, n):
                if orth[i][k] and orth[j][k]:
                    bases.append((i, j, k))
    return K, rays, bases


def compare_with_float(lib, K, rays, bases):
    import library_sweep as LS
    LS.init(lib)
    assert len(LS.RAYS) == len(rays), (lib, len(LS.RAYS), len(rays))
    worst = 0.0
    for r_e, r_f in zip(rays, LS.RAYS):
        z = np.array([K.to_c(c) for c in r_e])
        z = z / np.linalg.norm(z)
        dev = abs(abs(np.vdot(z, r_f)) - 1)
        worst = max(worst, dev)
        assert dev < 1e-9, (lib, dev)
    assert [tuple(b) for b in LS.BASES] == bases, lib
    return {'lib': lib, 'rays': len(rays), 'bases': len(bases), 'max_parallel_dev': worst}


def parse_H(lib, K, Hs):
    H = [[None] * 3 for _ in range(3)]
    for i in range(3):
        for j in range(3):
            p, q = F(Hs[i][j][0]), F(Hs[i][j][1])
            if lib == 'e57':
                H[i][j] = (p - q / 2, q / 2)      # p + q w = (p - q/2) + (q/2) sqrt(-3)
            else:
                H[i][j] = (p, q)                  # p + q i
    return H


def psd_all_minors(K, M):
    """Hermitian M (exact): PSD iff all principal minors >= 0."""
    for i in range(3):
        if M[i][i][1] != 0 or M[i][i][0] < 0:
            return False, 'diag'
    for i, j in ((0, 1), (0, 2), (1, 2)):
        m = K.det2(M[i][i], M[i][j], M[j][i], M[j][j])
        if m[1] != 0 or m[0] < 0:
            return False, '2x2'
    m = K.det3(M)
    if m[1] != 0 or m[0] < 0:
        return False, '3x3'
    return True, None


def check_record(lib, K, rays, bases, idx, word, Hs, trace_str):
    out = {'ok': False}
    if len(set(idx)) != len(idx) or any(not (0 <= b < len(bases)) for b in idx):
        out['why'] = 'bad idx'; return out
    if len(word) != len(idx) or any(w not in (0, 1, 2) for w in word):
        out['why'] = 'bad word'; return out
    H = parse_H(lib, K, Hs)
    for i in range(3):
        if H[i][i][1] != 0:
            out['why'] = 'diag not real'; return out
        for j in range(3):
            if H[j][i] != K.conj(H[i][j]):
                out['why'] = 'not Hermitian'; return out
    tr = H[0][0][0] + H[1][1][0] + H[2][2][0]
    out['trace'] = str(tr)
    out['trace_matches_record'] = (str(tr) == trace_str)
    if not tr < 0:
        out['why'] = 'trace >= 0'; return out
    I3 = [[K.one if i == j else K.zero for j in range(3)] for i in range(3)]
    for x, b in enumerate(idx):
        a = rays[bases[b][word[x]]]
        na = K.inner(a, a)                     # real positive
        assert na[1] == 0 and na[0] > 0
        Q = [[K.sub(K.mul(na, I3[i][j]), K.mul(a[i], K.conj(a[j]))) for j in range(3)] for i in range(3)]
        # sanity: Q a = 0 and Q Hermitian
        Qa = [K.zero] * 3
        for i in range(3):
            s = K.zero
            for j in range(3):
                s = K.add(s, K.mul(Q[i][j], a[j]))
            Qa[i] = s
        assert all(K.is_zero(c) for c in Qa)
        M = K.matmul(K.matmul(Q, H), Q)
        ok, why = psd_all_minors(K, M)
        if not ok:
            out['why'] = 'compression not PSD at x=%d (%s)' % (x, why); return out
    out['ok'] = True
    return out


def main():
    libs = {}
    report = {'library_checks': [], 'six_basis_e57': None, 'five_basis': None}
    for lib in ('e57', 'gauss2', 'real2'):
        K, rays, bases = exact_library(lib)
        libs[lib] = (K, rays, bases)
        report['library_checks'].append(compare_with_float(lib, K, rays, bases))
        print('library', report['library_checks'][-1], flush=True)

    # ---- six-basis E57 certificates ----
    E = json.load(open(os.path.join(SURV, 'exact_dead_words.json')))
    res6 = []
    K, rays, bases = libs['e57']
    for e in E:
        cw = e['certified_word']
        if cw is None:
            res6.append({'idx': e['idx'], 'ok': False, 'why': 'no certificate'}); continue
        r = check_record('e57', K, rays, bases, e['idx'], cw['word'], cw['certificate']['H'],
                         cw['certificate']['trace'])
        # also check the stored exact rays (Z[w], UNITS representation) match the library
        stored = cw.get('rays')
        if stored is not None:
            match = True
            for x, b in enumerate(e['idx']):
                a = rays[bases[b][cw['word'][x]]]
                sr = tuple((F(t[0]) - F(t[1]) / 2, F(t[1]) / 2) for t in stored[x])
                if not K.parallel(a, sr):
                    match = False
            r['stored_rays_match'] = match
        r['idx'] = e['idx']
        res6.append(r)
    n_ok6 = sum(1 for r in res6 if r['ok'])
    report['six_basis_e57'] = {'records': len(E), 'verified': n_ok6,
                               'all_trace_strings_match': all(r.get('trace_matches_record') for r in res6),
                               'all_stored_rays_match': all(r.get('stored_rays_match', True) for r in res6),
                               'failures': [r for r in res6 if not r['ok']],
                               'all_six_bases': all(len(r['idx']) == 6 for r in res6),
                               'distinct_configs': len(set(tuple(r['idx']) for r in res6))}
    print('six-basis', {k: v for k, v in report['six_basis_e57'].items() if k != 'failures'},
          'failures', len(report['six_basis_e57']['failures']), flush=True)

    # ---- five-basis certificates ----
    recs = [json.loads(l) for l in open(os.path.join(SURV, 'exact_dead5.jsonl')) if l.strip()]
    res5 = []
    from collections import Counter
    for n, rec in enumerate(recs):
        lib = rec['lib']
        K, rays, bases = libs[lib]
        cw = rec['certified_word']
        if cw is None:
            res5.append({'lib': lib, 'idx': rec['idx'], 'ok': False, 'why': 'no certificate'}); continue
        r = check_record(lib, K, rays, bases, rec['idx'], cw['word'], cw['certificate']['H'],
                         cw['certificate']['trace'])
        r['lib'] = lib; r['idx'] = rec['idx']
        res5.append(r)
        if n % 200 == 0:
            print(n, lib, rec['idx'], r['ok'], flush=True)
    report['five_basis'] = {
        'records': len(recs),
        'verified_by_lib': dict(Counter(r['lib'] for r in res5 if r['ok'])),
        'records_by_lib': dict(Counter(r['lib'] for r in res5)),
        'all_trace_strings_match': all(r.get('trace_matches_record') for r in res5),
        'failures': [r for r in res5 if not r['ok']],
        'all_five_bases': all(len(r['idx']) == 5 for r in res5),
        'distinct_configs': len(set((r['lib'], tuple(r['idx'])) for r in res5)),
    }
    print('five-basis', {k: v for k, v in report['five_basis'].items() if k != 'failures'},
          'failures', len(report['five_basis']['failures']), flush=True)
    out = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'verify_c2_exact_result.json')
    json.dump(report, open(out, 'w'), indent=1)
    print('wrote', out)


if __name__ == '__main__':
    main()
