#!/usr/bin/env python3
"""Independent exact re-check of claim C4 (complex S5 W-emptiness certificates).

Written from scratch (no import of the track-C3 code).  Differences from
verify_wcerts_complex.py:
  * field arithmetic in the basis (1, s), s^2 = -d  (d = 1: Q(i); d = 3: Q(sqrt-3),
    omega = (-1 + s)/2), instead of the basis (1, tau);
  * the Alice configuration is rebuilt EXACTLY from the seed files
    (data/seeds_eis21.json, data/seeds_gauss26.json): each float column v of a
    seed with norm parameter k gives the ring vector r = k * conj(v[i0]) * v,
    rounded to Z[tau]^3 (residual logged); then the S5 configuration
    {std} u {diag(1,s,t) O} is formed, duplicate bases removed exactly, and
    compared (both directions, as sets of rays) with the certificate's ring
    bases.  The track's verifier only checks ring rays -> configuration rays.
  * PSD-on-plane is tested via P H P with P = |a|^2 I - a a^dag (all principal
    minors >= 0), not via a cross-product plane basis;
  * -(sum H) positive definite via leading minors and a numerical eigen check.
Also: seed-class distinctness via an exact class invariant, degenerate
(coinciding-copy) cases, real-equivalence of the seeds.
"""
import itertools
import json
import os
import sys
from fractions import Fraction as Fr

import numpy as np

FAM = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/attack/povm/families'
OUT = os.path.dirname(os.path.abspath(__file__))


class K:
    """a + b*s, s^2 = -d."""
    __slots__ = ('a', 'b', 'd')

    def __init__(self, a, b=0, d=1):
        self.a, self.b, self.d = Fr(a), Fr(b), d

    def __add__(self, o):
        return K(self.a + o.a, self.b + o.b, self.d)

    def __sub__(self, o):
        return K(self.a - o.a, self.b - o.b, self.d)

    def __mul__(self, o):
        assert self.d == o.d
        return K(self.a * o.a - self.d * self.b * o.b, self.a * o.b + self.b * o.a, self.d)

    def __neg__(self):
        return K(-self.a, -self.b, self.d)

    def conj(self):
        return K(self.a, -self.b, self.d)

    def z(self):
        return self.a == 0 and self.b == 0

    def __eq__(self, o):
        return self.a == o.a and self.b == o.b

    def __hash__(self):
        return hash((self.a, self.b))

    def c(self):
        return complex(float(self.a), float(self.b) * self.d ** 0.5)

    def key(self):
        # exact cross-field comparable key of the complex number a + b sqrt(-d)
        return (self.a, (1 if self.b > 0 else -1 if self.b < 0 else 0), self.b * self.b * self.d)


def from_pq(p, q, d):
    """certificate convention: p + q*tau, tau = i (d=1) or omega (d=3)."""
    p, q = Fr(p), Fr(q)
    if d == 1:
        return K(p, q, 1)
    return K(p - q / 2, q / 2, 3)


def ring_round(zc, d):
    if d == 1:
        x, y = round(zc.real), round(zc.imag)
        return K(x, y, 1)
    y = round(2 * zc.imag / 3 ** 0.5)
    x = round(zc.real + y / 2)
    return K(Fr(x) - Fr(y, 2), Fr(y, 2), 3)


def hdot(u, v):
    s = K(0, 0, u[0].d)
    for x, y in zip(u, v):
        s = s + x.conj() * y
    return s


def parallel(u, v):
    for i in range(3):
        for j in range(i + 1, 3):
            if not (u[i] * v[j] - u[j] * v[i]).z():
                return False
    return True


def same_basis(B1, B2):
    return all(any(parallel(u, v) for v in B2) for u in B1) and all(any(parallel(u, v) for v in B1) for u in B2)


def matmul(A, B):
    d = A[0][0].d
    return [[sum((A[i][k] * B[k][j] for k in range(3)), K(0, 0, d)) for j in range(3)] for i in range(3)]


def det2(M, i, j):
    return M[i][i] * M[j][j] - M[i][j] * M[j][i]


def det3(M):
    return (M[0][0] * (M[1][1] * M[2][2] - M[1][2] * M[2][1]) - M[0][1] * (M[1][0] * M[2][2] - M[1][2] * M[2][0])
            + M[0][2] * (M[1][0] * M[2][1] - M[1][1] * M[2][0]))


def realval(x):
    assert x.b == 0
    return x.a


def psd3_allminors(M):
    # Hermitian assumed; PSD iff all principal minors >= 0
    vals = [M[i][i] for i in range(3)] + [det2(M, i, j) for i, j in ((0, 1), (0, 2), (1, 2))] + [det3(M)]
    return all(realval(v) >= 0 for v in vals)


def seed_ring_matrix(seed, d):
    U = np.array([[complex(*z) for z in row] for row in seed['matrix']])
    k = seed['k']
    cols = []
    maxres = 0.0
    for j in range(3):
        v = U[:, j] / np.linalg.norm(U[:, j])
        i0 = int(np.argmax(np.abs(v) > 1e-9))
        r = k * np.conj(v[i0]) * v
        rr = [ring_round(z, d) for z in r]
        maxres = max(maxres, max(abs(x.c() - z) for x, z in zip(rr, r)))
        cols.append(rr)
    return cols, maxres


def main():
    certs = json.load(open(os.path.join(FAM, 'data', 'wcert_complex.json')))
    seeds = {'eis': json.load(open(os.path.join(FAM, 'data', 'seeds_eis21.json'))),
             'gauss': json.load(open(os.path.join(FAM, 'data', 'seeds_gauss26.json')))}
    report = {'per_cert': {}, 'problems': []}
    n_ok = 0
    maxres_all = 0.0
    class_keys = {}
    for name in sorted(certs):
        c = certs[name]
        rec = {}
        if not c.get('ok'):
            report['problems'].append((name, 'not ok'))
            continue
        fam = 'eis' if name.startswith('eis') else 'gauss'
        d = 3 if fam == 'eis' else 1
        assert (c['field'] == 'Q(omega)') == (fam == 'eis'), name
        head, var = name.split(':')
        assert var == 'S5'
        kk, si = head[len(fam):].split('_')
        seed = seeds[fam][int(si)]
        assert seed['k'] == int(kk) and seed['family'] == fam, name
        # --- exact seed and exact S5 configuration
        O, res = seed_ring_matrix(seed, d)
        maxres_all = max(maxres_all, res)
        assert res < 1e-6, (name, res)
        for i in range(3):
            assert not hdot(O[i], O[i]).z()
            for j in range(i + 1, 3):
                assert hdot(O[i], O[j]).z(), (name, 'seed not orthogonal')
        one, zero = K(1, 0, d), K(0, 0, d)
        std = [[one if i == j else zero for i in range(3)] for j in range(3)]
        bases = [std]
        for s, t in ((1, 1), (1, -1), (-1, 1), (-1, -1)):
            dg = [one, K(s, 0, d), K(t, 0, d)]
            bases.append([[dg[i] * col[i] for i in range(3)] for col in O])
        distinct = []
        for B in bases:
            if not any(same_basis(B, D) for D in distinct):
                distinct.append(B)
        rec['m_exact'] = len(distinct)
        # --- certificate bases vs exact configuration (both directions)
        rb = [[[from_pq(p, q, d) for p, q in v] for v in B] for B in c['ring_bases']]
        for B in rb:
            assert len(B) == 3
            for i in range(3):
                assert not hdot(B[i], B[i]).z()
                for j in range(i + 1, 3):
                    assert hdot(B[i], B[j]).z(), (name, 'cert basis not orthogonal')
        cert_in_cfg = all(any(same_basis(B, D) for D in distinct) for B in rb)
        cfg_in_cert = all(any(same_basis(D, B) for B in rb) for D in distinct)
        rec['cert_bases_subset_of_cfg'] = cert_in_cfg
        rec['cfg_bases_subset_of_cert'] = cfg_in_cert
        rec['n_cert_bases'] = len(rb)
        if not (cert_in_cfg and cfg_in_cert and len(rb) == len(distinct)):
            report['problems'].append((name, 'basis mismatch', len(rb), len(distinct), cert_in_cfg, cfg_in_cert))
        # common ray to all bases? (degenerate block seeds)
        common = [v for v in distinct[0] if all(any(parallel(v, u) for u in D) for D in distinct)]
        rec['rays_common_to_all_bases'] = len(common)
        # --- certificate check (independent method)
        Hs = [[[from_pq(p, q, d) for p, q in row] for row in H] for H in c['H']]
        assert len(Hs) == len(c['words']) and len(Hs) >= 1
        S = [[K(0, 0, d) for _ in range(3)] for _ in range(3)]
        minev_plane = float('inf')
        for H, w in zip(Hs, c['words']):
            assert len(w) == len(rb) and all(o in (0, 1, 2) for o in w), (name, w)
            for i in range(3):
                for j in range(3):
                    assert H[i][j] == H[j][i].conj(), (name, 'H not Hermitian')
                    S[i][j] = S[i][j] - H[i][j]
            for x, o in enumerate(w):
                a = rb[x][o]
                na = hdot(a, a)
                P = [[(na if i == j else K(0, 0, d)) - a[i] * a[j].conj() for j in range(3)] for i in range(3)]
                M = matmul(matmul(P, H), P)
                for i in range(3):
                    for j in range(3):
                        assert M[i][j] == M[j][i].conj()
                ok = psd3_allminors(M)
                if not ok:
                    report['problems'].append((name, 'plane PSD fails', w, x))
                Mc = np.array([[M[i][j].c() for j in range(3)] for i in range(3)]) / float(realval(na)) ** 2
                ev = np.linalg.eigvalsh((Mc + Mc.conj().T) / 2)
                minev_plane = min(minev_plane, sorted(ev)[1])   # one eigenvalue is 0 (direction a)
        lm = [realval(S[0][0]), realval(det2(S, 0, 1)), realval(det3(S))]
        pd = all(x > 0 for x in lm)
        Sc = np.array([[S[i][j].c() for j in range(3)] for i in range(3)])
        rec['minev_negsumH'] = float(min(np.linalg.eigvalsh(Sc)))
        rec['min_plane_ev_numeric'] = float(minev_plane)
        rec['n_words'] = len(Hs)
        if not pd:
            report['problems'].append((name, '-sum H not PD', [str(x) for x in lm]))
        # --- exact class invariant of the seed (|U|^2 and Bargmann invariants, perms x conj)
        N = [realval(hdot(col, col)) for col in O]
        Uabs2 = [[realval(O[j][i].conj() * O[j][i]) / N[j] for j in range(3)] for i in range(3)]
        best = None
        for cj in (False, True):
            for p in itertools.permutations(range(3)):
                for q in itertools.permutations(range(3)):
                    def V(i, j):
                        z = O[q[j]][p[i]]
                        return z.conj() if cj else z
                    A = tuple(Uabs2[p[i]][q[j]] for i in range(3) for j in range(3))
                    Bs = []
                    for i, j in itertools.combinations(range(3), 2):
                        for k2, l in itertools.combinations(range(3), 2):
                            b = V(i, k2) * V(j, l) * V(i, l).conj() * V(j, k2).conj()
                            den = N[q[k2]] * N[q[l]]
                            Bs.append((b.a / den, (1 if b.b > 0 else -1 if b.b < 0 else 0), (b.b / den) ** 2 * d))
                    key = (A, tuple(Bs))
                    if best is None or key < best:
                        best = key
        class_keys[name] = best
        # real-equivalence (all Bargmann invariants real => equivalent to real for full support)
        rec['all_bargmann_real'] = all(t[1] == 0 for t in best[1])
        rec['seed_has_zero_entry'] = any(x == 0 for x in best[0])
        report['per_cert'][name] = rec
        if not [p for p in report['problems'] if p[0] == name]:
            n_ok += 1
    # duplicates among classes
    inv = {}
    for nm, kk in class_keys.items():
        inv.setdefault(kk, []).append(nm)
    dups = [v for v in inv.values() if len(v) > 1]
    report['n_verified_independently'] = n_ok
    report['n_certs'] = len(certs)
    report['max_seed_rounding_residual'] = maxres_all
    report['duplicate_seed_classes'] = dups
    from collections import Counter
    report['m_exact_hist'] = {str(k): v for k, v in Counter((nm[:3], r['m_exact']) for nm, r in report['per_cert'].items()).items()}
    report['common_ray_hist'] = {str(k): v for k, v in Counter((r['m_exact'], r['rays_common_to_all_bases']) for r in report['per_cert'].values()).items()}
    report['all_bargmann_real'] = sorted(nm for nm, r in report['per_cert'].items() if r['all_bargmann_real'])
    report['min_minev_negsumH'] = min(r['minev_negsumH'] for r in report['per_cert'].values())
    report['min_plane_ev'] = min(r['min_plane_ev_numeric'] for r in report['per_cert'].values())
    json.dump(report, open(os.path.join(OUT, 'indep_verify_c4.json'), 'w'), indent=1, default=str)
    print('independently verified:', n_ok, 'of', len(certs))
    print('problems:', report['problems'][:20])
    print('max seed rounding residual', maxres_all)
    print('duplicate seed classes', dups)
    print('m_exact hist', report['m_exact_hist'])
    print('common ray hist (m, #rays common to all bases)', report['common_ray_hist'])
    print('seeds with all Bargmann invariants real:', report['all_bargmann_real'])
    print('min eig of -sum H', report['min_minev_negsumH'], ' min plane eig (numeric)', report['min_plane_ev'])


if __name__ == '__main__':
    main()
