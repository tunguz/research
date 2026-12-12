#!/usr/bin/env python3
"""Independent exact re-check of the F2 single-word cuts (claim F2-2).

Written from scratch (does not import the track's code).  Differences from the
track's verify_cuts.py:
  * arithmetic in Q(i sqrt3) as pairs of Fractions (x, y) = x + y*s, s = i sqrt3
    (the track uses integer pairs a + b w);
  * configuration rebuilt from its definition (standard basis + columns of
    diag(1,1,zeta^b) F, b = 0..5), not from the round-one data file;
  * PSD-on-plane test via the scaled projector P = |a|^2 I - a a^+ :
    H is PSD on a^perp  <=>  M = P H P is PSD  <=>  all 7 principal minors of M
    are >= 0 (Hermitian matrix), instead of a 2x2 compression in a chosen basis.
Also:
  * checks the ray table of the certificate is a relabelling of the configuration
    (bijection of bases, rays inside each basis);
  * checks distinctness of the cuts (as (word, H) and up to positive scaling);
  * records Tr H for every cut (Tr H >= 0 is necessary if I/3 is in W);
  * extracts the structured cuts and their words.
Usage: indep_check_cuts.py CUTS.json TABLE_CERT.json OUT.json
"""
import json
import sys
from fractions import Fraction as Fr
from itertools import combinations
from math import gcd

# ---------------- Q(i sqrt3): (x, y) = x + y s, s^2 = -3
Z0 = (Fr(0), Fr(0))
Z1 = (Fr(1), Fr(0))


def qa(p, q):
    return (p[0] + q[0], p[1] + q[1])


def qs(p, q):
    return (p[0] - q[0], p[1] - q[1])


def qm(p, q):
    return (p[0] * q[0] - 3 * p[1] * q[1], p[0] * q[1] + p[1] * q[0])


def qc(p):
    return (p[0], -p[1])


def qabs2(p):
    return p[0] * p[0] + 3 * p[1] * p[1]


def from_zw(ab):
    """a + b w with w = (-1 + s)/2"""
    a, b = int(ab[0]), int(ab[1])
    return (Fr(a) - Fr(b, 2), Fr(b, 2))


OMEGA = (Fr(-1, 2), Fr(1, 2))
ZETA = (Fr(1, 2), Fr(1, 2))     # exp(i pi/3) = (1 + s)/2


def qpow(p, k):
    r = Z1
    for _ in range(k):
        r = qm(r, p)
    return r


def zeta_pow(k):
    return qpow(ZETA, k % 6)


def omega_pow(k):
    return qpow(OMEGA, k % 3)


# ---------------- matrices / vectors
def matmul(A, B):
    n, m, p = len(A), len(B), len(B[0])
    return [[ft_sum(qm(A[i][k], B[k][j]) for k in range(m)) for j in range(p)] for i in range(n)]


def ft_sum(it):
    s = Z0
    for x in it:
        s = qa(s, x)
    return s


def dagger(A):
    return [[qc(A[j][i]) for j in range(len(A))] for i in range(len(A[0]))]


def det2(M, i, j):
    return qs(qm(M[i][i], M[j][j]), qm(M[i][j], M[j][i]))


def det3(M):
    a = qm(M[0][0], qs(qm(M[1][1], M[2][2]), qm(M[1][2], M[2][1])))
    b = qm(M[0][1], qs(qm(M[1][0], M[2][2]), qm(M[1][2], M[2][0])))
    c = qm(M[0][2], qs(qm(M[1][0], M[2][1]), qm(M[1][1], M[2][0])))
    return qa(qs(a, b), c)


def is_psd_minors(M):
    """Hermitian 3x3: PSD iff all principal minors >= 0 (they are real)."""
    for i in range(3):
        for j in range(3):
            assert M[i][j] == qc(M[j][i]), 'not Hermitian'
    minors = [M[i][i] for i in range(3)] + [det2(M, i, j) for i, j in combinations(range(3), 2)] + [det3(M)]
    for m in minors:
        assert m[1] == 0, 'minor not real'
    return all(m[0] >= 0 for m in minors), [m[0] for m in minors]


def proj_perp(a):
    """P = |a|^2 I - a a^+ (Hermitian, P a = 0, range a^perp)."""
    n2 = ft_sum(qm(qc(x), x) for x in a)
    return [[qs(n2 if i == j else Z0, qm(a[i], qc(a[j]))) for j in range(3)] for i in range(3)]


def line_key(v):
    k = next(i for i, x in enumerate(v) if x != Z0)
    inv_n = Fr(1) / qabs2(v[k])
    ck = qc(v[k])
    return tuple((qm(x, ck)[0] * inv_n, qm(x, ck)[1] * inv_n) for x in v)


def inner(u, v):
    return ft_sum(qm(qc(x), y) for x, y in zip(u, v))


# ---------------- configuration from the definition
def configuration():
    E = [(Z1, Z0, Z0), (Z0, Z1, Z0), (Z0, Z0, Z1)]
    bases = [E]
    for b in range(6):
        B = []
        for k in range(3):
            # column k of sqrt3 * diag(1,1,zeta^b) F, F_jk = w^(jk)/sqrt3
            B.append((Z1, omega_pow(k), qm(zeta_pow(b), omega_pow(2 * k))))
        bases.append(B)
    for B in bases:
        for u, v in combinations(B, 2):
            assert inner(u, v) == Z0
    return bases


def main():
    cuts_path, table_path, out_path = sys.argv[1:4]
    bases = configuration()
    basis_keys = [frozenset(line_key(a) for a in B) for B in bases]
    # closure under conjugation (so steered vs unsteered labelling gives the same word set)
    conj_keys = [frozenset(line_key(tuple(qc(x) for x in a)) for a in B) for B in bases]
    closed_under_conj = set(conj_keys) == set(basis_keys)
    all_rays = [line_key(a) for B in bases for a in B]
    assert len(set(all_rays)) == 21

    table = json.load(open(table_path))['ray_table']
    assert len(table) == 7 and all(len(B) == 3 for B in table)
    tab = [[tuple(from_zw(z) for z in a) for a in B] for B in table]
    tab_keys = [frozenset(line_key(a) for a in B) for B in tab]
    assert len(set(tab_keys)) == 7, 'table bases not distinct'
    assert set(tab_keys) == set(basis_keys), 'table is not the configuration'
    # which configuration basis each table basis is
    tab_to_cfg = [basis_keys.index(k) for k in tab_keys]

    cuts = json.load(open(cuts_path))['cuts']
    n_ok = 0
    fails = []
    traces = []
    seen_exact = set()
    seen_scaled = set()
    structured = []
    min_minor_info = []
    for ci, c in enumerate(cuts):
        w = c['word']
        assert len(w) == 7 and all(o in (0, 1, 2) for o in w)
        H = [[from_zw(c['H'][i][j]) for j in range(3)] for i in range(3)]
        for i in range(3):
            for j in range(3):
                assert H[i][j] == qc(H[j][i]), 'H not Hermitian'
        # integrality in Z[w]: original pairs are ints (from_zw would fail otherwise)
        ok_all = True
        for x, o in enumerate(w):
            a = tab[x][o]
            P = proj_perp(a)
            M = matmul(matmul(P, H), P)
            ok, minors = is_psd_minors(M)
            if not ok:
                ok_all = False
                fails.append({'cut': ci, 'basis': x, 'ray': o, 'minors': [str(m) for m in minors]})
        n_ok += ok_all
        tr = H[0][0][0] + H[1][1][0] + H[2][2][0]
        traces.append(tr)
        key = (tuple(w), json.dumps(c['H']))
        seen_exact.add(key)
        # scaled key: divide all integer coordinates by their gcd
        flat = [int(t) for row in c['H'] for z in row for t in z]
        g = 0
        for t in flat:
            g = gcd(g, abs(t))
        seen_scaled.add((tuple(w), tuple(t // g for t in flat)))
        d = tuple(H[i][i][0] for i in range(3))
        off = (H[0][2], H[1][2])
        if d in ((-1, 0, 1), (0, -1, 1)) and off == (Z0, Z0) and qabs2(H[0][1]) == 1:
            structured.append({'cut': ci, 'word': w, 'diag': [int(t) for t in d],
                               'H01_zw': c['H'][0][1], 'H01_exact': [str(H[0][1][0]), str(H[0][1][1]) + '*i*sqrt3']})
    res = {
        'configuration_closed_under_conjugation': closed_under_conj,
        'table_basis_to_configuration_basis': tab_to_cfg,
        'cuts_in_file': len(cuts),
        'cuts_psd_on_all_seven_planes': n_ok,
        'failures': fails[:20],
        'n_failures': len(fails),
        'distinct_(word,H)': len(seen_exact),
        'distinct_up_to_positive_scaling': len(seen_scaled),
        'min_trace_H': str(min(traces)),
        'n_trace_zero': sum(1 for t in traces if t == 0),
        'n_trace_negative': sum(1 for t in traces if t < 0),
        'structured_cuts': structured,
    }
    json.dump(res, open(out_path, 'w'), indent=1)
    print(json.dumps({k: v for k, v in res.items() if k != 'structured_cuts'}, indent=1))
    print('structured cuts found:', len(structured))
    for s in structured:
        print(s)


if __name__ == '__main__':
    main()
