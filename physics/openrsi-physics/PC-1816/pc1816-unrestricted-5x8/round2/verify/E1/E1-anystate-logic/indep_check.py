#!/usr/bin/env python3
"""Independent exact re-check of the E1 any-state claim (skeptic, logic lens).

Written from scratch; does not import verify_e1 / verify_e1_alt.
Differences from both track verifiers:
  * arithmetic in Z[zeta], zeta = exp(i pi/3), basis (1, zeta), zeta^2 = zeta - 1
    (track verifiers use sqrt(-3) resp. omega = exp(2 pi i/3));
  * rays are rebuilt from the round-one E57 library (library_sweep.init('e57'))
    and matched to the certificate's sixth-root exponents;
  * lines are deduplicated by their incidence sets (a line hitting >= 2 independent
    rays is determined by them), not by cross products / normal forms;
  * PSD on a plane a^perp is tested via ALL principal minors of P H P with
    P = |a|^2 I - a a^dag (no 2-vector compression);
  * cliques of the compatibility graph are enumerated independently and the
    minimal heavy ones re-derived.
Usage: python3 indep_check.py   (writes indep_check.json next to this file)
"""
import itertools
import json
import os
import sys
import time
from fractions import Fraction

ROOT = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8'
E1 = os.path.join(ROOT, 'round2/e57/unresolved')
HERE = os.path.dirname(os.path.abspath(__file__))

# ---------- Z[zeta] ----------
Z = (0, 0)
ONE = (1, 0)


def zm(x, y):
    a, b = x
    c, d = y
    return (a * c - b * d, a * d + b * c + b * d)


def za(x, y):
    return (x[0] + y[0], x[1] + y[1])


def zs(x, y):
    return (x[0] - y[0], x[1] - y[1])


def zc(x):
    return (x[0] + x[1], -x[1])


def znorm(x):
    a, b = x
    return a * a + a * b + b * b


def zreal(x):
    """x real <=> zeta-coefficient 0 (Im zeta != 0); returns the integer."""
    assert x[1] == 0, x
    return x[0]


ZETA = [(1, 0), (0, 1), (-1, 1), (-1, 0), (0, -1), (1, -1)]


def from_sqrtm3(p, q):
    # p + q sqrt(-3), sqrt(-3) = 2 zeta - 1
    return (p - q, 2 * q)


def herm_from_cert(h):
    h00, h11, h22, x01, y01, x02, y02, x12, y12 = [int(t) for t in h]
    H = [[None] * 3 for _ in range(3)]
    H[0][0], H[1][1], H[2][2] = (h00, 0), (h11, 0), (h22, 0)
    H[0][1] = from_sqrtm3(x01, y01)
    H[0][2] = from_sqrtm3(x02, y02)
    H[1][2] = from_sqrtm3(x12, y12)
    for i in range(3):
        for j in range(i):
            H[i][j] = zc(H[j][i])
    return H


def dot(u, v):  # u^dag v
    s = Z
    for x, y in zip(u, v):
        s = za(s, zm(zc(x), y))
    return s


def matvec(M, v):
    return [dot([zc(M[i][j]) for j in range(3)], v) for i in range(3)]  # sum_j M_ij v_j


def qform(H, v):
    return zreal(dot(v, matvec(H, v)))


def matmul(A, B):
    return [[_sum(zm(A[i][k], B[k][j]) for k in range(3)) for j in range(3)] for i in range(3)]


def _sum(it):
    s = Z
    for t in it:
        s = za(s, t)
    return s


def det2(M, i, j):
    return zs(zm(M[i][i], M[j][j]), zm(M[i][j], M[j][i]))


def det3(M):
    t1 = zm(M[0][0], zs(zm(M[1][1], M[2][2]), zm(M[1][2], M[2][1])))
    t2 = zm(M[0][1], zs(zm(M[1][0], M[2][2]), zm(M[1][2], M[2][0])))
    t3 = zm(M[0][2], zs(zm(M[1][0], M[2][1]), zm(M[1][1], M[2][0])))
    return za(zs(t1, t2), t3)


def projector_scaled(a):
    """P = |a|^2 I - a a^dag (positive multiple of the projector onto a^perp)."""
    n2 = zreal(dot(a, a))
    return [[zs((n2, 0) if i == j else Z, zm(a[i], zc(a[j]))) for j in range(3)] for i in range(3)]


def psd_on_perp(H, a):
    P = projector_scaled(a)
    M = matmul(matmul(P, H), P)
    for i in range(3):
        if zreal(M[i][i]) < 0:
            return False
    for i, j in itertools.combinations(range(3), 2):
        if zreal(det2(M, i, j)) < 0:
            return False
    d3 = zreal(det3(M))
    assert d3 == 0, 'P H P must be singular (a in kernel)'
    return True


def cross_conj(a, b):
    x = (zs(zm(a[1], b[2]), zm(a[2], b[1])),
         zs(zm(a[2], b[0]), zm(a[0], b[2])),
         zs(zm(a[0], b[1]), zm(a[1], b[0])))
    return tuple(zc(t) for t in x)


def main():
    t0 = time.time()
    report = {}
    # ---- rays from the library, matched to the certificate exponents ----
    sys.path.insert(0, os.path.join(ROOT, 'search'))
    import numpy as np
    import library_sweep as LS
    LS.init('e57')
    idx = [10, 11, 12, 14, 16, 19]
    lib = [np.array(LS.RAYS[i], dtype=complex) for b in idx for i in LS.BASES[b]]
    P435 = json.load(open(os.path.join(E1, 'cert_P435.json')))
    W = json.load(open(os.path.join(E1, 'cert_W.json')))
    for d in (P435, W):
        assert d['bases'] == P435['bases']
    exps = [r for B in P435['bases'] for r in B]
    rays = [tuple(ZETA[k % 6] for k in r) for r in exps]
    z = np.exp(1j * np.pi / 3)
    for s in range(18):
        u = np.array([z ** k for k in exps[s]]) / np.sqrt(3)
        v = lib[s] / np.linalg.norm(lib[s])
        assert abs(abs(np.vdot(u, v)) - 1) < 1e-12, 'ray %d differs from the library' % s
    report['rays_match_library_E57_10_11_12_14_16_19'] = True
    # orthonormality within bases, cross orthogonality count
    for x in range(6):
        for o1, o2 in itertools.combinations(range(3), 2):
            assert dot(rays[3 * x + o1], rays[3 * x + o2]) == Z
    cross = sum(1 for i, j in itertools.combinations(range(18), 2) if i // 3 != j // 3 and dot(rays[i], rays[j]) == Z)
    report['cross_setting_orthogonal_pairs'] = cross
    # ---- lines, dedup by incidence set ----
    lines = {}
    for i, j in itertools.combinations(range(18), 2):
        v = cross_conj(rays[i], rays[j])
        assert any(t != Z for t in v)
        inc = frozenset(s for s in range(18) if dot(v, rays[s]) == Z)
        assert i in inc and j in inc
        if inc not in lines:
            lines[inc] = v
        else:
            # same incidence set => parallel: check cross product vanishes
            w = lines[inc]
            cc = cross_conj(v, w)
            assert all(t == Z for t in cc), 'two non-parallel lines with the same incidence set'
    # sanity: distinct incidence sets give non-parallel vectors
    L = list(lines.items())
    for (i1, v1), (i2, v2) in itertools.combinations(L, 2):
        assert any(t != Z for t in cross_conj(v1, v2))
    from collections import Counter
    def kind(inc):
        bases = sorted(Counter(s // 3 for s in inc).values())
        return '%d incidences, per-basis %s' % (len(inc), bases)
    report['lines'] = len(L)
    report['line_kinds'] = dict(Counter(kind(inc) for inc, _ in L))
    print('lines', len(L), report['line_kinds'], 'cross-orth', cross, flush=True)
    # ---- generators ----
    gens = []  # (kind, data, ray set)
    for inc, v in L:
        gens.append(('L', v, inc))
    for s in range(18):
        gens.append(('P', s, frozenset([s])))
    words = list(itertools.product(range(3), repeat=6))

    def contains(w, s):
        return w[s // 3] == s % 3

    def eligible(T):
        """bitmask of generators eligible for word set T."""
        e = 0
        for g, (k, dat, inc) in enumerate(gens):
            if k == 'L':
                ok = all(any(contains(w, s) for s in inc) for w in T)
            else:
                ok = all(contains(w, dat) for w in T)
            if ok:
                e |= 1 << g
        return e
    # ---- certificates: OK masks ----
    oks = []
    for n, h in enumerate(P435['certs']):
        assert int(h[0]) + int(h[1]) + int(h[2]) < 0
        H = herm_from_cert(h)
        ok = 0
        for g, (k, dat, inc) in enumerate(gens):
            if k == 'L':
                good = qform(H, dat) >= 0
            else:
                good = psd_on_perp(H, rays[dat])
            if good:
                ok |= 1 << g
        oks.append(ok)
        if n % 500 == 0:
            print('cert', n, '%.0fs' % (time.time() - t0), flush=True)
    print('OK masks done %.0fs' % (time.time() - t0), flush=True)
    # ---- Part III: pairs ----
    S = [tuple(w) for w in P435['test_set']]
    wts = [int(x) for x in P435['weights']]
    U = int(P435['U'])
    assert len(set(S)) == len(S) == len(wts)
    n = len(S)
    incomp = set()
    def certified(T):
        e = eligible(T)
        return any((e & ~o) == 0 for o in oks)
    for i, j in P435['incompatible_pairs']:
        assert 0 <= i < j < n
        assert certified([S[i], S[j]]), 'pair %d %d not certified' % (i, j)
        incomp.add((i, j))
    print('pairs certified: %d (%.0fs)' % (len(incomp), time.time() - t0), flush=True)
    adj = {v: set() for v in range(n)}
    for i, j in itertools.combinations(range(n), 2):
        if (i, j) not in incomp:
            adj[i].add(j)
            adj[j].add(i)
    ncompat = sum(len(a) for a in adj.values()) // 2
    # enumerate ALL cliques of the compatibility graph (sparse), increasing order
    maxw = 0
    allcl = 0
    minimal_heavy = []
    def grow(C, cand, wsum):
        nonlocal maxw, allcl
        allcl += 1
        maxw = max(maxw, wsum)
        for v in sorted(cand):
            if C and v < C[-1]:
                continue
            C2 = C + [v]
            w2 = wsum + wts[v]
            if w2 > U and all(w2 - wts[u] <= U for u in C2):
                minimal_heavy.append(tuple(C2))
            grow(C2, cand & adj[v], w2)
    grow([], set(range(n)), 0)
    # every heavy clique contains a minimal heavy one (sanity on the enumeration)
    print('cliques %d, max clique weight %d, minimal heavy %d (%.0fs)' % (allcl, maxw, len(minimal_heavy), time.time() - t0), flush=True)
    sizes = Counter(len(c) for c in minimal_heavy)
    for K in minimal_heavy:
        assert certified([S[i] for i in K]), 'heavy clique %s not certified' % (K,)
    TOTAL = sum(wts)
    report['part_III'] = {'test_words': n, 'total_weight': TOTAL, 'U': U, 'incompatible_pairs_certified': len(incomp),
                          'compatible_pairs': ncompat, 'cliques_enumerated': allcl, 'max_clique_weight': maxw,
                          'minimal_heavy_cliques': len(minimal_heavy), 'minimal_heavy_sizes': dict(sizes),
                          'all_minimal_heavy_certified': True, 'bound': str(Fraction(TOTAL, U)),
                          'min_settings': -(-TOTAL // U)}
    # orbit / weight structure of S
    report['part_III']['weight_hist'] = dict(Counter(wts))
    # ---- Part II ----
    tot = [[Z] * 3 for _ in range(3)]
    rows = []
    for it in W['tight']:
        w = tuple(it['word'])
        H = herm_from_cert(it['H'])
        assert zreal(H[0][0]) + zreal(H[1][1]) + zreal(H[2][2]) == 0
        for x, o in enumerate(w):
            assert psd_on_perp(H, rays[3 * x + o]), 'tight dual not PSD on a plane of %s' % (w,)
        c = Fraction(it['c'])
        assert c > 0 and c.denominator == 1
        ci = int(c)
        tot = [[za(tot[i][j], zm((ci, 0), H[i][j])) for j in range(3)] for i in range(3)]
        # real coordinates: diag, Re/Im of upper entries (Re(a+b zeta) = a + b/2, Im = b sqrt3/2)
        row = [Fraction(zreal(H[i][i])) for i in range(3)]
        for i, j in [(0, 1), (0, 2), (1, 2)]:
            a, b = H[i][j]
            row += [Fraction(a) + Fraction(b, 2), Fraction(b, 2)]   # Im scaled by 1/sqrt3
        rows.append(row)
    assert all(tot[i][j] == Z for i in range(3) for j in range(3)), 'sum c_w H_w != 0'
    # exact rank
    R = [r[:] for r in rows]
    rk = 0
    for col in range(9):
        piv = next((r for r in range(rk, len(R)) if R[r][col] != 0), None)
        if piv is None:
            continue
        R[rk], R[piv] = R[piv], R[rk]
        for r in range(len(R)):
            if r != rk and R[r][col] != 0:
                f = R[r][col] / R[rk][col]
                R[r] = [x - f * y for x, y in zip(R[r], R[rk])]
        rk += 1
    report['part_II'] = {'tight_duals': len(rows), 'distinct_words': len(set(tuple(it['word']) for it in W['tight'])),
                         'all_traceless': True, 'all_psd_on_their_planes': True, 'sum_cH_zero': True, 'rank': rk}
    assert rk == 8
    print('Part II ok: rank', rk, flush=True)
    report['time_s'] = round(time.time() - t0, 1)
    report['verdict'] = 'all independent exact checks passed'
    json.dump(report, open(os.path.join(HERE, 'indep_check.json'), 'w'), indent=1)
    print(json.dumps(report, indent=1))


if __name__ == '__main__':
    main()
