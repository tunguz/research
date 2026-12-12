#!/usr/bin/env python3
"""Independent exact re-check of claim F2-1 (written from scratch; reads only the
certificate JSON of the track, none of its code).

Arithmetic: elements of Z[w] (w = exp(2 pi i/3)) are stored in the half-integer
basis  x = (p + q*sqrt(-3))/2  with p = q (mod 2)  -- a different representation
from the track's  a + b*w.  Conversion: a + b*w -> (2a - b, b).

Checks performed (all exact integer arithmetic):
 C0  configuration rebuilt from its definition: standard basis + columns of
     diag(1,1,zeta^b) F (b = 0..5), steered rays a = conj(u).  Bases orthogonal,
     21 distinct rays; certificate ray table = same 7 bases.
 C1  special lines = all distinct common perpendiculars of pairs of distinct rays
     (dedup by vanishing cross product, not by normalisation); incidence sets.
 C2  every cut H: Hermitian, and P H P PSD for every ray a of its word, where
     P = |a|^2 I - a a^+ (scaled projector onto a^perp); PSD tested by ALL
     principal minors of the 3x3 matrix P H P (det must be exactly 0).
 C3  every separator: K' Hermitian, Tr K' < 0, (Tr K')^2 > r^2 ||K' - Tr(K')I/3||^2,
     Q, S > 0, c_i >= 0 integers, valid cut indices; K = Q K' - S sum c_i H_i.
 C4  masks of K: line v with v^+ K v >= 0; plane a^perp with P K P PSD (principal minors).
 C5  max weight of a weighted-word set T whose eligible generator set E(T) is not
     contained in any mask: depth-first branch and bound (words by decreasing
     weight), separation test via per-generator separator bitsets.
Usage: indep_check.py CERT.json [--r2num N --r2den D] [--drop-cuts] [--drop-sep K] [--bob B] [--out JSON]
"""
import argparse
import itertools
import json
import sys
import time
from fractions import Fraction as Fr


# ---------------------------------------------------------------- arithmetic
def e_add(x, y):
    return (x[0] + y[0], x[1] + y[1])


def e_sub(x, y):
    return (x[0] - y[0], x[1] - y[1])


def e_neg(x):
    return (-x[0], -x[1])


def e_mul(x, y):
    p = x[0] * y[0] - 3 * x[1] * y[1]
    q = x[0] * y[1] + x[1] * y[0]
    if p & 1 or q & 1:
        raise ValueError('non-integral product')
    return (p >> 1, q >> 1)


def e_conj(x):
    return (x[0], -x[1])


def e_norm4(x):          # 4 |x|^2
    return x[0] * x[0] + 3 * x[1] * x[1]


def e_int(n):
    return (2 * n, 0)


def e_check(x):
    assert (x[0] - x[1]) % 2 == 0, 'not an algebraic integer of Z[w]'
    return x


def from_ab(ab):
    a, b = int(ab[0]), int(ab[1])
    return (2 * a - b, b)


Z0 = (0, 0)
ONE = (2, 0)
OMEGA = (-1, 1)          # (-1 + sqrt(-3))/2
ZETA = (1, 1)            # (1 + sqrt(-3))/2 = exp(i pi/3)


def e_pow(x, k):
    r = ONE
    for _ in range(k):
        r = e_mul(r, x)
    return r


def herm_inner(u, v):    # sum conj(u_i) v_i
    s = Z0
    for a, b in zip(u, v):
        s = e_add(s, e_mul(e_conj(a), b))
    return s


def bil_cross(a, b):
    return (e_sub(e_mul(a[1], b[2]), e_mul(a[2], b[1])),
            e_sub(e_mul(a[2], b[0]), e_mul(a[0], b[2])),
            e_sub(e_mul(a[0], b[1]), e_mul(a[1], b[0])))


def parallel(u, v):
    return all(c == Z0 for c in bil_cross(u, v))


def matmul(A, B):
    return [[_dot3(A[i], [B[k][j] for k in range(3)]) for j in range(3)] for i in range(3)]


def _dot3(r, c):
    s = Z0
    for a, b in zip(r, c):
        s = e_add(s, e_mul(a, b))
    return s


def hform(K, v):         # v^+ K v
    s = Z0
    for i in range(3):
        if v[i] == Z0:
            continue
        t = Z0
        for j in range(3):
            if v[j] != Z0:
                t = e_add(t, e_mul(K[i][j], v[j]))
        s = e_add(s, e_mul(e_conj(v[i]), t))
    return s


def is_hermitian(K):
    return all(K[j][i] == e_conj(K[i][j]) for i in range(3) for j in range(3))


def psd_principal_minors(M):
    """M Hermitian 3x3 over Z[w]; returns True iff all principal minors >= 0.
    Requires det M == 0 exactly (M = P K P has the kernel vector a)."""
    for i in range(3):
        assert M[i][i][1] == 0
        if M[i][i][0] < 0:
            return False
    for i, j in ((0, 1), (0, 2), (1, 2)):
        # (p_i/2)(p_j/2) - |M_ij|^2 >= 0  <=>  p_i p_j - norm4(M_ij) >= 0
        if M[i][i][0] * M[j][j][0] - e_norm4(M[i][j]) < 0:
            return False
    return True


def det3(M):
    a = e_mul(M[0][0], e_sub(e_mul(M[1][1], M[2][2]), e_mul(M[1][2], M[2][1])))
    b = e_mul(M[0][1], e_sub(e_mul(M[1][0], M[2][2]), e_mul(M[1][2], M[2][0])))
    c = e_mul(M[0][2], e_sub(e_mul(M[1][0], M[2][1]), e_mul(M[1][1], M[2][0])))
    return e_add(e_sub(a, b), c)


# ---------------------------------------------------------------- configuration
def build_configuration():
    std = [tuple(ONE if i == j else Z0 for i in range(3)) for j in range(3)]
    bases = [std]
    for b in range(6):
        zb = e_pow(ZETA, b)
        B = []
        for k in range(3):
            u = (ONE, e_pow(OMEGA, k), e_mul(zb, e_pow(OMEGA, (2 * k) % 3)))
            B.append(tuple(e_conj(x) for x in u))       # steered ray a = conj(u)
        bases.append(B)
    for B in bases:
        for a, b in itertools.combinations(B, 2):
            assert herm_inner(a, b) == Z0
    rays = [a for B in bases for a in B]
    for a, b in itertools.combinations(rays, 2):
        assert not parallel(a, b)
    basis_of = [x for x, B in enumerate(bases) for _ in B]
    return bases, rays, basis_of


def special_lines(rays):
    lines = []
    for i, j in itertools.combinations(range(len(rays)), 2):
        v = tuple(e_conj(c) for c in bil_cross(rays[i], rays[j]))
        assert any(c != Z0 for c in v)
        assert herm_inner(v, rays[i]) == Z0 and herm_inner(v, rays[j]) == Z0
        if not any(parallel(v, w) for w in lines):
            lines.append(v)
    inc = [frozenset(s for s, a in enumerate(rays) if herm_inner(v, a) == Z0) for v in lines]
    return lines, inc


def projector(a):
    n = herm_inner(a, a)
    assert n[1] == 0
    return [[e_sub(n if i == j else Z0, e_mul(a[i], e_conj(a[j]))) for j in range(3)] for i in range(3)]


def psd_on_plane(K, P):
    M = matmul(matmul(P, K), P)
    assert det3(M) == Z0
    return psd_principal_minors(M)


def read_matrix(M):
    K = [[e_check(from_ab(M[i][j])) for j in range(3)] for i in range(3)]
    assert is_hermitian(K), 'not Hermitian'
    return K


# ---------------------------------------------------------------- main
def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('cert')
    ap.add_argument('--r2num', type=int)
    ap.add_argument('--r2den', type=int)
    ap.add_argument('--drop-cuts', action='store_true')
    ap.add_argument('--drop-sep', type=int, default=0)
    ap.add_argument('--bob', type=int, default=6)
    ap.add_argument('--out')
    args = ap.parse_args()
    t0 = time.time()
    cert = json.load(open(args.cert))
    r2 = Fr(cert['radius_squared'][0], cert['radius_squared'][1])
    if args.r2num:
        r2 = Fr(args.r2num, args.r2den)
    report = {'cert': args.cert, 'radius_squared': str(r2)}

    # C0 / C1
    bases, rays, basis_of = build_configuration()
    lines, inc = special_lines(rays)
    report['rays'] = len(rays)
    report['special_lines'] = len(lines)
    report['line_incidence_hist'] = {str(k): sum(1 for I in inc if len(I) == k) for k in sorted({len(I) for I in inc})}
    # rays that are themselves special lines (perpendicular of two rays of one basis)
    report['rays_among_lines'] = sum(1 for a in rays if any(parallel(a, v) for v in lines))
    planes = [projector(a) for a in rays]
    nl, nr = len(lines), len(rays)
    ng = nl + nr

    def ray_id(v):
        ids = [s for s, a in enumerate(rays) if parallel(a, v)]
        assert len(ids) == 1, 'vector is not a ray of the configuration'
        return ids[0]

    tab = [[ray_id(tuple(e_check(from_ab(z)) for z in r)) for r in B] for B in cert['ray_table']]
    assert all(len({basis_of[s] for s in B}) == 1 for B in tab)
    assert all(len(set(B)) == 3 for B in tab)
    assert sorted(basis_of[B[0]] for B in tab) == list(range(7))

    def word_ray_ids(wspec):
        assert len(wspec) == 7
        ids = [tab[x][int(o)] for x, o in enumerate(wspec)]
        assert sorted(basis_of[s] for s in ids) == list(range(7))
        return ids

    # C2 cuts
    cuts = []
    bad_cuts = 0
    for c in cert.get('cuts', []):
        H = read_matrix(c['H'])
        ok = all(psd_on_plane(H, planes[s]) for s in word_ray_ids(c['word']))
        if not ok:
            bad_cuts += 1
        cuts.append(H)
    report['cuts'] = len(cuts)
    report['invalid_cuts'] = bad_cuts
    assert bad_cuts == 0, 'invalid cut'
    report['t_cuts'] = round(time.time() - t0, 1)

    # C3 / C4 separators
    seps = cert['separators']
    if args.drop_sep:
        seps = [s for i, s in enumerate(seps) if i % args.drop_sep]
    masks = []
    margin_fail = 0
    min_slack = None
    for s in seps:
        if isinstance(s, list):          # ball-only certificate: plain separator matrix
            s = {'Kp': s, 'Q': 1, 'S': 1, 'c': []}
        Kp = read_matrix(s['Kp'])
        tr = Fr(sum(Kp[i][i][0] for i in range(3)), 2)
        fro2 = Fr(sum(e_norm4(Kp[i][j]) for i in range(3) for j in range(3)), 4)
        k0sq = fro2 - tr * tr / 3
        if not (tr < 0 and tr * tr > r2 * k0sq):
            margin_fail += 1
            continue
        # relative slack of the Cauchy-Schwarz margin: |Tr K'| / (r ||K'_0||)
        sl = float(tr * tr / (r2 * k0sq)) if k0sq > 0 else float('inf')
        min_slack = sl if min_slack is None else min(min_slack, sl)
        Q, S = int(s['Q']), int(s['S'])
        assert Q > 0 and S > 0
        K = [[e_mul(e_int(Q), Kp[i][j]) for j in range(3)] for i in range(3)]
        if not args.drop_cuts:
            for idx, cc in s['c']:
                idx, cc = int(idx), int(cc)
                assert 0 <= idx < len(cuts) and cc >= 0
                H = cuts[idx]
                f = e_int(S * cc)
                K = [[e_sub(K[i][j], e_mul(f, H[i][j])) for j in range(3)] for i in range(3)]
        assert is_hermitian(K)
        m = 0
        for l, v in enumerate(lines):
            q = hform(K, v)
            assert q[1] == 0
            if q[0] >= 0:
                m |= 1 << l
        for p in range(nr):
            if psd_on_plane(K, planes[p]):
                m |= 1 << (nl + p)
        masks.append(m)
    report['separators_used'] = len(seps)
    report['margin_failures'] = margin_fail
    report['min_margin_ratio_tr2_over_r2k0sq'] = min_slack
    report['t_masks'] = round(time.time() - t0, 1)
    if margin_fail:
        report['verdict'] = 'FAIL (margin)'
        print(json.dumps(report, indent=1))
        if args.out:
            json.dump(report, open(args.out, 'w'), indent=1)
        sys.exit(1)

    # C5 enumeration
    def elig(ids):
        S = set(ids)
        e = 0
        for l in range(nl):
            if inc[l] & S:
                e |= 1 << l
        for s_ in S:
            e |= 1 << (nl + s_)
        return e

    W = []
    seen = set()
    for wspec, wt in cert['weighted_words']:
        wt = int(wt)
        assert wt > 0
        key = tuple(int(o) for o in wspec)
        assert key not in seen
        seen.add(key)
        W.append((wt, elig(word_ray_ids(wspec))))
    total = sum(wt for wt, _ in W)
    report['weighted_words'] = len(W)
    report['total_weight'] = total
    # per-generator separator bitsets: N[g] = {K : g not in mask K}
    nsep = len(masks)
    ALL = (1 << nsep) - 1
    N = [0] * ng
    for k, m in enumerate(masks):
        for g in range(ng):
            if not (m >> g) & 1:
                N[g] |= 1 << k

    def unseparated(E):
        acc = 0
        g = 0
        while E:
            if E & 1:
                acc |= N[g]
                if acc == ALL:
                    return True
            E >>= 1
            g += 1
        return acc == ALL

    full = (1 << ng) - 1
    if not unseparated(full):
        report['note'] = 'empty set separated: some mask is everything'
    order = sorted(range(len(W)), key=lambda i: -W[i][0])
    wts = [W[i][0] for i in order]
    els = [W[i][1] for i in order]
    suffix = [0] * (len(W) + 1)
    for i in range(len(W) - 1, -1, -1):
        suffix[i] = suffix[i + 1] + wts[i]
    best = [0, []]
    nodes = [0]
    sys.setrecursionlimit(10000)

    def dfs(start, E, val, chosen):
        nodes[0] += 1
        if val > best[0]:
            best[0] = val
            best[1] = list(chosen)
        for i in range(start, len(W)):
            if val + suffix[i] <= best[0]:
                return
            E2 = E & els[i]
            if unseparated(E2):
                chosen.append(order[i])
                dfs(i + 1, E2, val + wts[i], chosen)
                chosen.pop()

    dfs(0, full, 0, [])
    cap = best[0]
    report['cap'] = cap
    report['argmax_words'] = [cert['weighted_words'][i][0] for i in sorted(best[1])]
    report['bnb_nodes'] = nodes[0]
    report['bob'] = args.bob
    report['bob_times_cap'] = args.bob * cap
    report['verdict'] = 'OK' if args.bob * cap < total else 'FAIL'
    report['t_total'] = round(time.time() - t0, 1)
    print(json.dumps(report, indent=1))
    if args.out:
        json.dump(report, open(args.out, 'w'), indent=1)
    sys.exit(0 if report['verdict'] == 'OK' else 1)


if __name__ == '__main__':
    main()
