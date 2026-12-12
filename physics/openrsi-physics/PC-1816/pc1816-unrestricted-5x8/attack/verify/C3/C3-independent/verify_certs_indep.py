#!/usr/bin/env python3
"""Independent exact re-check (standard library only, Fractions) of the track-C3
W-emptiness certificates data/wcert_cfg_real_S5_W.json.

Independent choices vs. the track's verify_wcerts.py:
  * configuration rebuilt here from the seed integer matrix M = n*O as
    {e1,e2,e3} + columns of D*M, D in {diag(1,s,t)}; bases compared as sets of
    primitive rays; the track's 'int_bases' are used ONLY to decode the outcome
    indices of the words, after checking they are exactly these bases;
  * plane-PSD test via the integer scaled projector P = |a|^2 I - a a^T:
    C = P H P must be PSD, tested by ALL principal minors >= 0 (not via a
    2x2 compression in a cross-product basis);
  * -(sum H) positive definite tested by exact LDL^T pivots > 0 (not leading
    minors), plus a floating-point eigenvalue margin for information;
  * denominators checked exactly n (gcd(n, entries) = 1) and 5 <= n <= 119.
Also checks: sum of O(3) orbit sizes per n equals 48*psi(n) (Dedekind psi),
the known number of rational orthogonal 3x3 matrices of denominator n,
using enum_classes_result.json.
"""
import json
import os
import re
import sys
from fractions import Fraction
from itertools import product, combinations
from math import gcd

FAM = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/attack/povm/families/data/'
HERE = os.path.dirname(os.path.abspath(__file__))


def prim_ray(v):
    g = 0
    for x in v:
        g = gcd(g, abs(x))
    assert g > 0
    v = [x // g for x in v]
    for x in v:
        if x:
            if x < 0:
                v = [-y for y in v]
            break
    return tuple(v)


def my_config(M):
    """Return list of distinct bases (frozenset of primitive rays) and ray lists."""
    bases = [[(1, 0, 0), (0, 1, 0), (0, 0, 1)]]
    for s, t in product((1, -1), repeat=2):
        D = (1, s, t)
        bases.append([tuple(D[i] * M[i][j] for i in range(3)) for j in range(3)])
    out = []
    for B in bases:
        fs = frozenset(prim_ray(v) for v in B)
        assert len(fs) == 3
        if fs not in out:
            out.append(fs)
    return out


def matmul(A, B):
    return [[sum(A[i][k] * B[k][j] for k in range(3)) for j in range(3)] for i in range(3)]


def det(M, rows, cols):
    k = len(rows)
    if k == 1:
        return M[rows[0]][cols[0]]
    if k == 2:
        return M[rows[0]][cols[0]] * M[rows[1]][cols[1]] - M[rows[0]][cols[1]] * M[rows[1]][cols[0]]
    a = M
    return (a[0][0] * (a[1][1] * a[2][2] - a[1][2] * a[2][1])
            - a[0][1] * (a[1][0] * a[2][2] - a[1][2] * a[2][0])
            + a[0][2] * (a[1][0] * a[2][1] - a[1][1] * a[2][0]))


def psd_all_minors(C):
    for k in (1, 2, 3):
        for S in combinations(range(3), k):
            if det(C, list(S), list(S)) < 0:
                return False
    return True


def posdef_ldl(S):
    A = [row[:] for row in S]
    for k in range(3):
        p = A[k][k]
        if p <= 0:
            return False
        for i in range(k + 1, 3):
            f = A[i][k] / p
            for j in range(k, 3):
                A[i][j] -= f * A[k][j]
    return True


def psi(n):
    r, m, p = n, n, 2
    while p * p <= m:
        if m % p == 0:
            r = r // p * (p + 1)
            while m % p == 0:
                m //= p
        p += 1
    if m > 1:
        r = r // m * (m + 1)
    return r


def check_seed(M, n, cert):
    """Return (ok, info) for one seed."""
    # exact orthogonality and exact denominator
    for i in range(3):
        for j in range(3):
            if sum(M[i][k] * M[j][k] for k in range(3)) != (n * n if i == j else 0):
                return False, 'not orthogonal'
    g = n
    for row in M:
        for x in row:
            g = gcd(g, x)
    if g != 1:
        return False, 'denominator not exactly n'
    mine = my_config(M)
    ib = cert['int_bases']
    ibs = []
    for B in ib:
        assert len(B) == 3
        for a, b in combinations(B, 2):
            if sum(x * y for x, y in zip(a, b)) != 0:
                return False, 'cert basis not orthogonal'
        ibs.append(frozenset(prim_ray(v) for v in B))
    if len(set(ibs)) != len(ibs) or set(ibs) != set(mine):
        return False, 'cert bases differ from rebuilt configuration'
    Hs = [[[Fraction(z) for z in row] for row in H] for H in cert['H']]
    words = cert['words']
    if len(Hs) != len(words) or not words:
        return False, 'H/words length'
    S = [[Fraction(0)] * 3 for _ in range(3)]
    for H, w in zip(Hs, words):
        if len(w) != len(ib) or any(o not in (0, 1, 2) for o in w):
            return False, 'bad word'
        for i in range(3):
            for j in range(3):
                if H[i][j] != H[j][i]:
                    return False, 'H not symmetric'
                S[i][j] -= H[i][j]
        for x, o in enumerate(w):
            a = ib[x][o]
            na = sum(t * t for t in a)
            P = [[(na if i == j else 0) - a[i] * a[j] for j in range(3)] for i in range(3)]
            C = matmul(matmul(P, H), P)
            if not psd_all_minors(C):
                return False, 'plane-PSD fails word %s setting %d' % (w, x)
    if not posdef_ldl(S):
        return False, '-sum H not PD'
    try:
        import numpy as np
        ev = float(np.linalg.eigvalsh(np.array([[float(z) for z in r] for r in S])).min())
        maxH = max(abs(float(z)) for H in Hs for r in H for z in r)
    except Exception:
        ev, maxH = None, None
    return True, {'n_words': len(words), 'n_bases': len(ib), 'min_eig_minus_sumH': ev, 'max_abs_H': maxH}


def main():
    seeds = json.load(open(FAM + 'seeds_real120.json'))
    certs = json.load(open(FAM + 'wcert_cfg_real_S5_W.json'))
    enum = json.load(open(os.path.join(HERE, 'enum_classes_result.json')))
    # count check vs 48*psi(n)
    bad_count = [k for k, v in enum['matrices_per_n'].items() if int(k) > 1 and v != 48 * psi(int(k))]
    print('O(3) matrix count per n equals 48*psi(n) for all odd 3<=n<=119:', not bad_count, bad_count)
    seed_to_class = enum['seed_to_class']
    results = {}
    ok = 0
    used_classes = set()
    for name, cert in sorted(certs.items()):
        m = re.fullmatch(r'real(\d+)_(\d+):S5', name)
        nn, idx = int(m.group(1)), int(m.group(2))
        s = seeds[idx]
        M, n = s['int_matrix'], s['n']
        assert n == nn and 5 <= n <= 119, name
        good, info = check_seed(M, n, cert)
        results[name] = {'ok': good, 'info': info, 'class': seed_to_class.get(str(idx))}
        if good:
            ok += 1
            used_classes.add(seed_to_class[str(idx)])
        else:
            print('FAIL', name, info)
    in_range = {cid for cid, c in enumerate(enum['classes']) if 5 <= c['n'] <= 119}
    print('certificates verified:', ok, 'of', len(certs))
    print('distinct enumerated classes (5<=n<=119) covered by verified certs:', len(used_classes & in_range),
          'of', len(in_range))
    evs = [r['info']['min_eig_minus_sumH'] for r in results.values() if r['ok']]
    print('min over seeds of lambda_min(-sum H): %.4g ; max |H| entry: %.4g' %
          (min(evs), max(r['info']['max_abs_H'] for r in results.values() if r['ok'])))
    from collections import Counter
    print('bases per config:', Counter(r['info']['n_bases'] for r in results.values() if r['ok']))
    json.dump({'verified': ok, 'total': len(certs), 'covered_classes': len(used_classes & in_range),
               'classes_in_range': len(in_range), 'per_seed': results},
              open(os.path.join(HERE, 'verify_certs_indep_result.json'), 'w'), indent=1)
    return ok == len(certs) and len(used_classes & in_range) == len(in_range)


if __name__ == '__main__':
    r = main()
    print('ALL OK' if r else 'NOT ALL OK')
    sys.exit(0 if r else 1)
