#!/usr/bin/env python3
"""Independent adversarial re-check of track C3's claim (real sign family W-emptiness).

Written from scratch (does not import any track code).  Steps:
 1. Enumerate ALL primitive integer matrices M with M M^T = n^2 I, 2 <= n <= NMAX,
    by brute force over integer vectors (no quaternions), and reduce them modulo
    left and right signed permutations with an exact canonical form
    (lexicographic minimum over all 48 x 48 signed-permutation pairs).
 2. Map every seed of data/seeds_real120.json to its exact class; check the seed
    list is exactly one representative per class (no class missing, none doubled).
 3. For every class with n >= 5, find its certificate in data/wcert_cfg_real_S5_W.json
    and verify it exactly with an independent checker:
      (A) on the certificate's own integer bases (after checking they are exactly the
          deduplicated configuration {std} u {cols of diag(1,+-1,+-1) M_seed});
      (B) transported by the signed permutation onto the configuration built from MY
          enumerated representative of the class.
    Plane a^perp is spanned by the two OTHER rays of the same orthogonal basis
    (different from the track's cross-product basis); -sum H is tested by exact LDL.
 4. Negative control: every certificate whose configuration has 5 distinct bases is
    transplanted onto the real analogue (O = [[1,2,2],[2,1,-2],[2,-2,1]]/3), whose W
    is non-empty; all must be rejected by the same checker.
Run: python -B indep_check.py
"""
import itertools
import json
import os
import re
import sys
from fractions import Fraction
from math import gcd, isqrt

import numpy as np

FAM = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/attack/povm/families'
OUT = os.path.dirname(os.path.abspath(__file__))
NMAX = 119

# ----------------------------------------------------------- signed permutations
SP = []
for p in itertools.permutations(range(3)):
    for s in itertools.product((1, -1), repeat=3):
        P = np.zeros((3, 3), dtype=np.int64)
        for i in range(3):
            P[i, p[i]] = s[i]
        SP.append(P)
SP = np.array(SP)  # (48,3,3)


def canon(M):
    """Exact canonical form of integer M modulo left/right signed permutations.
    Returns (key tuple, a, b) with SP[a] @ M @ SP[b] == key-matrix."""
    M = np.asarray(M, dtype=np.int64)
    X = np.einsum('aij,jk,bkl->abil', SP, M, SP).reshape(48 * 48, 9)
    order = np.lexsort(X.T[::-1])
    k = int(order[0])
    return tuple(int(z) for z in X[k]), k // 48, k % 48


# ----------------------------------------------------------- enumeration
def vectors(n):
    n2 = n * n
    out = []
    for x in range(-n, n + 1):
        for y in range(-n, n + 1):
            r = n2 - x * x - y * y
            if r < 0:
                continue
            z = isqrt(r)
            if z * z == r:
                out.append((x, y, z))
                if z:
                    out.append((x, y, -z))
    return out


def cross(a, b):
    return (a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0])


def dot(a, b):
    return sum(x * y for x, y in zip(a, b))


def enumerate_classes(nmax):
    classes = {}   # key -> (n, M as list)
    stats = {}
    for n in range(2, nmax + 1):
        V = vectors(n)
        firsts = [v for v in V if v[0] >= v[1] >= v[2] >= 0]
        cnt = 0
        for r1 in firsts:
            for r2 in V:
                if dot(r1, r2):
                    continue
                c = cross(r1, r2)
                if any(z % n for z in c):
                    continue
                r3 = tuple(z // n for z in c)
                M = [list(r1), list(r2), list(r3)]
                g = 0
                for row in M:
                    for z in row:
                        g = gcd(g, abs(z))
                if g != 1:
                    continue
                cnt += 1
                key, _, _ = canon(M)
                if key not in classes:
                    classes[key] = (n, M)
        stats[n] = cnt
    return classes, stats


# ----------------------------------------------------------- configurations
def ray(v):
    g = 0
    for z in v:
        g = gcd(g, abs(z))
    v = [z // g for z in v]
    i = next(i for i, z in enumerate(v) if z)
    if v[i] < 0:
        v = [-z for z in v]
    return tuple(v)


def config(M):
    """Deduplicated list of bases {std} u {columns of diag(1,s,t) M}; each basis a list of rays."""
    bases = [[(1, 0, 0), (0, 1, 0), (0, 0, 1)]]
    for s, t in itertools.product((1, -1), repeat=2):
        d = (1, s, t)
        bases.append([ray([d[i] * M[i][j] for i in range(3)]) for j in range(3)])
    out, seen = [], set()
    for B in bases:
        k = frozenset(B)
        if k not in seen:
            seen.add(k)
            out.append(B)
    return out


def bases_set(bases):
    return frozenset(frozenset(ray(v) for v in B) for B in bases)


# ----------------------------------------------------------- exact certificate check
def ldl_posdef(S):
    A = [[Fraction(z) for z in row] for row in S]
    n = len(A)
    for k in range(n):
        if A[k][k] <= 0:
            return False
        for i in range(k + 1, n):
            f = A[i][k] / A[k][k]
            for j in range(k, n):
                A[i][j] -= f * A[k][j]
    return True


def check_cert(bases, words, Hs):
    """bases: list of orthogonal integer bases (lists of 3 int vectors); words: list of
    index tuples; Hs: list of 3x3 Fraction matrices.  Returns (ok, reason)."""
    m = len(bases)
    for B in bases:
        if len(B) != 3:
            return False, 'basis size'
        for a in B:
            if not any(a):
                return False, 'zero vector'
        for a, b in itertools.combinations(B, 2):
            if dot(a, b):
                return False, 'basis not orthogonal'
    if len(words) != len(Hs) or not words:
        return False, 'length mismatch'
    S = [[Fraction(0)] * 3 for _ in range(3)]
    for w, H in zip(words, Hs):
        if len(w) != m or any(o not in (0, 1, 2) for o in w):
            return False, 'bad word'
        for i in range(3):
            for j in range(3):
                if H[i][j] != H[j][i]:
                    return False, 'H not symmetric'
                S[i][j] += H[i][j]
        for x, o in enumerate(w):
            u, v = [bases[x][k] for k in range(3) if k != o]
            Hu = [sum(H[i][j] * u[j] for j in range(3)) for i in range(3)]
            Hv = [sum(H[i][j] * v[j] for j in range(3)) for i in range(3)]
            p, q, r = dot(u, Hu), dot(u, Hv), dot(v, Hv)
            if not (p >= 0 and r >= 0 and p * r - q * q >= 0):
                return False, 'not PSD on plane'
    negS = [[-z for z in row] for row in S]
    if not ldl_posdef(negS):
        return False, '-sum H not PD'
    return True, 'ok'


def transform(L, v):
    return tuple(int(sum(L[i][j] * v[j] for j in range(3))) for i in range(3))


def main():
    res = {}
    classes, stats = enumerate_classes(NMAX)
    byn = {}
    for key, (n, M) in classes.items():
        byn.setdefault(n, []).append(key)
    res['enumeration_counts_per_n'] = {n: len(v) for n, v in sorted(byn.items())}
    res['n_classes_total'] = len(classes)
    print('classes found:', len(classes), 'n values with classes:', sorted(byn)[:5], '...', max(byn))
    print('per n:', res['enumeration_counts_per_n'])
    even = [n for n in byn if n % 2 == 0]
    res['even_n_with_classes'] = even

    seeds = json.load(open(os.path.join(FAM, 'data', 'seeds_real120.json')))
    seedkey = {}
    problems = []
    for idx, s in enumerate(seeds):
        M, n = s['int_matrix'], s['n']
        for i in range(3):
            for j in range(3):
                if sum(M[i][k] * M[j][k] for k in range(3)) != (n * n if i == j else 0):
                    problems.append(('not orthogonal', idx))
        g = 0
        for row in M:
            for z in row:
                g = gcd(g, abs(z))
        if g != 1:
            problems.append(('not primitive', idx))
        key, a, b = canon(M)
        if key not in classes:
            problems.append(('seed class not in enumeration', idx))
        seedkey[idx] = (key, a, b)
    keys_seen = {}
    for idx, (key, a, b) in seedkey.items():
        keys_seen.setdefault(key, []).append(idx)
    dup = {str(k): v for k, v in keys_seen.items() if len(v) > 1}
    missing = [(classes[k][0], classes[k][1]) for k in classes if k not in keys_seen]
    res['seed_count'] = len(seeds)
    res['seed_problems'] = problems
    res['seed_duplicate_classes'] = dup
    res['classes_missing_from_seeds'] = missing
    print('seeds', len(seeds), 'problems', problems, 'dups', len(dup), 'missing', len(missing))

    certs = json.load(open(os.path.join(FAM, 'data', 'wcert_cfg_real_S5_W.json')))
    covered = {}
    failsA, failsB, failsCfg = [], [], []
    five = []
    for name, c in sorted(certs.items()):
        mm = re.fullmatch(r'real(\d+)_(\d+):S5', name)
        n, idx = int(mm.group(1)), int(mm.group(2))
        s = seeds[idx]
        assert s['n'] == n
        key, a, b = seedkey[idx]
        covered.setdefault(key, []).append(name)
        ib = [[tuple(v) for v in B] for B in c['int_bases']]
        words = [tuple(w) for w in c['words']]
        Hs = [[[Fraction(z) for z in row] for row in H] for H in c['H']]
        # (A) cert bases == configuration of the seed matrix
        if bases_set(ib) != bases_set(config(s['int_matrix'])):
            failsCfg.append(name)
        okA, why = check_cert(ib, words, Hs)
        if not okA:
            failsA.append((name, why))
        # (B) transport onto MY representative of the class
        nM, Mrep = classes[key]
        _, a2, b2 = canon(Mrep)
        # SP[a] Mseed SP[b] = K = SP[a2] Mrep SP[b2]  =>  Mrep = SP[a2]^T SP[a] Mseed (...)
        L = (SP[a2].T @ SP[a]).tolist()
        tb = [[transform(L, v) for v in B] for B in ib]
        if bases_set(tb) != bases_set(config(Mrep)):
            failsB.append((name, 'transported bases differ from config(rep)'))
        else:
            LH = [[[sum(Fraction(L[i][k]) * H[k][l] * L[j][l] for k in range(3) for l in range(3))
                    for j in range(3)] for i in range(3)] for H in Hs]
            okB, why = check_cert(tb, words, LH)
            if not okB:
                failsB.append((name, why))
        if len(ib) == 5:
            five.append((name, ib, words, Hs))
    unc = [(classes[k][0], classes[k][1]) for k in classes if k not in covered]
    res['certs'] = len(certs)
    res['classes_covered_by_certs'] = len(covered)
    res['classes_with_multiple_certs'] = sum(1 for v in covered.values() if len(v) > 1)
    res['classes_not_covered'] = unc
    res['fails_config_match'] = failsCfg
    res['fails_check_A'] = failsA
    res['fails_check_B'] = failsB
    print('certs', len(certs), 'covered classes', len(covered), 'uncovered', unc)
    print('fails cfg', failsCfg, 'fails A', failsA, 'fails B', failsB)

    # (4) negative control on the real analogue
    RA = [[1, 2, 2], [2, 1, -2], [2, -2, 1]]
    ra = config(RA)
    assert len(ra) == 5
    acc = 0
    rng = np.random.default_rng(1)
    acc_perm = 0
    for name, ib, words, Hs in five:
        ok, _ = check_cert(ra, words, Hs)
        acc += ok
        # also random relabelings of the analogue's bases and rays
        for _ in range(5):
            perm = rng.permutation(5)
            rb = [[ra[perm[x]][k] for k in rng.permutation(3)] for x in range(5)]
            ok2, _ = check_cert(rb, words, Hs)
            acc_perm += ok2
    res['negative_control_five_basis_certs'] = len(five)
    res['negative_control_accepted_on_real_analogue'] = acc
    res['negative_control_accepted_random_relabel'] = acc_perm
    print('negative control: five-basis certs', len(five), 'accepted on real analogue', acc,
          'accepted under random relabelings', acc_perm, '(of', 5 * len(five), ')')
    json.dump(res, open(os.path.join(OUT, 'indep_check_results.json'), 'w'), indent=1, default=str)


if __name__ == '__main__':
    main()
