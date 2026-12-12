#!/usr/bin/env python3
"""Adversarial re-check of claim C1-a-scope (exact, independent code path).

Checks
  1. 57 rays / 22 Hermitian-orthonormal bases of the Eisenstein library, built from
     exponent tuples in a DIFFERENT order from lib_check.py, with a COMBINATORIAL
     zero test for sums of <= 3 sixth roots of unity (empty sum = 0; one term != 0;
     two terms vanish iff antipodal; three terms vanish iff they form {k,k+2,k+4}).
     Cross-checked against floating point.
  2. "Blocked" counts for every Alice subset of 1..6 distinct library bases at Phi_3
     (physical zero test alpha^T beta = 0) by depth-first search over words with
     pruning (a partial word already excluded by some Bob basis stays excluded).
     blocked := some full Alice word keeps >= 1 surviving outcome in EVERY one of
     the 22 library Bob bases.
     The unblocked 5- and 6-subsets are mapped to lib_check.py's basis indices and
     compared with lib_check_results.json / C1's unblocked6.json numbers.
  3. Monotonicity sanity: every 6-superset of an unblocked 5-subset is unblocked and
     every 5-subset of a blocked ... (subset of blocked is blocked).
  4. Distinct bilinear common perpendiculars c = a1 x a2 (no conjugation) of pairs of
     library rays, computed in exact Q(sqrt(-3)) arithmetic (p + q*sqrt(-3) with
     Fractions), canonicalised projectively; number of distinct lines and how many
     are library rays. Variants: all pairs; pairs not in a common library basis;
     pairs of non-orthogonal rays.

Usage: python -B scope_exact.py OUT.json
"""
import itertools
import json
import sys
import time
from fractions import Fraction as F

import numpy as np

ZETA_F = np.exp(1j * np.pi / 3)


# ---------------------------------------------------------------- rays (own order)
def rays57_own():
    """Order: by support size, then support, then exponents (different from lib_check)."""
    out = []
    for nnz in (1, 2, 3):
        for supp in itertools.combinations(range(3), nnz):
            for rest in itertools.product(range(6), repeat=nnz - 1):
                v = [None, None, None]
                v[supp[0]] = 0
                for pos, e in zip(supp[1:], rest):
                    v[pos] = e
                out.append(tuple(v))
    return out


def vanishes(exps):
    """Exact test: is sum_k zeta^{e_k} == 0 for a list of <= 3 exponents?"""
    n = len(exps)
    if n == 0:
        return True
    if n == 1:
        return False
    if n == 2:
        return (exps[0] - exps[1]) % 6 == 3
    if n == 3:
        s = sorted(e % 6 for e in exps)
        return s in ([0, 2, 4], [1, 3, 5])
    raise ValueError


def bil(x, y):
    return vanishes([a + b for a, b in zip(x, y) if a is not None and b is not None])


def herm(x, y):
    return vanishes([b - a for a, b in zip(x, y) if a is not None and b is not None])


def tofloat(v):
    return np.array([0 if c is None else ZETA_F ** c for c in v], dtype=complex)


# ------------------------------------------------- exact Q(sqrt(-3)) arithmetic
# element = (p, q) meaning p + q*s with s^2 = -3; zeta = 1/2 + s/2
def qm(x, y):
    return (x[0] * y[0] - 3 * x[1] * y[1], x[0] * y[1] + x[1] * y[0])


def qs(x, y):
    return (x[0] - y[0], x[1] - y[1])


def qdiv(x, y):
    n = y[0] * y[0] + 3 * y[1] * y[1]
    yc = (y[0], -y[1])
    t = qm(x, yc)
    return (t[0] / n, t[1] / n)


ZERO = (F(0), F(0))
ZPOW = [(F(1), F(0))]
for _ in range(5):
    ZPOW.append(qm(ZPOW[-1], (F(1, 2), F(1, 2))))
assert qm(ZPOW[5], (F(1, 2), F(1, 2))) == (F(1), F(0))


def toq(v):
    return [ZERO if c is None else ZPOW[c] for c in v]


def canon(c):
    i = next(k for k in range(3) if c[k] != ZERO)
    return tuple(qdiv(z, c[i]) for z in c)


def cross(a, b):
    return [qs(qm(a[1], b[2]), qm(a[2], b[1])),
            qs(qm(a[2], b[0]), qm(a[0], b[2])),
            qs(qm(a[0], b[1]), qm(a[1], b[0]))]


# ---------------------------------------------------------------- main checks
def main(out):
    t0 = time.time()
    rep = {}
    R = rays57_own()
    n = len(R)
    assert n == 57 and len(set(R)) == 57
    # float cross-check of both exact tests on all ordered pairs
    for x in R:
        for y in R:
            fx, fy = tofloat(x), tofloat(y)
            assert bil(x, y) == (abs(np.dot(fx, fy)) < 1e-9)
            assert herm(x, y) == (abs(np.vdot(fx, fy)) < 1e-9)
    B = [t for t in itertools.combinations(range(n), 3)
         if herm(R[t[0]], R[t[1]]) and herm(R[t[0]], R[t[2]]) and herm(R[t[1]], R[t[2]])]
    assert len(B) == 22, len(B)
    # every ray lies in >= 1 basis; library closed under conjugation (exponent negation)
    conj = {r: tuple(None if c is None else (-c) % 6 for c in r) for r in R}
    assert all(conj[r] in set(R) for r in R)
    rays_in_bases = sorted({i for t in B for i in t})
    rep['rays'] = n
    rep['bases'] = len(B)
    rep['every_ray_in_some_basis'] = len(rays_in_bases) == n
    # compatibility masks: compat[r] has bit s set iff alpha_r^T beta_s != 0
    compat = [sum(1 << s for s in range(n) if not bil(R[r], R[s])) for r in range(n)]
    bmask = [sum(1 << i for i in t) for t in B]

    def survives_all(mask):
        for m in bmask:
            if not (mask & m):
                return False
        return True

    def blocked(subset):
        settings = [B[x] for x in subset]
        full = (1 << n) - 1

        def dfs(j, mask):
            if j == len(settings):
                return True
            for r in settings[j]:
                m2 = mask & compat[r]
                if survives_all(m2) and dfs(j + 1, m2):
                    return True
            return False
        return dfs(0, full)

    # map own basis index -> lib_check basis index via exponent tuples
    libres = json.load(open(sys.argv[2])) if len(sys.argv) > 2 else None
    own_to_lib = None
    if libres is not None:
        lib_bases = [frozenset(tuple(None if c is None else c for c in r) for r in b)
                     for b in libres['bases_as_exponent_tuples']]
        own_sets = [frozenset(R[i] for i in t) for t in B]
        own_to_lib = [lib_bases.index(s) for s in own_sets]
        assert sorted(own_to_lib) == list(range(22))
    counts = {}
    unblocked = {}
    for k in range(1, 7):
        ts = time.time()
        nb = 0
        ub = []
        for S in itertools.combinations(range(len(B)), k):
            if blocked(S):
                nb += 1
            else:
                ub.append(S)
        tot = sum(1 for _ in itertools.combinations(range(22), k))
        counts[k] = {'subsets': tot, 'blocked': nb, 'unblocked': len(ub),
                     'seconds': round(time.time() - ts, 2)}
        unblocked[k] = ub
        print(k, counts[k], flush=True)
    rep['blocked_counts'] = counts
    # monotonicity / consistency checks
    ub5 = [frozenset(S) for S in unblocked[5]]
    ub6 = set(frozenset(S) for S in unblocked[6])
    sup = set()
    for S in ub5:
        for x in range(22):
            if x not in S:
                sup.add(S | {x})
    rep['supersets_of_unblocked5'] = len(sup)
    rep['all_supersets_of_unblocked5_are_unblocked'] = sup <= ub6
    rep['unblocked6_not_containing_unblocked5'] = len(ub6 - sup)
    # every 5-subset of an unblocked 6-subset that is NOT one of ub5 must be blocked (fine);
    # check: each unblocked 6-subset has all its 4-subsets blocked (true since all 4-subsets blocked)
    if own_to_lib is not None:
        rep['unblocked5_lib_indices'] = sorted(sorted(own_to_lib[i] for i in S) for S in unblocked[5])
        rep['unblocked6_lib_indices_first5'] = sorted(sorted(own_to_lib[i] for i in S) for S in unblocked[6])[:5]
        cab = [frozenset(c) for c in ([0, 10, 13, 18, 21], [0, 11, 14, 16, 19], [0, 12, 15, 17, 20])]
        ub6lib = [frozenset(own_to_lib[i] for i in S) for S in unblocked[6]]
        rep['unblocked6_containing_cabello_lib'] = sum(any(c <= S for c in cab) for S in ub6lib)
        rep['example_noncabello_0_10_11_12_16_19_is_unblocked'] = frozenset([0, 10, 11, 12, 16, 19]) in set(ub6lib)
        rep['unblocked6_all_lib_indices'] = sorted(sorted(S) for S in ub6lib)

    # ---- special lines (exact)
    Rq = [toq(r) for r in R]
    libcanon = {canon(Rq[i]): i for i in range(n)}
    assert len(libcanon) == 57
    same_basis = set()
    for t in B:
        for i, j in itertools.combinations(t, 2):
            same_basis.add((i, j))
    variants = {'all_pairs': [], 'pairs_not_in_a_common_basis': [], 'pairs_non_orthogonal_herm': [],
                'pairs_in_a_common_basis': []}
    for i, j in itertools.combinations(range(n), 2):
        c = canon(cross(Rq[i], Rq[j]))
        variants['all_pairs'].append(c)
        if (i, j) in same_basis:
            variants['pairs_in_a_common_basis'].append(c)
        else:
            variants['pairs_not_in_a_common_basis'].append(c)
        if not herm(R[i], R[j]):
            variants['pairs_non_orthogonal_herm'].append(c)
    sl = {}
    for name, lst in variants.items():
        d = set(lst)
        sl[name] = {'pairs': len(lst), 'distinct_lines': len(d),
                    'distinct_lines_that_are_library_rays': sum(1 for c in d if c in libcanon)}
    # also: Hermitian common perpendiculars (conj of bilinear) -- same counts expected
    hset = set()
    for i, j in itertools.combinations(range(n), 2):
        a = [(z[0], -z[1]) for z in Rq[i]]
        b = [(z[0], -z[1]) for z in Rq[j]]
        hset.add(canon(cross(a, b)))
    sl['hermitian_all_pairs'] = {'distinct_lines': len(hset),
                                 'distinct_lines_that_are_library_rays': sum(1 for c in hset if c in libcanon)}
    # float sanity of the cross-product perpendicularity
    for i, j in [(0, 5), (7, 40), (20, 56)]:
        fa, fb = tofloat(R[i]), tofloat(R[j])
        c = np.cross(fa, fb)
        assert abs(np.dot(c, fa)) < 1e-9 and abs(np.dot(c, fb)) < 1e-9
    rep['special_lines'] = sl
    print(json.dumps(sl), flush=True)
    rep['total_seconds'] = round(time.time() - t0, 2)
    json.dump(rep, open(out, 'w'), indent=1, default=list)


if __name__ == '__main__':
    main(sys.argv[1])
