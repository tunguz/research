#!/usr/bin/env python3
"""Independent exact re-check of the 11-setting lower bound (followup/verify_real_analogue.py).

Shares NO code with followup/.  Data taken from followup: the 13 seed matrices
(a certificate: any symmetric matrix may be used, soundness only needs the two
checks below for each matrix) and the three representative weighted words
(any weighting is sound; only the cap matters).

Independent pieces:
  * configuration built from the README's verbal description;
  * symmetry group computed by brute force over all 48 signed permutations;
  * PSD-on-a-plane test via ALL principal minors of the projected matrix
    P K P with P = (a.a) I - a a^T (integers), instead of a 2x2 compression;
  * PSD-on-a-line test v^T K v >= 0;
  * box negativity of tr(KG) re-derived and checked with Fractions;
  * the cap "no collection of weighted words of total weight >= 5 is
    unseparated" is checked by brute force over ALL minimal collections
    (every weight-5 collection, plus the triple of weight-2 words), instead of
    the word-first DP of the original;
  * negative controls: first 6 seeds only; and the box bound must actually be
    needed (dropping it, every K must fail to be negative somewhere is not
    checked; instead we report the margin).
A numerical (floating-point) sanity check of the real-part reduction for random
complex mixed states and complex Bob POVMs is included and labelled as such.
"""
import itertools
import json
from fractions import Fraction as Fr
from math import gcd

import numpy as np

SEEDS = (
    (-2, 0, 1, -2, -2, 0), (-4, -1, 4, -2, 0, 0),
    (-2, 0, 1, -2, 0, 0), (-2, 0, 1, 0, 0, -1),
    (-1, 0, 0, -2, -1, -1), (-12, 0, 5, 0, -2, 0),
    (1, 501, -999, 500, 1000, -500), (1, -856, -70, -1000, 1000, 333),
    (1000, -998, -998, -749, 750, 1000), (150, -1000, 92, 223, -117, -266),
    (418, -1000, 1, -167, 417, 500), (450, -1000, 1, -199, 0, 154),
    (6671, -10000, -7488, 3927, -4706, 10000),
)   # (K00, K11, K22, K01, K02, K12)


def nr(v):
    g = 0
    for c in v:
        g = gcd(g, abs(c))
    v = tuple(c // g for c in v)
    k = next(c for c in v if c)
    return v if k > 0 else tuple(-c for c in v)


def dot(a, b):
    return sum(x * y for x, y in zip(a, b))


def crs(a, b):
    return (a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0])


def kmat(s):
    k00, k11, k22, k01, k02, k12 = s
    return ((k00, k01, k02), (k01, k11, k12), (k02, k12, k22))


def quad(K, u, v):
    return sum(u[i] * K[i][j] * v[j] for i in range(3) for j in range(3))


def det(M):
    n = len(M)
    if n == 1:
        return M[0][0]
    if n == 2:
        return M[0][0] * M[1][1] - M[0][1] * M[1][0]
    return (M[0][0] * (M[1][1] * M[2][2] - M[1][2] * M[2][1])
            - M[0][1] * (M[1][0] * M[2][2] - M[1][2] * M[2][0])
            + M[0][2] * (M[1][0] * M[2][1] - M[1][1] * M[2][0]))


def psd_all_minors(M):
    for r in range(1, 4):
        for idx in itertools.combinations(range(3), r):
            if det([[M[i][j] for j in idx] for i in idx]) < 0:
                return False
    return True


def psd_on_plane(K, a):
    aa = dot(a, a)
    P = [[aa * (i == j) - a[i] * a[j] for j in range(3)] for i in range(3)]
    PK = [[sum(P[i][k] * K[k][j] for k in range(3)) for j in range(3)] for i in range(3)]
    PKP = [[sum(PK[i][k] * P[k][j] for k in range(3)) for j in range(3)] for i in range(3)]
    return psd_all_minors(PKP)


def psd_on_line(K, v):
    return quad(K, v, v) >= 0


def main():
    out = {}
    # ---- configuration from the README description
    bases = [frozenset([(1, 0, 0), (0, 1, 0), (0, 0, 1)])]
    for s, t in itertools.product((-1, 1), repeat=2):
        bases.append(frozenset(nr(v) for v in [(1, 2 * s, 2 * t), (2, s, -2 * t), (2, -2 * s, t)]))
    rays = sorted(set().union(*bases))
    assert len(rays) == 15
    for b in bases:
        for u, v in itertools.combinations(b, 2):
            assert dot(u, v) == 0
    # ---- symmetry group (signed permutations preserving the set of bases)
    group = []
    for p in itertools.permutations(range(3)):
        for sg in itertools.product((-1, 1), repeat=3):
            def act(v, p=p, sg=sg):
                return nr(tuple(sg[i] * v[p[i]] for i in range(3)))
            img = {frozenset(act(v) for v in b) for b in bases}
            if img == set(bases):
                group.append((p, sg))
    out['signed_permutations_preserving_configuration'] = len(group)   # 48 => all
    # ---- special word and H
    H = kmat((-224, 0, 225, 120, 0, 0))
    special = [(1, 0, 0), (2, -1, 2), (2, -1, -2), (2, -2, -1), (2, -2, 1)]
    assert sorted(next(i for i, b in enumerate(bases) if a in b) for a in special) == [0, 1, 2, 3, 4]
    assert all(psd_on_plane(H, a) for a in special)
    # orbit of H under the group gives inequalities on (d0,d1,d2,G01,G02,G12)
    def conj(K, p, sg):
        return tuple(tuple(sg[i] * sg[j] * K[p[i]][p[j]] for j in range(3)) for i in range(3))
    ineqs = set()
    for p, sg in group:
        Kc = conj(H, p, sg)
        # tr(Kc G) = sum_i Kc_ii d_i + 2 sum_{i<j} Kc_ij G_ij
        ineqs.add((Kc[0][0], Kc[1][1], Kc[2][2], 2 * Kc[0][1], 2 * Kc[0][2], 2 * Kc[1][2]))
    want = set()
    pos = {(0, 1): 3, (0, 2): 4, (1, 2): 5}
    for i, j, k in itertools.permutations(range(3)):
        for sgn in (1, -1):
            c = [0] * 6
            c[k] += 225
            c[i] -= 224
            c[pos[tuple(sorted((i, j)))]] = sgn * 240
            want.add(tuple(c))
    assert want <= ineqs, 'orbit of H does not give all 240|G_ij| <= 225 d_k - 224 d_i'
    out['H_orbit_inequalities'] = len(ineqs)
    # exact box: from 0 <= 240|Gij| <= 225 dk - 224 di:  max d <= (225/224) min d,
    # range <= min/224 <= 1/672, |d_i - 1/3| <= 2 range / 3 <= 1/1008,
    # 240|Gij| <= dk + 224 (dk - di) <= (1/3 + 1/1008) + 1/3
    dev = Fr(2, 3) * Fr(1, 672)
    assert dev == Fr(1, 1008)
    gmax = (Fr(1, 3) + Fr(1, 1008) + Fr(1, 3)) / 240
    assert gmax < Fr(1, 350)
    out['box'] = {'|d_i-1/3|<=': str(dev), '|G_ij|<=': str(gmax), '< 1/350': True}
    # numerical cross-check of the box by LP over the polytope {sum d = 1, orbit inequalities}
    from scipy.optimize import linprog
    A = [[-c for c in row] for row in ineqs]
    lp = {}
    for idx, name in [(0, 'd0'), (3, 'G01')]:
        for sense in (1, -1):
            c = [0] * 6
            c[idx] = sense
            r = linprog(c, A_ub=A, b_ub=[0] * len(A), A_eq=[[1, 1, 1, 0, 0, 0]], b_eq=[1],
                        bounds=[(0, 1)] * 3 + [(-1, 1)] * 3, method='highs')
            lp[f'{"min" if sense == 1 else "max"} {name}'] = sense * r.fun
    out['box_LP_numerical'] = lp
    assert lp['max d0'] - 1 / 3 <= 1 / 1008 + 1e-12 and 1 / 3 - lp['min d0'] <= 1 / 1008 + 1e-12
    assert lp['max G01'] <= 1 / 350 and -lp['min G01'] <= 1 / 350
    # ---- certificates: expand seeds by the computed group; check box negativity exactly
    forms = set()
    for s in SEEDS:
        for p, sg in group:
            forms.add(conj(kmat(s), p, sg))
    forms = sorted(forms)
    out['expanded_certificates'] = len(forms)
    margins = []
    for K in forms:
        ub = (Fr(sum(K[i][i] for i in range(3)), 3) + Fr(sum(abs(K[i][i]) for i in range(3)), 1008)
              + Fr(2, 350) * sum(abs(K[i][j]) for i, j in [(0, 1), (0, 2), (1, 2)]))
        assert ub < 0, K
        margins.append(ub / max(abs(K[i][j]) for i in range(3) for j in range(3)))
    out['worst_normalized_box_margin'] = float(max(margins))
    # ---- spaces: 69 lines + 15 planes
    lines = sorted({nr(crs(a, b)) for a, b in itertools.combinations(rays, 2)})
    assert len(lines) == 69
    nsp = len(lines) + len(rays)
    out['lines'] = len(lines)
    kmask = set()
    for K in forms:
        m = 0
        for j, L in enumerate(lines):
            if psd_on_line(K, L):
                m |= 1 << j
        for j, a in enumerate(rays):
            if psd_on_plane(K, a):
                m |= 1 << (len(lines) + j)
        kmask.add(m)
    kmask = sorted(kmask)
    # ---- weighted words: orbits of three representatives (as ray sets)
    reps = [
        (frozenset([(1, 0, 0), (1, -2, -2), (1, -2, 2), (1, 2, -2), (1, 2, 2)]), 2),
        (frozenset([(1, 0, 0), (1, -2, -2), (2, -1, -2), (2, -2, -1), (2, 1, -2)]), 1),
        (frozenset([(1, 0, 0), (2, -1, 2), (2, -1, -2), (2, -2, -1), (2, -2, 1)]), 1),
    ]
    weighted = {}
    for w, wt in reps:
        assert sorted(next(i for i, b in enumerate(bases) if a in b) for a in w) == [0, 1, 2, 3, 4]
        for p, sg in group:
            img = frozenset(nr(tuple(sg[i] * v[p[i]] for i in range(3))) for v in w)
            assert weighted.setdefault(img, wt) == wt
    out['weighted_words'] = len(weighted)
    out['total_weight'] = sum(weighted.values())
    assert len(weighted) == 39 and sum(weighted.values()) == 42
    elig = {}
    for w in weighted:
        m = 0
        for j, L in enumerate(lines):
            if any(dot(L, a) == 0 for a in w):
                m |= 1 << j
        for j, a in enumerate(rays):
            if a in w:
                m |= 1 << (len(lines) + j)
        elig[w] = m
    W1 = sorted([w for w in weighted if weighted[w] == 1], key=sorted)
    W2 = sorted([w for w in weighted if weighted[w] == 2], key=sorted)
    assert (len(W1), len(W2)) == (36, 3)

    def separated(E, masks):
        return any((E & m) == E for m in masks)

    def minimal_collections():
        for c in itertools.combinations(W1, 5):
            yield c
        for d in W2:
            for c in itertools.combinations(W1, 3):
                yield (d,) + c
        for d in itertools.combinations(W2, 2):
            for c in W1:
                yield d + (c,)
        yield tuple(W2)

    def check(masks):
        uniq = {}
        n = 0
        for col in minimal_collections():
            n += 1
            E = elig[col[0]]
            for w in col[1:]:
                E &= elig[w]
            uniq.setdefault(E, col)
        bad = [col for E, col in uniq.items() if not separated(E, masks)]
        return n, len(uniq), bad

    n, nu, bad = check(kmask)
    out['minimal_weight>=5_collections'] = n
    out['distinct_eligible_sets'] = nu
    out['unseparated_minimal_collections'] = len(bad)
    assert not bad
    # weight-4 collections: how many are unseparated (cap exactly 4?)
    def coll4():
        for c in itertools.combinations(W1, 4):
            yield c
        for d in W2:
            for c in itertools.combinations(W1, 2):
                yield (d,) + c
        for d in itertools.combinations(W2, 2):
            yield d
    uns4 = 0
    for col in coll4():
        E = elig[col[0]]
        for w in col[1:]:
            E &= elig[w]
        if not separated(E, kmask):
            uns4 += 1
    out['unseparated_weight4_collections'] = uns4
    out['cap'] = 4 if uns4 else '<4'
    out['lower_bound_bob_settings'] = -(-42 // 4)
    # negative control: first six seeds only
    forms6 = set()
    for s in SEEDS[:6]:
        for p, sg in group:
            forms6.add(conj(kmat(s), p, sg))
    km6 = set()
    for K in forms6:
        m = 0
        for j, L in enumerate(lines):
            if psd_on_line(K, L):
                m |= 1 << j
        for j, a in enumerate(rays):
            if psd_on_plane(K, a):
                m |= 1 << (len(lines) + j)
        km6.add(m)
    _, _, bad6 = check(km6)
    out['negative_control_first6_seeds_unseparated_minimal_collections'] = len(bad6)
    assert bad6
    # ---- numerical sanity check of the real-part reduction (floating point)
    rng = np.random.default_rng(1)
    worst = 0.0
    Areal = [np.outer(v, v) / np.dot(v, v) for v in map(np.array, rays)]
    for trial in range(200):
        X = rng.normal(size=(9, 9)) + 1j * rng.normal(size=(9, 9))
        rho = X @ X.conj().T
        rho /= np.trace(rho).real
        nb = 5
        Ys = [rng.normal(size=(3, 3)) + 1j * rng.normal(size=(3, 3)) for _ in range(nb)]
        S = sum(Y.conj().T @ Y for Y in Ys)
        w, U = np.linalg.eigh(S)
        Sm = U @ np.diag(w ** -0.5) @ U.conj().T
        Fs = [Sm @ Y.conj().T @ Y @ Sm for Y in Ys]   # complex POVM on Bob
        assert np.allclose(sum(Fs), np.eye(3))
        R4 = rho.reshape(3, 3, 3, 3)
        sig = [np.einsum('ajbk,kj->ab', R4, F) for F in Fs]   # tr_B[(I x F) rho]
        G = sum(s.real for s in sig)
        assert np.allclose(G, np.einsum('ajbj->ab', R4).real)
        for bi, s in enumerate(sig):
            assert np.linalg.eigvalsh(s.real).min() > -1e-12
            for E in Areal:
                p = np.trace(np.kron(E, Fs[bi]) @ rho).real
                worst = max(worst, abs(p - np.trace(E @ s).real), abs(p - np.trace(E @ s.real)))
    out['real_part_reduction_numerical_max_prob_error'] = worst
    print(json.dumps(out, indent=1))


if __name__ == '__main__':
    main()
