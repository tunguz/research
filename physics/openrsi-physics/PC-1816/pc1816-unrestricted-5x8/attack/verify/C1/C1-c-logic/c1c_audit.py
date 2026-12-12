#!/usr/bin/env python3
"""Adversarial third re-check of the 11-setting lower bound for the real
analogue of Cabello's five Alice bases (claim C1-c).

Written from scratch; shares no code with followup/verify_real_analogue.py or
attack/povm/verify/lb_check.py.  Data reused (certificate data, not logic):
the 13 seed matrices and the three representative weighted words.

Exact parts (integers / Fractions only):
  E1  configuration, 48-element signed-permutation symmetry group (as integer
      matrices g, acting by v -> g v and K -> g K g^T);
  E2  H is PSD on the 5 planes of the special word, using a NON-orthogonal
      integer basis of each plane (congruence-invariant 2x2 test), and the
      orbit of H gives the 12 inequalities;
  E3  the box |d_i-1/3|<=1/1008, |G_ij|<=673/241920<1/350 re-derived from the
      12 inequalities by an exact argument encoded as Fraction arithmetic;
  E4  every expanded certificate K is box-negative (exact sup of tr(KG) over
      the box, computed as a sum of coordinate-wise maxima);
  E5  eligible spaces: rather than a precomputed list of 69 lines, each word's
      eligible LINES are computed as the set of normalized cross products of
      pairs of rays that are orthogonal to at least one ray of the word, and
      eligible PLANES are the rays of the word;  K's PSD set is computed on
      the fly with a different plane basis;
  E6  the cap: DFS enumeration of the ENTIRE down-closed family of
      unseparated collections of the 39 weighted words (an independent
      algorithm from both the word-first DP and the minimal-collection brute
      force), reporting the max weight and the number of weight-4 members;
  E7  consistency with the actual 5x11 construction (real-analogue-game.json):
      each real Bob input kills a set of weighted words that must be
      UNSEPARATED (a real POVM at G=I/3 exists), and its weight must be <= 4.
Numerical parts (floating point, labelled):
  N1  real-part reduction with Bob dimension 2, 4, 5 and mixed states.
"""
import itertools
import json
import sys
from fractions import Fraction as F
from math import gcd
from pathlib import Path

SEEDS = (
    (-2, 0, 1, -2, -2, 0), (-4, -1, 4, -2, 0, 0),
    (-2, 0, 1, -2, 0, 0), (-2, 0, 1, 0, 0, -1),
    (-1, 0, 0, -2, -1, -1), (-12, 0, 5, 0, -2, 0),
    (1, 501, -999, 500, 1000, -500), (1, -856, -70, -1000, 1000, 333),
    (1000, -998, -998, -749, 750, 1000), (150, -1000, 92, 223, -117, -266),
    (418, -1000, 1, -167, 417, 500), (450, -1000, 1, -199, 0, 154),
    (6671, -10000, -7488, 3927, -4706, 10000),
)  # (K00, K11, K22, K01, K02, K12) -- same convention as both earlier checkers


def canon(v):
    g = 0
    for c in v:
        g = gcd(g, abs(c))
    assert g > 0
    v = tuple(c // g for c in v)
    for c in v:
        if c != 0:
            return v if c > 0 else tuple(-x for x in v)


def ip(u, v):
    return u[0] * v[0] + u[1] * v[1] + u[2] * v[2]


def cross(u, v):
    return (u[1] * v[2] - u[2] * v[1], u[2] * v[0] - u[0] * v[2], u[0] * v[1] - u[1] * v[0])


def sym(s):
    a, b, c, d, e, f = s
    return ((a, d, e), (d, b, f), (e, f, c))


def form(K, u, v):
    return sum(u[i] * K[i][j] * v[j] for i in range(3) for j in range(3))


def matvec(g, v):
    return tuple(sum(g[i][j] * v[j] for j in range(3)) for i in range(3))


def congr(g, K):
    # g K g^T
    return tuple(tuple(sum(g[i][k] * K[k][l] * g[j][l] for k in range(3) for l in range(3))
                       for j in range(3)) for i in range(3))


def plane_basis(a):
    # two independent (generally NON-orthogonal) integer vectors orthogonal to a
    cands = [(a[1], -a[0], 0), (a[2], 0, -a[0]), (0, a[2], -a[1])]
    cands = [c for c in cands if any(c)]
    for u, v in itertools.combinations(cands, 2):
        if any(cross(u, v)):
            assert ip(u, a) == 0 and ip(v, a) == 0
            return u, v
    raise AssertionError(a)


def psd_plane(K, a):
    u, v = plane_basis(a)
    p, q, r = form(K, u, u), form(K, v, v), form(K, u, v)
    return p >= 0 and q >= 0 and p * q - r * r >= 0


def psd_line(K, L):
    return form(K, L, L) >= 0


def main():
    out = {}
    game_path = Path(sys.argv[1]) if len(sys.argv) > 1 else None

    # ---------------- E1 configuration and group
    M = ((1, 2, 2), (2, 1, -2), (2, -2, 1))
    cols = [tuple(M[r][c] for r in range(3)) for c in range(3)]
    bases = [tuple(canon(v) for v in ((1, 0, 0), (0, 1, 0), (0, 0, 1)))]
    for s, t in itertools.product((1, -1), repeat=2):
        D = (1, s, t)
        bases.append(tuple(canon(tuple(D[i] * col[i] for i in range(3))) for col in cols))
    rays = [v for b in bases for v in b]
    assert len(set(rays)) == 15
    for b in bases:
        for u, v in itertools.combinations(b, 2):
            assert ip(u, v) == 0
    basis_of = {v: i for i, b in enumerate(bases) for v in b}
    base_sets = {frozenset(b) for b in bases}
    group = []
    for p in itertools.permutations(range(3)):
        for sg in itertools.product((1, -1), repeat=3):
            g = tuple(tuple(sg[i] if j == p[i] else 0 for j in range(3)) for i in range(3))
            if {frozenset(canon(matvec(g, v)) for v in b) for b in bases} == base_sets:
                group.append(g)
    out['E1_group_order'] = len(group)
    assert len(group) == 48

    # ---------------- E2 H on the special word's planes; orbit inequalities
    H = sym((-224, 0, 225, 120, 0, 0))
    special = [canon(v) for v in ((1, 0, 0), (2, -1, 2), (2, -1, -2), (2, -2, -1), (2, -2, 1))]
    assert sorted(basis_of[a] for a in special) == list(range(5))
    assert all(psd_plane(H, a) for a in special)
    # stronger: H is PSD on these 5 planes but NOT PSD globally (so the
    # inequality is a genuine consequence of the word being killed)
    assert not psd_line(H, (1, 0, 0))
    orbit = set()
    for g in group:
        Kg = congr(g, H)
        # also check the image word is a word and Kg is PSD on its planes
        img = [canon(matvec(g, a)) for a in special]
        assert sorted(basis_of[a] for a in img) == list(range(5))
        assert all(psd_plane(Kg, a) for a in img)
        orbit.add((Kg[0][0], Kg[1][1], Kg[2][2], 2 * Kg[0][1], 2 * Kg[0][2], 2 * Kg[1][2]))
    out['E2_H_orbit_inequalities'] = len(orbit)
    expected = set()
    off = {frozenset((0, 1)): 3, frozenset((0, 2)): 4, frozenset((1, 2)): 5}
    for i, j, k in itertools.permutations(range(3)):
        for sgn in (1, -1):
            c = [0] * 6
            c[k] = 225
            c[i] = -224
            c[off[frozenset((i, j))]] = 240 * sgn
            expected.add(tuple(c))
    assert orbit == expected

    # ---------------- E3 exact box from the 12 inequalities (+ trace one)
    # (i) for i != k: 224 d_i <= 225 d_k - 240|G_ij| <= 225 d_k  => dmax <= (225/224) dmin
    # (ii) dmin <= 1/3 (trace one), so range = dmax-dmin <= dmin/224 <= 1/672
    # (iii) |d_i - 1/3| <= (2/3) range <= 1/1008
    # (iv) 240|G_ij| <= 225 d_k - 224 d_i = d_k + 224(d_k - d_i) <= (1/3+1/1008) + 224*(1/672)
    rng_ = F(1, 3) / 224
    dev = F(2, 3) * rng_
    gbound = (F(1, 3) + dev + 224 * rng_) / 240
    assert rng_ == F(1, 672) and dev == F(1, 1008) and gbound == F(673, 241920) and gbound < F(1, 350)
    out['E3_box'] = dict(range=str(rng_), dev=str(dev), offdiag=str(gbound))
    # exact check of (iii): worst case over the ordering is d=(m, m, m+r) or (m, m+r, m+r)
    # with r <= m/224 and 3m+r = 1 or 3m+2r = 1; both give |d-1/3| <= 1/1008.
    for case in (1, 2):
        # maximal range r = m/224
        m = F(1) / (3 + F(case, 224))
        r = m / 224
        ds = [m] * (3 - case) + [m + r] * case
        assert sum(ds) == 1 and max(abs(d - F(1, 3)) for d in ds) <= F(1, 1008)

    # ---------------- E4 certificates and exact box negativity
    forms = set()
    for s in SEEDS:
        K0 = sym(s)
        for g in group:
            forms.add(congr(g, K0))
    forms = sorted(forms)
    out['E4_expanded_certificates'] = len(forms)
    worst = None
    for K in forms:
        # exact sup over box of tr(KG) = sum K_ii d_i + 2 sum_{i<j} K_ij G_ij
        sup = sum(K[i][i] * F(1, 3) + abs(K[i][i]) * F(1, 1008) for i in range(3))
        sup += sum(2 * abs(K[i][j]) * F(1, 350) for i, j in ((0, 1), (0, 2), (1, 2)))
        assert sup < 0, K
        # tighter bound with the actual 673/241920 (for information)
        r = sup / max(abs(K[i][j]) for i in range(3) for j in range(3))
        worst = r if worst is None or r > worst else worst
    out['E4_worst_normalized_sup'] = float(worst)

    # ---------------- weighted words (orbits of three representatives)
    reps = [((0, 0, 0, 0, 0), 2), ((0, 0, 1, 2, 1), 1), ((0, 1, 1, 2, 2), 1)]
    # representative index tuples refer to the ORIGINAL ordering of followup
    # (bases ordered (s,t) in product((-1,1),repeat=2), rays ordered as columns)
    fb = [((1, 0, 0), (0, 1, 0), (0, 0, 1))]
    for s, t in itertools.product((-1, 1), repeat=2):
        fb.append(tuple(canon((col[0], s * col[1], t * col[2])) for col in cols))
    weight = {}
    for idx, w in reps:
        word = frozenset(fb[x][i] for x, i in enumerate(idx))
        for g in group:
            img = frozenset(canon(matvec(g, a)) for a in word)
            assert sorted(basis_of[a] for a in img) == list(range(5))
            assert weight.setdefault(img, w) == w
    words = sorted(weight, key=lambda wd: sorted(wd))
    out['weighted_words'] = len(words)
    out['total_weight'] = sum(weight.values())
    assert len(words) == 39 and sum(weight.values()) == 42
    assert frozenset(special) in weight

    # ---------------- E5 eligible spaces per word (computed afresh)
    pair_lines = {}
    for a, b in itertools.combinations(rays, 2):
        L = canon(cross(a, b))
        pair_lines.setdefault(L, set()).update((a, b))
    lines = sorted(pair_lines)
    out['E5_distinct_pair_lines'] = len(lines)
    # sanity: the rays orthogonal to each line, recomputed exhaustively
    perp = {L: frozenset(a for a in rays if ip(L, a) == 0) for L in lines}
    assert all(len(perp[L]) >= 2 for L in lines)
    elig = {}
    for wd in words:
        E_lines = frozenset(L for L in lines if perp[L] & wd)
        E_planes = frozenset(wd)
        elig[wd] = (E_lines, E_planes)
    psd_sets = []
    for K in forms:
        pl = frozenset(L for L in lines if psd_line(K, L))
        pp = frozenset(a for a in rays if psd_plane(K, a))
        psd_sets.append((pl, pp))
    psd_sets = list(set(psd_sets))
    # also: no certificate is PSD on every eligible space of a single word
    # (otherwise single words could not be killed, contradicting the 5x11 witness)

    def separated(El, Ep):
        return any(El <= pl and Ep <= pp for pl, pp in psd_sets)

    for wd in words:
        assert not separated(*elig[wd]), 'a single word is separated (would contradict witness)'

    # ---------------- E6 DFS over the down-closed family of unseparated collections
    n = len(words)
    wts = [weight[wd] for wd in words]
    EL = [elig[wd][0] for wd in words]
    EP = [elig[wd][1] for wd in words]
    count_by_weight = {}
    maxw = 0
    witness_max = None
    cache = {}
    nodes = 0

    def sep_cached(El, Ep):
        key = (El, Ep)
        r = cache.get(key)
        if r is None:
            r = separated(El, Ep)
            cache[key] = r
        return r

    stack = [(-1, frozenset(lines), frozenset(rays), 0, ())]
    while stack:
        last, El, Ep, w, col = stack.pop()
        nodes += 1
        if col:
            count_by_weight[w] = count_by_weight.get(w, 0) + 1
            if w > maxw:
                maxw, witness_max = w, col
        for j in range(last + 1, n):
            El2, Ep2 = El & EL[j], Ep & EP[j]
            if not sep_cached(El2, Ep2):
                stack.append((j, El2, Ep2, w + wts[j], col + (j,)))
    out['E6_unseparated_collections_by_weight'] = {str(k): v for k, v in sorted(count_by_weight.items())}
    out['E6_cap'] = maxw
    out['E6_example_max_weight_collection'] = [sorted(words[j]) for j in witness_max]
    out['E6_dfs_nodes'] = nodes
    out['E6_distinct_eligible_sets_tested'] = len(cache)
    assert maxw == 4
    out['lower_bound'] = -(-42 // maxw)

    # negative control with seeds[:6]
    forms6 = set()
    for s in SEEDS[:6]:
        for g in group:
            forms6.add(congr(g, sym(s)))
    psd6 = list({(frozenset(L for L in lines if psd_line(K, L)),
                  frozenset(a for a in rays if psd_plane(K, a))) for K in forms6})

    def sep6(El, Ep):
        return any(El <= pl and Ep <= pp for pl, pp in psd6)
    maxw6 = 0
    stack = [(-1, frozenset(lines), frozenset(rays), 0)]
    while stack:
        last, El, Ep, w = stack.pop()
        maxw6 = max(maxw6, w)
        if maxw6 >= 5:
            break
        for j in range(last + 1, n):
            El2, Ep2 = El & EL[j], Ep & EP[j]
            if not sep6(El2, Ep2):
                stack.append((j, El2, Ep2, w + wts[j]))
    out['negative_control_seeds6_reaches_weight>=5'] = maxw6 >= 5
    assert maxw6 >= 5

    # ---------------- E7 consistency with the actual 5x11 construction
    if game_path is not None:
        game = json.loads(game_path.read_text())
        A = [[canon(tuple(o['vector'])) for o in setting] for setting in game['alice']]
        assert [frozenset(b) for b in A] == [frozenset(b) for b in fb]
        per_input = []
        tot = 0
        for y, setting in enumerate(game['bob']):
            vecs = [tuple(o['vector']) for o in setting]
            killed = [wd for wd in words if all(any(ip(v, a) == 0 for a in wd) for v in vecs)]
            kw = sum(weight[wd] for wd in killed)
            tot += kw
            El = frozenset(lines)
            Ep = frozenset(rays)
            for wd in killed:
                El &= elig[wd][0]
                Ep &= elig[wd][1]
            sep = separated(El, Ep) if killed else False
            per_input.append(dict(input=y, killed_weighted_words=len(killed), killed_weight=kw,
                                  separated_by_certificates=sep))
            assert not sep, 'certificate separates a collection killed by a REAL POVM: unsound'
            assert kw <= 4
        out['E7_construction_per_input'] = per_input
        out['E7_construction_total_killed_weight'] = tot

    # ---------------- N1 numerical real-part reduction with various Bob dimensions
    import numpy as np
    rng = np.random.default_rng(12345)
    worst_err = 0.0
    min_eig = 0.0
    for dB in (2, 4, 5):
        for trial in range(60):
            X = rng.normal(size=(3 * dB, 3 * dB + 2)) + 1j * rng.normal(size=(3 * dB, 3 * dB + 2))
            rho = X @ X.conj().T
            rho /= np.trace(rho).real
            nb = 6
            Ys = [rng.normal(size=(dB, dB)) + 1j * rng.normal(size=(dB, dB)) for _ in range(nb)]
            S = sum(Y.conj().T @ Y for Y in Ys)
            w_, U = np.linalg.eigh(S)
            Sm = U @ np.diag(w_ ** -0.5) @ U.conj().T
            Fs = [Sm @ Y.conj().T @ Y @ Sm for Y in Ys]
            R4 = rho.reshape(3, dB, 3, dB)
            Gsum = np.zeros((3, 3))
            for Fb in Fs:
                sig = np.einsum('ajbk,kj->ab', R4, Fb)
                R = sig.real
                Gsum += R
                min_eig = min(min_eig, np.linalg.eigvalsh(R).min())
                for a in rays:
                    va = np.array(a, float) / np.linalg.norm(a)
                    E = np.outer(va, va)
                    p = np.trace(np.kron(E, Fb) @ rho).real
                    worst_err = max(worst_err, abs(p - va @ R @ va))
            rhoA = np.einsum('ajbj->ab', R4)
            worst_err = max(worst_err, np.abs(Gsum - rhoA.real).max())
    out['N1_real_part_reduction_max_error_dB_2_4_5'] = worst_err
    out['N1_min_eigenvalue_of_real_parts'] = float(min_eig)
    print(json.dumps(out, indent=1))


if __name__ == '__main__':
    main()
