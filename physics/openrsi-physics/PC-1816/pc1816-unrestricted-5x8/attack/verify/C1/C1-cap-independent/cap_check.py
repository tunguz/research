#!/usr/bin/env python3
"""Independent exact re-check of claim C1-cap (adversarial verification).

Claim under test:
  The 42-weight certificate (13 seed matrices + their signed-permutation
  images; 39 weighted words of total weight 42) is tight: exactly 390
  weight-4 collections are unseparated, so the cap is exactly 4 and the
  bound is 11.  Negative control: with only the first 6 seeds, 216 minimal
  weight>=5 collections are unseparated.

Shares no code with followup/verify_real_analogue.py or
attack/povm/verify/lb_check.py.  Data read from followup/verify_real_analogue.py
(as literal data, re-typed here and cross-checked against that file's text):
the 13 seed matrices and the three representative words with weights (2,1,1)
given as index tuples into Astra's basis ordering.

Independent choices made here (vs the two earlier implementations):
  * plane a^perp is spanned by the two OTHER rays of a's own Alice basis
    (integer, mutually orthogonal); PSD on the plane <=> trace>=0 and det>=0 of
    the 2x2 Gram matrix in that basis (Astra: cross products with an axis and
    a>=0,b>=0,ab>=c^2; lb_check: projector P K P and all principal minors);
  * group = all 48 signed permutation matrices acting as K -> Q K Q^T,
    built as explicit matrices;
  * bit layout: planes first, then lines in a different order;
  * counts obtained by (A) brute force over all collections of a given
    weight, (B) depth-first enumeration of the whole downward-closed family of
    unseparated collections (a different algorithm), and (C) a MILP for the
    maximum unseparated weight (HiGHS; numerical solver, solution re-verified
    exactly);
  * physical cross-check: the collections excluded by each of the 11 Bob
    settings of followup/real-analogue-game.json must be unseparated
    (G = I/3 lies in the box); their weights are reported.

All counting / PSD logic uses Python integers (exact).  Floating point only in
the labelled MILP/LP cross-checks and in an eigenvalue sanity check.
"""
import itertools
import json
import os
import re
import sys
import time
from fractions import Fraction as Fr
from math import gcd

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, '..', '..', '..', '..'))
FOLLOWUP = os.path.join(ROOT, 'followup')

# ---------------------------------------------------------------- data (from followup/verify_real_analogue.py)
SEEDS = (
    (-2, 0, 1, -2, -2, 0), (-4, -1, 4, -2, 0, 0),
    (-2, 0, 1, -2, 0, 0), (-2, 0, 1, 0, 0, -1),
    (-1, 0, 0, -2, -1, -1), (-12, 0, 5, 0, -2, 0),
    (1, 501, -999, 500, 1000, -500), (1, -856, -70, -1000, 1000, 333),
    (1000, -998, -998, -749, 750, 1000), (150, -1000, 92, 223, -117, -266),
    (418, -1000, 1, -167, 417, 500), (450, -1000, 1, -199, 0, 154),
    (6671, -10000, -7488, 3927, -4706, 10000),
)  # entry order (K00, K11, K22, K01, K02, K12)  [Astra's PAIRS order]
REPS = (((0, 0, 0, 0, 0), 2), ((0, 0, 1, 2, 1), 1), ((0, 1, 1, 2, 2), 1))


def check_data_against_source():
    """Make sure the literal data above is what Astra's file contains."""
    src = open(os.path.join(FOLLOWUP, 'verify_real_analogue.py')).read()
    m = re.search(r'SEEDS = \((.*?)\n\)', src, re.S)
    nums = [int(x) for x in re.findall(r'-?\d+', m.group(1))]
    mine = [x for s in SEEDS for x in s]
    assert nums == mine, 'seed data mismatch'
    m2 = re.search(r'for indices, weight in \[(.*?)\]:', src, re.S)
    nums2 = [int(x) for x in re.findall(r'-?\d+', m2.group(1))]
    mine2 = [x for idx, w in REPS for x in list(idx) + [w]]
    assert nums2 == mine2, 'representative-word data mismatch'
    m3 = re.search(r"PAIRS = \(\(0, 0\), \(1, 1\), \(2, 2\), \(0, 1\), \(0, 2\), \(1, 2\)\)", src)
    assert m3, 'PAIRS order changed'
    return True


# ---------------------------------------------------------------- exact helpers
def prim(v):
    g = 0
    for c in v:
        g = gcd(g, abs(c))
    assert g > 0
    v = tuple(c // g for c in v)
    for c in v:
        if c:
            return v if c > 0 else tuple(-x for x in v)


def dot(u, v):
    return u[0] * v[0] + u[1] * v[1] + u[2] * v[2]


def cross(u, v):
    return (u[1] * v[2] - u[2] * v[1], u[2] * v[0] - u[0] * v[2], u[0] * v[1] - u[1] * v[0])


def qf(K, u, v):
    return sum(u[i] * K[i][j] * v[j] for i in range(3) for j in range(3))


def mat_from_seed(s):
    k00, k11, k22, k01, k02, k12 = s
    return ((k00, k01, k02), (k01, k11, k12), (k02, k12, k22))


def mm(A, B):
    return tuple(tuple(sum(A[i][k] * B[k][j] for k in range(3)) for j in range(3)) for i in range(3))


def tr_(A):
    return tuple(tuple(A[j][i] for j in range(3)) for i in range(3))


def apply(Q, v):
    return tuple(sum(Q[i][k] * v[k] for k in range(3)) for i in range(3))


def popcount(x):
    return bin(x).count('1')


# ---------------------------------------------------------------- configuration
def build():
    M = ((1, 2, 2), (2, 1, -2), (2, -2, 1))
    bases = [((1, 0, 0), (0, 1, 0), (0, 0, 1))]
    for s, t in itertools.product((-1, 1), repeat=2):      # Astra's ordering
        D = ((1, 0, 0), (0, s, 0), (0, 0, t))
        B = mm(D, M)
        bases.append(tuple(prim(tuple(B[i][j] for i in range(3))) for j in range(3)))  # columns
    for b in bases:
        for u, v in itertools.combinations(b, 2):
            assert dot(u, v) == 0
        assert len({dot(u, u) for u in b}) == 1
    rays = sorted({r for b in bases for r in b}, key=lambda r: (dot(r, r), r))
    assert len(rays) == 15
    basis_of = {r: i for i, b in enumerate(bases) for r in b}
    # plane a^perp spanned by the other two rays of its basis
    plane_span = {}
    for b in bases:
        for r in b:
            o = tuple(x for x in b if x != r)
            assert dot(o[0], r) == 0 and dot(o[1], r) == 0 and dot(o[0], o[1]) == 0
            plane_span[r] = o
    lines = sorted({prim(cross(u, v)) for u, v in itertools.combinations(rays, 2)},
                   key=lambda l: (-l[2], l[1], l[0]))       # deliberately different order
    # group: all 48 signed permutation matrices
    group = []
    for p in itertools.permutations(range(3)):
        for sg in itertools.product((-1, 1), repeat=3):
            Q = tuple(tuple(sg[i] if j == p[i] else 0 for j in range(3)) for i in range(3))
            img = {frozenset(prim(apply(Q, r)) for r in b) for b in bases}
            if img == {frozenset(b) for b in bases}:
                group.append(Q)
    return bases, rays, basis_of, plane_span, lines, group


def main():
    t0 = time.time()
    out = {'claim': 'C1-cap', 'notes': []}
    out['data_matches_followup_source'] = check_data_against_source()
    bases, rays, basis_of, plane_span, lines, group = build()
    out['rays'] = len(rays)
    out['lines'] = len(lines)
    out['group_order_preserving_configuration'] = len(group)
    assert len(lines) == 69 and len(group) == 48
    NP, NL = len(rays), len(lines)
    NS = NP + NL
    FULL = (1 << NS) - 1
    pbit = {r: i for i, r in enumerate(rays)}            # planes: bits 0..14
    lbit = {l: NP + i for i, l in enumerate(lines)}       # lines: bits 15..83

    # ---------------- weighted words: orbits of representatives
    weighted = {}
    for idx, wt in REPS:
        word = frozenset(bases[b][j] for b, j in enumerate(idx))
        assert sorted(basis_of[r] for r in word) == [0, 1, 2, 3, 4]
        for Q in group:
            img = frozenset(prim(apply(Q, r)) for r in word)
            assert sorted(basis_of[r] for r in img) == [0, 1, 2, 3, 4]
            if img in weighted:
                assert weighted[img] == wt
            weighted[img] = wt
    words = sorted(weighted, key=lambda w: (-weighted[w], sorted(w)))
    wts = [weighted[w] for w in words]
    out['weighted_words'] = len(words)
    out['total_weight'] = sum(wts)
    orbit_sizes = {}
    for idx, wt in REPS:
        word = frozenset(bases[b][j] for b, j in enumerate(idx))
        orbit_sizes[str(idx)] = len({frozenset(prim(apply(Q, r)) for r in word) for Q in group})
    out['orbit_sizes'] = orbit_sizes
    assert len(words) == 39 and sum(wts) == 42
    n2 = sum(1 for x in wts if x == 2)
    assert wts[:n2] == [2] * n2 and n2 == 3

    def elig(word):
        e = 0
        for r in word:
            e |= 1 << pbit[r]
        for l in lines:
            if any(dot(l, r) == 0 for r in word):
                e |= 1 << lbit[l]
        return e
    EL = [elig(w) for w in words]

    # ---------------- certificates
    def expand(seeds):
        forms = set()
        for s in seeds:
            K = mat_from_seed(s)
            for Q in group:
                forms.add(mm(mm(Q, K), tr_(Q)))
        return sorted(forms)

    def box_ok(K):
        # sup over |d_i-1/3|<=1/1008, |G_ij|<=1/350 of tr(KG) must be < 0
        ub = (Fr(K[0][0] + K[1][1] + K[2][2], 3) + Fr(abs(K[0][0]) + abs(K[1][1]) + abs(K[2][2]), 1008)
              + 2 * Fr(abs(K[0][1]) + abs(K[0][2]) + abs(K[1][2]), 350))
        return ub < 0

    def psd_mask(K):
        m = 0
        for r in rays:
            b, c = plane_span[r]
            p, q, x = qf(K, b, b), qf(K, c, c), qf(K, b, c)
            if p + q >= 0 and p * q - x * x >= 0:
                m |= 1 << pbit[r]
        for l in lines:
            if qf(K, l, l) >= 0:
                m |= 1 << lbit[l]
        return m

    def maximal(masks):
        ms = sorted(set(masks), key=popcount, reverse=True)
        keep = []
        for m in ms:
            if not any((m & k) == m for k in keep):
                keep.append(m)
        return keep

    forms_all = expand(SEEDS)
    forms_6 = expand(SEEDS[:6])
    out['expanded_matrices_all13'] = len(forms_all)
    out['expanded_matrices_first6'] = len(forms_6)
    out['box_negative_all13'] = all(box_ok(K) for K in forms_all)
    assert out['box_negative_all13']
    masks_all = maximal([psd_mask(K) for K in forms_all])
    masks_6 = maximal([psd_mask(K) for K in forms_6])
    out['maximal_distinct_masks_all13'] = len(masks_all)
    out['maximal_distinct_masks_first6'] = len(masks_6)

    # floating-point sanity check of the exact PSD masks (labelled numerical)
    try:
        import numpy as np
        mism = 0
        for K in forms_all:
            Kn = np.array(K, dtype=float)
            for r in rays:
                b, c = plane_span[r]
                Bm = np.array([b, c], dtype=float).T
                Bm = Bm / np.linalg.norm(Bm, axis=0)
                ev = np.linalg.eigvalsh(Bm.T @ Kn @ Bm).min()
                exact = None
                p, q, x = qf(K, b, b), qf(K, c, c), qf(K, b, c)
                exact = (p + q >= 0 and p * q - x * x >= 0)
                if abs(ev) > 1e-9 * max(1.0, abs(Kn).max()) and (ev >= 0) != exact:
                    mism += 1
        out['numerical_sanity_plane_psd_mismatches_away_from_boundary'] = mism
    except Exception as e:  # pragma: no cover
        out['numerical_sanity_plane_psd_mismatches_away_from_boundary'] = 'skipped: %r' % (e,)

    _cache = {}

    def separated(E, masks):
        key = (id(masks), E)
        r = _cache.get(key)
        if r is None:
            r = False
            for m in masks:
                if E & ~m == 0:
                    r = True
                    break
            _cache[key] = r
        return r

    W1 = [i for i in range(len(words)) if wts[i] == 1]
    W2 = [i for i in range(len(words)) if wts[i] == 2]

    def colls_of_weight(target):
        """All collections (sets of word indices) with total weight exactly target."""
        for k2 in range(0, len(W2) + 1):
            k1 = target - 2 * k2
            if k1 < 0:
                break
            for c2 in itertools.combinations(W2, k2):
                for c1 in itertools.combinations(W1, k1):
                    yield c2 + c1

    def minimal_ge5():
        """Collections of weight >= 5 all of whose proper subsets have weight <= 4."""
        for k2 in range(0, len(W2) + 1):
            for k1 in range(0, len(W1) + 1):
                w = 2 * k2 + k1
                if w < 5:
                    continue
                # minimal: removing any element drops weight to <= 4
                if k1 > 0 and w - 1 >= 5:
                    continue
                if k2 > 0 and w - 2 >= 5:
                    continue
                for c2 in itertools.combinations(W2, k2):
                    for c1 in itertools.combinations(W1, k1):
                        yield c2 + c1

    def Eof(col):
        E = FULL
        for i in col:
            E &= EL[i]
        return E

    # (A) brute force: weight exactly 4, full certificate list
    t = time.time()
    n4 = 0
    uns4 = []
    comp4 = {}
    for col in colls_of_weight(4):
        n4 += 1
        E = Eof(col)
        if not separated(E, masks_all):
            uns4.append(col)
            k = '%dxW2+%dxW1' % (sum(1 for i in col if wts[i] == 2), sum(1 for i in col if wts[i] == 1))
            comp4[k] = comp4.get(k, 0) + 1
    out['A_weight4_collections_total'] = n4
    out['A_weight4_unseparated_collections_all13'] = len(uns4)
    out['A_weight4_unseparated_by_composition'] = comp4
    out['A_weight4_unseparated_distinct_eligible_sets'] = len({Eof(c) for c in uns4})
    out['A_time_s'] = round(time.time() - t, 2)

    # brute force over all minimal weight>=5 collections, both lists
    t = time.time()
    nmin = 0
    bad_all = 0
    bad6 = []
    allE = set()
    comp_bad6 = {}
    for col in minimal_ge5():
        nmin += 1
        E = Eof(col)
        allE.add(E)
        if not separated(E, masks_all):
            bad_all += 1
        if not separated(E, masks_6):
            bad6.append((col, E))
            k = '%dxW2+%dxW1' % (sum(1 for i in col if wts[i] == 2), sum(1 for i in col if wts[i] == 1))
            comp_bad6[k] = comp_bad6.get(k, 0) + 1
    out['minimal_weight_ge5_collections_total'] = nmin
    out['minimal_weight_ge5_distinct_eligible_sets'] = len(allE)
    out['A_minimal_ge5_unseparated_collections_all13'] = bad_all
    out['A_minimal_ge5_unseparated_collections_first6'] = len(bad6)
    out['A_minimal_ge5_unseparated_distinct_eligible_sets_first6'] = len({E for _, E in bad6})
    out['A_minimal_ge5_unseparated_first6_by_composition'] = comp_bad6
    out['A_min5_time_s'] = round(time.time() - t, 2)

    # (B) DFS over the downward-closed family of unseparated nonempty collections
    def dfs_family(masks):
        hist = {}
        maxw = 0
        maximal_cols = []
        fam = []
        order = list(range(len(words)))

        def rec(start, col, E, w):
            nonlocal maxw
            ext = False
            for i in range(start, len(order)):
                E2 = E & EL[i]
                if not separated(E2, masks):
                    col2 = col + (i,)
                    w2 = w + wts[i]
                    fam.append((col2, E2, w2))
                    maxw = max(maxw, w2)
                    rec(i + 1, col2, E2, w2)
        rec(0, (), FULL, 0)
        for col, E, w in fam:
            hist[w] = hist.get(w, 0) + 1
        return fam, hist, maxw

    t = time.time()
    fam_all, hist_all, maxw_all = dfs_family(masks_all)
    out['B_unseparated_family_size_all13'] = len(fam_all)
    out['B_unseparated_histogram_by_weight_all13'] = {str(k): v for k, v in sorted(hist_all.items())}
    out['B_max_unseparated_weight_all13'] = maxw_all
    out['B_weight4_unseparated_collections_all13'] = hist_all.get(4, 0)
    famset = {c for c, _, _ in fam_all}
    # maximal unseparated collections
    maxi = [c for c, _, _ in fam_all
            if not any(tuple(sorted(c + (i,))) in famset for i in range(len(words)) if i not in c)]
    out['B_maximal_unseparated_collections_all13'] = len(maxi)
    out['B_maximal_by_weight_all13'] = {}
    for c in maxi:
        w = sum(wts[i] for i in c)
        out['B_maximal_by_weight_all13'][str(w)] = out['B_maximal_by_weight_all13'].get(str(w), 0) + 1
    out['B_time_all13_s'] = round(time.time() - t, 2)
    # consistency of A and B
    setA = {tuple(sorted(c)) for c in uns4}
    setB = {c for c, _, w in fam_all if w == 4}
    out['A_equals_B_weight4_sets'] = (setA == setB)

    t = time.time()
    fam_6, hist_6, maxw_6 = dfs_family(masks_6)
    out['B_unseparated_family_size_first6'] = len(fam_6)
    out['B_unseparated_histogram_by_weight_first6'] = {str(k): v for k, v in sorted(hist_6.items())}
    out['B_max_unseparated_weight_first6'] = maxw_6

    def is_minimal_ge5(col):
        w = sum(wts[i] for i in col)
        return w >= 5 and all(w - wts[i] <= 4 for i in col)
    mins6 = [(c, E) for c, E, w in fam_6 if is_minimal_ge5(c)]
    out['B_minimal_ge5_unseparated_collections_first6'] = len(mins6)
    out['B_minimal_ge5_unseparated_distinct_eligible_sets_first6'] = len({E for _, E in mins6})
    out['B_time_first6_s'] = round(time.time() - t, 2)
    out['A_equals_B_first6_minimal_sets'] = ({tuple(sorted(c)) for c, _ in bad6} == {tuple(sorted(c)) for c, _ in mins6})
    out['B_weight4_unseparated_collections_first6'] = hist_6.get(4, 0)

    # ---------------- physical cross-check with the 11-setting construction
    game = json.load(open(os.path.join(FOLLOWUP, 'real-analogue-game.json')))
    # Alice in the JSON must be our configuration
    jb = [frozenset(prim(tuple(e['vector'])) for e in s) for s in game['alice']]
    assert set(jb) == {frozenset(b) for b in bases}
    assert game['state'] == [[1, 0, 0], [0, 1, 0], [0, 0, 1]]
    phys = []
    covered = set()
    for y, setting in enumerate(game['bob']):
        vecs = [tuple(e['vector']) for e in setting if Fr(*e['weight']) > 0]
        # sum of effects must be I (exact)
        S = [[Fr(0)] * 3 for _ in range(3)]
        for e in setting:
            wv = Fr(*e['weight'])
            v = e['vector']
            for i in range(3):
                for j in range(3):
                    S[i][j] += wv * v[i] * v[j]
        assert all(S[i][j] == (1 if i == j else 0) for i in range(3) for j in range(3)), y
        exc = [k for k, w in enumerate(words) if all(any(dot(v, r) == 0 for r in w) for v in vecs)]
        covered |= set(exc)
        E = Eof(exc) if exc else FULL
        # every Bob vector must lie in an eligible space of the excluded collection
        okvec = True
        for v in vecs:
            inside = False
            for r in rays:
                if (E >> pbit[r]) & 1 and dot(v, r) == 0:
                    inside = True
            for l in lines:
                if (E >> lbit[l]) & 1 and prim(v) == l:
                    inside = True
            okvec &= inside
        phys.append({'bob_setting': y, 'outcomes': len(vecs), 'excluded_weighted_words': len(exc),
                     'excluded_weight': sum(wts[k] for k in exc),
                     'unseparated_all13': (not separated(E, masks_all)) if exc else None,
                     'all_bob_vectors_in_eligible_spaces': okvec})
    out['construction_cross_check'] = phys
    out['construction_covers_all_39_weighted_words'] = (len(covered) == len(words))
    out['construction_weights_sum'] = sum(p['excluded_weight'] for p in phys)

    # ---------------- (C) MILP for the max unseparated weight (numerical solver, exact re-check)
    try:
        import numpy as np
        from scipy.optimize import milp, LinearConstraint, Bounds

        def milp_cap(masks):
            nw, ns = len(words), NS
            nv = nw + ns
            rows, lo, hi = [], [], []
            for s in range(ns):
                for k in range(nw):
                    if not (EL[k] >> s) & 1:
                        r = np.zeros(nv)
                        r[nw + s] = 1
                        r[k] = 1
                        rows.append(r); lo.append(-np.inf); hi.append(1)
            for m in masks:
                r = np.zeros(nv)
                for s in range(ns):
                    if not (m >> s) & 1:
                        r[nw + s] = 1
                rows.append(r); lo.append(1); hi.append(np.inf)
            r = np.zeros(nv); r[:nw] = 1
            rows.append(r); lo.append(1); hi.append(np.inf)   # nonempty
            c = np.zeros(nv); c[:nw] = -np.array(wts, dtype=float)
            res = milp(c, constraints=LinearConstraint(np.array(rows), lo, hi),
                       integrality=np.ones(nv), bounds=Bounds(0, 1))
            x = [k for k in range(nw) if res.x[k] > 0.5]
            Ex = Eof(x)
            return -res.fun, x, (not separated(Ex, masks)), sum(wts[k] for k in x)
        v, x, uns, w = milp_cap(masks_all)
        out['C_milp_max_unseparated_weight_all13'] = {'objective': v, 'solution_weight': w,
                                                       'solution_exactly_unseparated': uns}
        v, x, uns, w = milp_cap(masks_6)
        out['C_milp_max_unseparated_weight_first6'] = {'objective': v, 'solution_weight': w,
                                                        'solution_exactly_unseparated': uns}

        # fractional / integral cover of the 39 words by maximal unseparated collections (all13)
        from scipy.optimize import linprog
        A = np.zeros((len(words), len(maxi)))
        for j, c in enumerate(maxi):
            for i in c:
                A[i, j] = 1
        lp = linprog(np.ones(len(maxi)), A_ub=-A, b_ub=-np.ones(len(words)), bounds=(0, None), method='highs')
        ip = milp(np.ones(len(maxi)), constraints=LinearConstraint(A, 1, np.inf),
                  integrality=np.ones(len(maxi)), bounds=Bounds(0, 1))
        out['C_fractional_cover_number_39words_all13'] = lp.fun
        out['C_integral_cover_number_39words_all13'] = ip.fun
    except Exception as e:  # pragma: no cover
        out['C_milp'] = 'failed: %r' % (e,)

    # exact boundary statistics of the PSD-on-plane test (det == 0 cases handled exactly)
    zero_det = 0
    for K in forms_all:
        for r in rays:
            b, c = plane_span[r]
            p, q, x = qf(K, b, b), qf(K, c, c), qf(K, b, c)
            if p * q - x * x == 0:
                zero_det += 1
    out['plane_tests_with_exactly_zero_det_all13'] = zero_det
    zero_line = sum(1 for K in forms_all for l in lines if qf(K, l, l) == 0)
    out['line_tests_with_exactly_zero_value_all13'] = zero_line

    def wjson(i):
        return {'weight': wts[i], 'rays': sorted(list(r) for r in words[i])}
    lists = {
        'words': [wjson(i) for i in range(len(words))],
        'weight4_unseparated_all13': [list(c) for c in sorted(setA)],
        'minimal_ge5_unseparated_first6': sorted(list(c) for c, _ in bad6),
        'construction_excluded_word_indices': [
            [k for k, w in enumerate(words)
             if all(any(dot(tuple(e['vector']), r) == 0 for r in w) for e in st)]
            for st in game['bob']],
    }
    json.dump(lists, open(os.path.join(HERE, 'logs', 'cap_check_lists.json'), 'w'))
    out['total_time_s'] = round(time.time() - t0, 2)
    json.dump(out, open(os.path.join(HERE, 'logs', 'cap_check.json'), 'w'), indent=1)
    print(json.dumps(out, indent=1))


if __name__ == '__main__':
    main()
