#!/usr/bin/env python3
"""C1-cap audit: independent exact recount of the 'cap' claims for the 42-weight
certificate of followup/verify_real_analogue.py (real analogue of Cabello's
five settings).

Claim under test:
  * exactly 390 weight-4 collections of weighted words are unseparated
    (13 seeds), so the certificate's cap is exactly 4 and it proves 11, no more;
  * with only the first 6 seeds, 216 minimal weight>=5 collections are
    unseparated, and Astra's assertion fires ('... permits weight 5').

Integer arithmetic only.  Data taken from followup/ as *certificate data*: the 13
seed matrices and the 3 representative words (Astra's index form).  Everything
else is rebuilt here with set-of-labels representations (no bitmasks):
  * configuration, 48-element signed permutation group (brute force);
  * word orbits; eligible sets as frozensets of labelled spaces
    ('L', line) / ('P', ray);
  * PSD-on-plane test via the 2x2 Gram matrix in a NON-orthogonal integer basis
    of a-perp (two independent vectors among a x e_i);
  * generic subset enumeration (no hand-coded collection types) and a DFS over
    the downward-closed family of unseparated collections (full weight profile).
Physical consistency check: every Bob setting of followup/real-analogue-game.json
(G = I/3, inside the box) must exclude an UNSEPARATED sub-collection of the 39
words of weight <= 4.
"""
import itertools
import json
import sys
import time
from fractions import Fraction as Fr
from math import gcd
from pathlib import Path

FOLLOWUP = Path('/Users/tunguz/Research/physics/openrsi-physics/PC-1816/'
                'pc1816-unrestricted-5x8/followup')

SEEDS = (   # (K00, K11, K22, K01, K02, K12), copied from followup/verify_real_analogue.py
    (-2, 0, 1, -2, -2, 0), (-4, -1, 4, -2, 0, 0),
    (-2, 0, 1, -2, 0, 0), (-2, 0, 1, 0, 0, -1),
    (-1, 0, 0, -2, -1, -1), (-12, 0, 5, 0, -2, 0),
    (1, 501, -999, 500, 1000, -500), (1, -856, -70, -1000, 1000, 333),
    (1000, -998, -998, -749, 750, 1000), (150, -1000, 92, 223, -117, -266),
    (418, -1000, 1, -167, 417, 500), (450, -1000, 1, -199, 0, 154),
    (6671, -10000, -7488, 3927, -4706, 10000),
)
REPS = [((0, 0, 0, 0, 0), 2), ((0, 0, 1, 2, 1), 1), ((0, 1, 1, 2, 2), 1)]


def canon(v):
    g = 0
    for c in v:
        g = gcd(g, abs(c))
    assert g > 0, v
    v = tuple(c // g for c in v)
    first = next(c for c in v if c != 0)
    return v if first > 0 else tuple(-c for c in v)


def dot(a, b):
    return a[0] * b[0] + a[1] * b[1] + a[2] * b[2]


def cross(a, b):
    return (a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0])


def quad(K, u, v):
    return sum(u[i] * K[i][j] * v[j] for i in range(3) for j in range(3))


# ---------------- configuration
ROT = ((1, 2, 2), (2, 1, -2), (2, -2, 1))
BASES = [((1, 0, 0), (0, 1, 0), (0, 0, 1))]
for s, t in itertools.product((-1, 1), repeat=2):
    BASES.append(tuple(canon((x, s * y, t * z)) for x, y, z in ROT))
RAYS = [r for b in BASES for r in b]
assert len(set(RAYS)) == 15
for b in BASES:
    for u, v in itertools.combinations(b, 2):
        assert dot(u, v) == 0
BASIS_OF = {r: x for x, b in enumerate(BASES) for r in b}
BASIS_SETS = {frozenset(b) for b in BASES}


def act(g, v):
    p, sg = g
    return canon(tuple(sg[i] * v[p[i]] for i in range(3)))


GROUP = []
for p in itertools.permutations(range(3)):
    for sg in itertools.product((-1, 1), repeat=3):
        g = (p, sg)
        if all(frozenset(act(g, v) for v in b) in BASIS_SETS for b in BASES):
            GROUP.append(g)


def conj(K, g):
    p, sg = g
    return tuple(tuple(sg[i] * sg[j] * K[p[i]][p[j]] for j in range(3)) for i in range(3))


def kmat(s):
    k00, k11, k22, k01, k02, k12 = s
    return ((k00, k01, k02), (k01, k11, k12), (k02, k12, k22))


# ---------------- weighted words
def word_rays(idx):
    return frozenset(BASES[x][i] for x, i in enumerate(idx))


WEIGHT = {}
ORBIT_SIZES = []
for idx, wt in REPS:
    orb = set()
    for g in GROUP:
        img = frozenset(act(g, a) for a in word_rays(idx))
        assert sorted(BASIS_OF[a] for a in img) == [0, 1, 2, 3, 4]
        assert WEIGHT.setdefault(img, wt) == wt
        orb.add(img)
    ORBIT_SIZES.append(len(orb))
WORDS = sorted(WEIGHT, key=lambda w: (WEIGHT[w], sorted(w)))
WT = [WEIGHT[w] for w in WORDS]

# ---------------- spaces and eligibility
LINES = sorted({canon(cross(a, b)) for a, b in itertools.combinations(RAYS, 2)})
SPACES = [('L', L) for L in LINES] + [('P', a) for a in RAYS]
ELIG = []
for w in WORDS:
    e = {('L', L) for L in LINES if any(dot(L, a) == 0 for a in w)}
    e |= {('P', a) for a in w}
    ELIG.append(frozenset(e))


def plane_basis(a):
    cands = [cross(a, e) for e in ((1, 0, 0), (0, 1, 0), (0, 0, 1))]
    for u, v in itertools.combinations(cands, 2):
        if any(cross(u, v)):
            assert dot(u, a) == 0 and dot(v, a) == 0
            return u, v
    raise AssertionError(a)


def psd_on(K, space):
    kind, x = space
    if kind == 'L':
        return quad(K, x, x) >= 0
    u, v = plane_basis(x)          # non-orthogonal basis of x-perp
    m00, m11, m01 = quad(K, u, u), quad(K, v, v), quad(K, u, v)
    return m00 >= 0 and m11 >= 0 and m00 * m11 - m01 * m01 >= 0


def box_upper_bound(K):
    # exact sup of tr(KG) over |d_i-1/3|<=1/1008, |G_ij|<=1/350 (trace not used for d-dev)
    return (Fr(sum(K[i][i] for i in range(3)), 3) + Fr(sum(abs(K[i][i]) for i in range(3)), 1008)
            + Fr(2, 350) * sum(abs(K[i][j]) for i, j in ((0, 1), (0, 2), (1, 2))))


def certificate(seeds):
    forms = sorted({conj(kmat(s), g) for s in seeds for g in GROUP})
    for K in forms:
        assert box_upper_bound(K) < 0, K
    psd_sets = {frozenset(sp for sp in SPACES if psd_on(K, sp)) for K in forms}
    maximal = [S for S in psd_sets if not any(S < T for T in psd_sets)]
    return forms, psd_sets, maximal


class Sep:
    def __init__(self, maximal):
        self.maximal = maximal
        self.memo = {}

    def __call__(self, E):
        r = self.memo.get(E)
        if r is None:
            r = any(E <= S for S in self.maximal)
            self.memo[E] = r
        return r


def E_of(col):
    E = ELIG[col[0]]
    for i in col[1:]:
        E = E & ELIG[i]
    return E


def weight_exact(sep, target):
    n = uns = 0
    uniq = set()
    for k in range(1, target + 1):
        for col in itertools.combinations(range(len(WORDS)), k):
            if sum(WT[i] for i in col) != target:
                continue
            n += 1
            E = E_of(col)
            if not sep(E):
                uns += 1
                uniq.add(E)
    return n, uns, len(uniq)


def minimal_ge5(sep):
    n = uns = 0
    uniq_all, uniq_uns = set(), set()
    for k in range(1, 6):
        for col in itertools.combinations(range(len(WORDS)), k):
            w = sum(WT[i] for i in col)
            if w < 5 or any(w - WT[i] >= 5 for i in col):
                continue
            n += 1
            E = E_of(col)
            uniq_all.add(E)
            if not sep(E):
                uns += 1
                uniq_uns.add(E)
    return n, len(uniq_all), uns, len(uniq_uns)


def profile(sep):
    """DFS over the downward-closed family of unseparated collections."""
    counts = {}
    best = (0, ())
    full = frozenset(SPACES)
    assert not sep(full)
    stack = [((), full, 0)]
    while stack:
        col, E, w = stack.pop()
        counts[w] = counts.get(w, 0) + 1
        if w > best[0]:
            best = (w, col)
        start = col[-1] + 1 if col else 0
        for j in range(start, len(WORDS)):
            E2 = E & ELIG[j]
            if not sep(E2):
                stack.append((col + (j,), E2, w + WT[j]))
    return {str(k): counts[k] for k in sorted(counts)}, best


def physical_check(sep):
    game = json.loads((FOLLOWUP / 'real-analogue-game.json').read_text())
    assert game['state'] == [[1, 0, 0], [0, 1, 0], [0, 0, 1]]
    alice = [[tuple(o['vector']) for o in s] for s in game['alice']]
    assert [[canon(v) for v in s] for s in alice] == [list(b) for b in BASES]
    rows = []
    covered = set()
    for y, setting in enumerate(game['bob']):
        vecs = [tuple(o['vector']) for o in setting]
        wts = [Fr(*o['weight']) for o in setting]
        for i in range(3):
            for j in range(3):
                assert sum(wv * v[i] * v[j] for v, wv in zip(vecs, wts)) == (i == j)
        excl = [k for k, w in enumerate(WORDS) if all(any(dot(v, a) == 0 for a in w) for v in vecs)]
        # every component must lie in an eligible space of the excluded collection
        if excl:
            E = E_of(tuple(excl))
            for v in vecs:
                perp = [a for a in RAYS if dot(v, a) == 0]
                if len(perp) >= 2:
                    assert ('L', canon(v)) in E or not perp
                elif len(perp) == 1:
                    assert ('P', perp[0]) in E
            unsep = not sep(E)
        else:
            unsep = True
        covered |= set(excl)
        rows.append(dict(bob_setting=y, outcomes=len(vecs), excluded_words=len(excl),
                         excluded_weight=sum(WT[k] for k in excl), unseparated=unsep))
    return rows, len(covered)


def cross_check_masks(forms):
    """Not independent: compare PSD masks with Astra's and lb_check's predicates."""
    sys.path.insert(0, str(FOLLOWUP))
    import verify_real_analogue as V
    sys.path.insert(0, '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/'
                       'pc1816-unrestricted-5x8/attack/povm/verify')
    import lb_check as LB
    bad = 0
    for K in forms:
        k6 = (K[0][0], K[1][1], K[2][2], K[0][1], K[0][2], K[1][2])
        for sp in SPACES:
            mine = psd_on(K, sp)
            if sp[0] == 'L':
                a = V.positive_on((sp[1],), k6)
                b = LB.psd_on_line(K, sp[1])
            else:
                a = V.positive_on(V.plane(sp[1]), k6)
                b = LB.psd_on_plane(K, sp[1])
            bad += (mine != a) + (mine != b)
    return bad


def main():
    t0 = time.time()
    out = {'group_order': len(GROUP), 'orbit_sizes': ORBIT_SIZES, 'weighted_words': len(WORDS),
           'total_weight': sum(WT), 'lines': len(LINES), 'spaces': len(SPACES)}
    assert len(GROUP) == 48 and len(WORDS) == 39 and sum(WT) == 42 and len(LINES) == 69
    # lb_check's ray-set representatives must be in the same orbits
    lbreps = [frozenset([(1, 0, 0), (1, -2, -2), (1, -2, 2), (1, 2, -2), (1, 2, 2)]),
              frozenset([(1, 0, 0), (1, -2, -2), (2, -1, -2), (2, -2, -1), (2, 1, -2)]),
              frozenset([(1, 0, 0), (2, -1, 2), (2, -1, -2), (2, -2, -1), (2, -2, 1)])]
    out['lb_check_reps_weights'] = [WEIGHT.get(r) for r in lbreps]
    # every singleton must be unseparated (else no perfect game could exist)
    for label, seeds in (('all13', SEEDS), ('first6', SEEDS[:6])):
        forms, psd_sets, maximal = certificate(seeds)
        sep = Sep(maximal)
        res = {'expanded_matrices': len(forms), 'distinct_psd_sets': len(psd_sets),
               'maximal_psd_sets': len(maximal)}
        res['singletons_unseparated'] = sum(not sep(ELIG[i]) for i in range(len(WORDS)))
        n4, u4, d4 = weight_exact(sep, 4)
        res['weight4_collections'] = n4
        res['weight4_unseparated_collections'] = u4
        res['weight4_unseparated_distinct_eligible_sets'] = d4
        n5, d5all, u5, d5 = minimal_ge5(sep)
        res['minimal_weight_ge5_collections'] = n5
        res['minimal_weight_ge5_distinct_eligible_sets'] = d5all
        res['minimal_weight_ge5_unseparated_collections'] = u5
        res['minimal_weight_ge5_unseparated_distinct_eligible_sets'] = d5
        prof, best = profile(sep)
        res['unseparated_collections_by_weight'] = prof
        res['cap_max_unseparated_weight'] = best[0]
        res['cap_witness_collection'] = [sorted(WORDS[i]) for i in best[1]]
        res['counting_lower_bound'] = -(-sum(WT) // best[0])
        if label == 'all13':
            res['mask_disagreements_vs_astra_and_lbcheck'] = cross_check_masks(forms)
            rows, ncov = physical_check(sep)
            res['construction_settings'] = rows
            res['construction_words_covered'] = ncov
            res['construction_max_excluded_weight'] = max(r['excluded_weight'] for r in rows)
            res['construction_all_unseparated'] = all(r['unseparated'] for r in rows)
        out[label] = res
        print(label, 'done', round(time.time() - t0, 1), 's', file=sys.stderr, flush=True)
    out['seconds'] = round(time.time() - t0, 1)
    print(json.dumps(out, indent=1, default=str))


if __name__ == '__main__':
    main()
