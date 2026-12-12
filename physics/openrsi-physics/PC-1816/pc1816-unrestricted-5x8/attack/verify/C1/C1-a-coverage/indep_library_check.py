#!/usr/bin/env python3
"""C1-a adversarial completeness check (third, solver-free code path).

Claim under test: at Phi_3 with BOTH parties restricted to rank-one projective
measurements in the orthonormal bases formed by the 57 rays with coordinates in
{0} U mu_6, no rectangle with product <= 44 admits a game; 5x9 does.

Independence from lib_check.py and followup/check_eisenstein_products.py:
  * exact arithmetic in Q(sqrt(-3)): pairs of Fractions (a, b) = a + b sqrt(-3);
    zeta = exp(i pi/3) = 1/2 + (1/2) sqrt(-3); powers by multiplication (no table);
  * rays: all 342 nonzero vectors in ({0} U mu_6)^3, deduplicated by EXACT
    vanishing of all 2x2 minors (projective equality), no phase-fixing rule;
  * bases: every triple of pairwise Hermitian-orthogonal rays (exhaustive);
  * physical cross-party zero test at Phi_3: P(a,b|x,y) = |alpha^T beta|^2/3,
    i.e. bilinear alpha^T beta = 0, exact;
  * blocked test: depth-first search with pruning for an Alice word that survives
    all 22 Bob bases; every such word is turned into an explicit classical
    strategy (Alice word + one Bob outcome per library basis) and re-verified
    against the exact zero matrix;
  * unblocked subsets: all words enumerated, exclusion sets recomputed from the
    exact matrix, and the minimum hitting set is found by BRUTE FORCE over all
    Bob subsets of size k = 1, 2, ... (no SAT, no MILP, no DFS heuristics).
  * positive control: every 5x9 cover found is turned into the full game and its
    classical value is recomputed by brute force over all Alice words with exact
    probabilities (Fractions); probabilities are checked to sum to 1.

Usage: python -B indep_library_check.py OUT.json
"""
import itertools
import json
import sys
import time
from fractions import Fraction as F

import numpy as np


# ---------- exact arithmetic in Q(sqrt(-3)) ----------
def add(x, y):
    return (x[0] + y[0], x[1] + y[1])


def mul(x, y):
    return (x[0] * y[0] - 3 * x[1] * y[1], x[0] * y[1] + x[1] * y[0])


def cj(x):
    return (x[0], -x[1])


def norm2(x):  # |x|^2 for x = a + b sqrt(-3)
    return x[0] * x[0] + 3 * x[1] * x[1]


ZERO = (F(0), F(0))
ONE = (F(1), F(0))
ZETA = (F(1, 2), F(1, 2))
POW = [ONE]
for _ in range(5):
    POW.append(mul(POW[-1], ZETA))
assert mul(POW[5], ZETA) == ONE and POW[3] == (F(-1), F(0)) and len(set(POW)) == 6
ALPHABET = [ZERO] + POW


def is_zero(x):
    return x[0] == 0 and x[1] == 0


def herm(u, v):
    s = ZERO
    for a, b in zip(u, v):
        s = add(s, mul(cj(a), b))
    return s


def bil(u, v):
    s = ZERO
    for a, b in zip(u, v):
        s = add(s, mul(a, b))
    return s


def proportional(u, v):
    for i, j in ((0, 1), (0, 2), (1, 2)):
        m = add(mul(u[i], v[j]), mul((-u[j][0], -u[j][1]), v[i]))
        if not is_zero(m):
            return False
    return True


def build():
    vecs = [v for v in itertools.product(ALPHABET, repeat=3) if any(not is_zero(c) for c in v)]
    assert len(vecs) == 342
    reps = []
    for v in vecs:
        if not any(proportional(v, w) for w in reps):
            reps.append(v)
    n = len(reps)
    # each class must contain exactly 6 of the 342 vectors (global mu_6 phase)
    sizes = [sum(proportional(v, w) for v in vecs) for w in reps]
    HZ = [[is_zero(herm(reps[i], reps[j])) for j in range(n)] for i in range(n)]
    BZ = [[is_zero(bil(reps[i], reps[j])) for j in range(n)] for i in range(n)]
    bases = [t for t in itertools.combinations(range(n), 3)
             if HZ[t[0]][t[1]] and HZ[t[0]][t[2]] and HZ[t[1]][t[2]]]
    return vecs, reps, sizes, HZ, BZ, bases


def main(out_path):
    t0 = time.time()
    vecs, R, sizes, HZ, BZ, B = build()
    n, nb = len(R), len(B)
    rep = {'n_vectors': len(vecs), 'n_rays': n, 'class_sizes': sorted(set(sizes)),
           'n_bases': nb}
    assert n == 57 and set(sizes) == {6} and nb == 22, rep
    # symmetry / closure facts
    rep['bilinear_zero_symmetric'] = all(BZ[i][j] == BZ[j][i] for i in range(n) for j in range(n))
    conj_idx = []
    for v in R:
        cv = tuple(cj(c) for c in v)
        js = [j for j, w in enumerate(R) if proportional(cv, w)]
        assert len(js) == 1
        conj_idx.append(js[0])
    rep['library_closed_under_conjugation'] = all(
        tuple(sorted(conj_idx[i] for i in t)) in set(B) for t in B)
    rep['every_ray_in_some_basis'] = sorted(set(i for t in B for i in t)) == list(range(n))
    # bases are genuine orthonormal bases of C^3 (three nonzero, pairwise orthogonal)
    rep['basis_type_counts'] = {}
    for t in B:
        key = tuple(sorted(sum(not is_zero(c) for c in R[i]) for i in t))
        rep['basis_type_counts'][str(key)] = rep['basis_type_counts'].get(str(key), 0) + 1

    # compat bitmask: bit 3*y+b set iff alpha_r^T beta_{y,b} != 0
    cm = []
    for r in range(n):
        m = 0
        for y, t in enumerate(B):
            for b in range(3):
                if not BZ[r][t[b]]:
                    m |= 1 << (3 * y + b)
        cm.append(m)
    FULL = (1 << (3 * nb)) - 1
    G = sum(1 << (3 * y) for y in range(nb))

    def alive(m):
        return ((m | (m >> 1) | (m >> 2)) & G) == G

    def find_survivor(settings):
        stack = [(0, FULL, ())]
        while stack:
            i, m, word = stack.pop()
            if i == len(settings):
                return word
            for r in reversed(settings[i]):
                m2 = m & cm[r]
                if alive(m2):
                    stack.append((i + 1, m2, word + (r,)))
        return None

    def verify_classical_strategy(word):
        """Explicit Bob outcome per library basis compatible with the whole word,
        checked against the exact matrix BZ (not the bitmasks)."""
        resp = []
        for y, t in enumerate(B):
            ok = [b for b in range(3) if all(not BZ[r][t[b]] for r in word)]
            if not ok:
                return None
            resp.append(ok[0])
        return resp

    def exclusion_sets(settings):
        """For every Alice word: set (22-bit int) of library bases that exclude it."""
        out = []
        for word in itertools.product(*settings):
            s = 0
            for y, t in enumerate(B):
                if all(any(BZ[r][t[b]] for r in word) for b in range(3)):
                    s |= 1 << y
            out.append(s)
        return out

    combo_cache = {}

    def combos(k):
        if k not in combo_cache:
            combo_cache[k] = np.array([sum(1 << y for y in c)
                                       for c in itertools.combinations(range(nb), k)], dtype=np.int64)
        return combo_cache[k]

    def min_cover_bruteforce(clauses, kmax):
        cl = sorted(set(clauses), key=lambda c: bin(c).count('1'))
        assert all(c != 0 for c in cl)
        for k in range(1, kmax + 1):
            arr = combos(k)
            for c in cl:
                arr = arr[(arr & c) != 0]
                if arr.size == 0:
                    break
            if arr.size:
                return k, int(arr.size), int(arr[0])
        return None, 0, None

    shapes = [(1, 22), (2, 22), (3, 14), (4, 11), (5, 8), (6, 7), (5, 9), (6, 9)]
    rep['shapes'] = []
    per_size = {}   # a -> (n_subsets, n_blocked, {S: (k, ncov, first, ex)}, seconds)
    for a in sorted(set(a for a, _ in shapes)):
        ts = time.time()
        nsub = nblk = 0
        unb = {}
        for S in itertools.combinations(range(nb), a):
            nsub += 1
            settings = [B[x] for x in S]
            w = find_survivor(settings)
            if w is not None:
                resp = verify_classical_strategy(w)
                assert resp is not None, (S, w)   # explicit perfect classical strategy
                assert all(any(r == q for q in B[x]) for r, x in zip(w, S))
                nblk += 1
                continue
            ex = exclusion_sets(settings)
            assert len(ex) == 3 ** a and all(e != 0 for e in ex), S  # DFS completeness cross-check
            k, ncov, first = min_cover_bruteforce(ex, 10)
            assert k is not None
            unb[S] = (k, ncov, first, ex)
        per_size[a] = (nsub, nblk, unb, round(time.time() - ts, 2))
        print(json.dumps({'alice_size': a, 'subsets': nsub, 'blocked': nblk, 'unblocked': len(unb),
                          'seconds': per_size[a][3]}), flush=True)
    for a, budget in shapes:
        nsub, nblk, unb, secs = per_size[a]
        hist = {}
        covers_within_budget = []
        for S, (k, ncov, first, ex) in unb.items():
            hist[k] = hist.get(k, 0) + 1
            if k <= budget:
                bob = [y for y in range(nb) if (first >> y) & 1]
                assert all(any((e >> y) & 1 for y in bob) for e in ex)
                covers_within_budget.append({'alice': list(S), 'bob_min_cover': bob,
                                             'min_cover_size': k, 'n_min_covers': ncov})
        rec = {'shape': [a, budget], 'alice_subsets': nsub, 'blocked_with_verified_classical_strategy': nblk,
               'unblocked': len(unb), 'min_cover_histogram_bruteforce': {str(k): v for k, v in sorted(hist.items())},
               'covers_with_at_most_budget': len(covers_within_budget),
               'cover_examples': covers_within_budget[:5], 'seconds_for_alice_size': secs}
        if a in (5, 6):
            rec['unblocked_subsets'] = [list(S) for S in unb]
        print(json.dumps({k: v for k, v in rec.items() if k != 'unblocked_subsets'}), flush=True)
        rep['shapes'].append(rec)
        json.dump(rep, open(out_path, 'w'), indent=1)

    # ---------- positive control: full game, exact probabilities, brute-force classical value ----------
    def prob(r, s):
        z = bil(R[r], R[s])
        nr = sum(norm2(c) for c in R[r])
        ns = sum(norm2(c) for c in R[s])
        return norm2(z) / (3 * nr * ns)

    pc = []
    for rec in rep['shapes']:
        if rec['shape'] != [5, 9]:
            continue
        for ex in rec['cover_examples']:
            A = [B[x] for x in ex['alice']]
            Bob = [B[y] for y in ex['bob_min_cover']]
            sums_ok = True
            V = {}
            for xi, ab in enumerate(A):
                for yi, bb in enumerate(Bob):
                    tot = F(0)
                    for ai, r in enumerate(ab):
                        for bi, s in enumerate(bb):
                            p = prob(r, s)
                            tot += p
                            V[(xi, yi, ai, bi)] = p > 0
                    sums_ok &= (tot == 1)
            # classical: does any Alice word admit a Bob response for every y?
            winning_words = 0
            for word in itertools.product(range(3), repeat=len(A)):
                if all(any(all(V[(xi, yi, word[xi], bi)] for xi in range(len(A))) for bi in range(3))
                       for yi in range(len(Bob))):
                    winning_words += 1
            # drop each Bob setting: game must become classically winnable (min cover 9)
            drop_winnable = []
            for drop in range(len(Bob)):
                ys = [yi for yi in range(len(Bob)) if yi != drop]
                ww = sum(1 for word in itertools.product(range(3), repeat=len(A))
                         if all(any(all(V[(xi, yi, word[xi], bi)] for xi in range(len(A))) for bi in range(3))
                                for yi in ys))
                drop_winnable.append(ww)
            pc.append({'alice': ex['alice'], 'bob': ex['bob_min_cover'],
                       'probabilities_sum_to_1_on_all_45_pairs': sums_ok,
                       'accepted_cells': sum(V.values()), 'total_cells': len(V),
                       'classically_winning_alice_words': winning_words,
                       'winning_words_after_dropping_each_bob_setting': drop_winnable})
    rep['positive_control_5x9'] = pc
    print(json.dumps({'positive_control_5x9': pc}), flush=True)

    # ---------- shape reduction bookkeeping ----------
    rects = [(1, 22), (2, 22), (3, 14), (4, 11), (5, 8), (6, 7)]
    missing = []
    for p in range(1, 45):
        for a in range(1, p + 1):
            if p % a:
                continue
            b = p // a
            lo, hi = min(a, b), min(max(a, b), nb)  # party swap; distinct Bob bases <= 22
            if not any(lo == ra and hi <= rb for ra, rb in rects):
                missing.append((a, b))
    rep['products_le_44_not_in_a_checked_rectangle'] = missing
    rep['total_seconds'] = round(time.time() - t0, 2)
    json.dump(rep, open(out_path, 'w'), indent=1)
    print(json.dumps({k: rep[k] for k in rep if k not in ('shapes', 'positive_control_5x9')}), flush=True)


if __name__ == '__main__':
    main(sys.argv[1])
