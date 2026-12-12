#!/usr/bin/env python3
"""Does the scope limitation have teeth?  (C1-a-scope, Alice = 4 library bases, Phi_3)

For every 4-subset of the 22 library bases (all are 'blocked' by the library),
collect the Alice words that survive all 22 library Bob bases, and ask whether
such a word can be excluded by
  (A) a NON-library projective Bob basis built from the word's own special lines
      (evaluator.py types (ii) and (iii), physical/bilinear convention):
        (ii)  two Hermitian-orthogonal special lines s1, s2 and t = hperp(s1, s2);
        (iii) a special line s = alpha_i x alpha_j, v2 = hperp(s, conj alpha_m)
              (killed by alpha_m), v3 = hperp(s, v2);
      a basis excludes the word iff each of its three vectors beta has
      alpha^T beta = 0 for some ray alpha of the word;
  (B) a 4-outcome Bob POVM made of library rays: an axis e_k plus a trine
      (1, zeta^a, 0)-type (a in {0,2,4} or {1,3,5}) in the complementary plane
      (6 such POVMs, each (2/3)-weighted trine + axis sums to I).
Screening uses floating point (tol 1e-9) with caching; every reported example is
re-verified in exact Q(sqrt(-3)) arithmetic (orthonormality / POVM sum and all
kill conditions), and non-library-ness of the basis is checked exactly.
Also reports the 4-subsets whose bases share a common ray (blocked for ANY Bob
measurement, trivially).

Usage: python -B scope_teeth.py OUT.json
"""
import itertools
import json
import sys
import time
from fractions import Fraction as F
from pathlib import Path

import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parent))
import scope_exact as X  # noqa: E402  (own module: rays, exact field arithmetic)

TOL = 1e-9


def main(out):
    t0 = time.time()
    R = X.rays57_own()
    n = len(R)
    B = [t for t in itertools.combinations(range(n), 3)
         if X.herm(R[t[0]], R[t[1]]) and X.herm(R[t[0]], R[t[2]]) and X.herm(R[t[1]], R[t[2]])]
    assert len(B) == 22
    Af = np.array([X.tofloat(r) / np.linalg.norm(X.tofloat(r)) for r in R])  # physical Alice vectors
    compat = [sum(1 << s for s in range(n) if not X.bil(R[r], R[s])) for r in range(n)]
    bmask = [sum(1 << i for i in t) for t in B]

    def kill_mask(beta):
        """bit r set iff alpha_r^T beta == 0 (float)."""
        v = Af @ beta
        return sum(1 << r for r in range(n) if abs(v[r]) < TOL)

    def unit(v):
        nv = np.linalg.norm(v)
        return None if nv < 1e-9 else v / nv

    def hperp(u, v):
        return unit(np.conj(np.cross(u, v)))

    sl_cache, t3_cache, t2_cache = {}, {}, {}

    def special(i, j):
        k = (i, j) if i < j else (j, i)
        if k not in sl_cache:
            s = unit(np.cross(Af[k[0]], Af[k[1]]))
            sl_cache[k] = s
        return sl_cache[k]

    def type3_mask(i, j, m):
        key = (min(i, j), max(i, j), m)
        if key not in t3_cache:
            s = special(i, j)
            v2 = hperp(s, np.conj(Af[m]))
            if v2 is None:
                t3_cache[key] = None
            else:
                v3 = hperp(s, v2)
                t3_cache[key] = (kill_mask(s), kill_mask(v2), kill_mask(v3))
        return t3_cache[key]

    def type2_mask(p, q):
        key = (p, q) if p < q else (q, p)
        if key not in t2_cache:
            s1, s2 = special(*key[0]), special(*key[1])
            if abs(np.vdot(s1, s2)) > TOL:
                t2_cache[key] = None
            else:
                t = hperp(s1, s2)
                t2_cache[key] = (kill_mask(s1), kill_mask(s2), kill_mask(t))
        return t2_cache[key]

    # (B) 6 axis+trine POVMs, as ray-index lists (exact library rays)
    idx = {r: i for i, r in enumerate(R)}
    povms = []
    for k in range(3):
        a, b = [c for c in range(3) if c != k]
        for par in (0, 1):
            vecs = [tuple(0 if c == k else None for c in range(3))]
            for e in (par, par + 2, par + 4):
                v = [None, None, None]
                v[a] = 0
                v[b] = e
                vecs.append(tuple(v))
            povms.append((k, par, [idx[v] for v in vecs]))
    povm_kill = [[sum(1 << r for r in range(n) if X.bil(R[r], R[v])) for v in p[2]] for p in povms]

    n_sub = n_lib_surv_words = n_A_excl = n_B_excl = n_AB_excl = 0
    subsets_unblocked_A = subsets_unblocked_AB = 0
    common_ray_subsets = []
    exA = exB = None
    exA_subset = None
    for S in itertools.combinations(range(22), 4):
        n_sub += 1
        common = set(B[S[0]])
        for x in S[1:]:
            common &= set(B[x])
        if common:
            common_ray_subsets.append(list(S))
        all_A = all_AB = True
        for word in itertools.product(*[B[x] for x in S]):
            m = (1 << n) - 1
            for r in word:
                m &= compat[r]
            if not all(m & bm for bm in bmask):
                continue  # excluded by some library basis already
            n_lib_surv_words += 1
            wmask = 0
            for r in word:
                wmask |= 1 << r
            hitA = None
            rs = sorted(set(word))
            pairs = list(itertools.combinations(rs, 2))
            for (i, j) in pairs:
                for mm in rs:
                    km = type3_mask(i, j, mm)
                    if km is not None and all(k & wmask for k in km):
                        hitA = ('iii', i, j, mm)
                        break
                if hitA:
                    break
            if hitA is None:
                for p, q in itertools.combinations(pairs, 2):
                    km = type2_mask(p, q)
                    if km is not None and all(k & wmask for k in km):
                        hitA = ('ii', p, q)
                        break
            hitB = None
            for pi, kl in enumerate(povm_kill):
                if all(k & wmask for k in kl):
                    hitB = pi
                    break
            if hitA:
                n_A_excl += 1
                if exA is None:
                    exA, exA_subset = (word, hitA), S
            if hitB is not None:
                n_B_excl += 1
                if exB is None:
                    exB = (S, word, hitB)
            if hitA or hitB is not None:
                n_AB_excl += 1
            all_A &= bool(hitA)
            all_AB &= bool(hitA) or (hitB is not None)
        subsets_unblocked_A += all_A
        subsets_unblocked_AB += all_AB
    rep = {'alice_4subsets': n_sub,
           'library_surviving_words_total': n_lib_surv_words,
           'of_which_excluded_by_nonlibrary_special_line_basis_float': n_A_excl,
           'of_which_excluded_by_library_ray_4outcome_povm_exact': n_B_excl,
           'of_which_excluded_by_either': n_AB_excl,
           'subsets_all_library_surviving_words_excluded_by_special_line_bases_float': subsets_unblocked_A,
           'subsets_all_library_surviving_words_excluded_by_either': subsets_unblocked_AB,
           'common_ray_4subsets_universally_blocked': common_ray_subsets,
           'screen_seconds': round(time.time() - t0, 2)}
    print(json.dumps(rep), flush=True)

    # ---- exact re-verification of the first examples
    def qconj(z):
        return (z[0], -z[1])

    def qadd(x, y):
        return (x[0] + y[0], x[1] + y[1])

    def hdot(u, v):  # sum conj(u_i) v_i
        s = X.ZERO
        for a, b in zip(u, v):
            s = qadd(s, X.qm(qconj(a), b))
        return s

    def bdot(u, v):  # sum u_i v_i
        s = X.ZERO
        for a, b in zip(u, v):
            s = qadd(s, X.qm(a, b))
        return s

    def ehperp(u, v):
        return [qconj(z) for z in X.cross(u, v)]

    Rq = [X.toq(r) for r in R]
    libcanon = {X.canon(Rq[i]) for i in range(n)}
    if exA is not None:
        word, hit = exA
        if hit[0] == 'iii':
            _, i, j, mm = hit
            s = X.cross(Rq[i], Rq[j])
            v2 = ehperp(s, [qconj(z) for z in Rq[mm]])
            v3 = ehperp(s, v2)
            vecs = [s, v2, v3]
        else:
            _, p, q = hit
            s1, s2 = X.cross(Rq[p[0]], Rq[p[1]]), X.cross(Rq[q[0]], Rq[q[1]])
            vecs = [s1, s2, ehperp(s1, s2)]
        orth = all(hdot(vecs[a], vecs[b]) == X.ZERO for a, b in itertools.combinations(range(3), 2))
        nonzero = all(any(z != X.ZERO for z in v) for v in vecs)
        kills = [[r for r in set(word) if bdot(Rq[r], v) == X.ZERO] for v in vecs]
        lib_flags = [X.canon(v) in libcanon for v in vecs]
        # exact: the word survives every one of the 22 library bases
        surv = all(any(all(not X.bil(R[r], R[b]) for r in word) for b in t) for t in B)
        rep['exact_example_nonlibrary_basis'] = {
            'alice_subset_own_indices': list(exA_subset),
            'word_rays_exponent_tuples': [list(R[r]) for r in word],
            'word_survives_all_22_library_bases_exact': surv,
            'basis_type': hit[0],
            'basis_vectors_exact_Qsqrt-3': [[[str(z[0]), str(z[1])] for z in X.canon(v)] for v in vecs],
            'pairwise_hermitian_orthogonal_exact': orth, 'all_nonzero': nonzero,
            'killing_word_rays_per_vector': [[list(R[r]) for r in k] for k in kills],
            'every_vector_killed_exact': all(kills),
            'vector_is_library_ray': lib_flags,
            'basis_is_not_a_library_basis': not all(lib_flags)}
    if exB is not None:
        S, word, pi = exB
        k, par, vids = povms[pi]
        # exact POVM sum: e_k e_k^T + (2/3) sum_trine |v><v|/2 = I  (check with Fractions)
        M = [[X.ZERO] * 3 for _ in range(3)]
        for t_, v in enumerate(vids):
            w = F(1) if t_ == 0 else F(1, 3)  # (2/3)*(1/2): trine vectors have squared norm 2
            vq = Rq[v]
            for a in range(3):
                for b in range(3):
                    z = X.qm(vq[a], qconj(vq[b]))
                    M[a][b] = qadd(M[a][b], (z[0] * w, z[1] * w))
        isI = all(M[a][b] == ((F(1), F(0)) if a == b else X.ZERO) for a in range(3) for b in range(3))
        surv = all(any(all(not X.bil(R[r], R[b]) for r in word) for b in t) for t in B)
        kills = [[list(R[r]) for r in set(word) if X.bil(R[r], R[v])] for v in vids]
        rep['exact_example_library_ray_4outcome_povm'] = {
            'alice_subset_own_indices': list(S),
            'word_rays_exponent_tuples': [list(R[r]) for r in word],
            'word_survives_all_22_library_bases_exact': surv,
            'povm_vectors_exponent_tuples': [list(R[v]) for v in vids],
            'povm_weights': ['1', '1/3', '1/3', '1/3'],
            'povm_sums_to_identity_exact': isI,
            'killing_word_rays_per_element': kills,
            'every_element_killed_exact': all(kills)}
    rep['total_seconds'] = round(time.time() - t0, 2)
    json.dump(rep, open(out, 'w'), indent=1)
    print(json.dumps({k: v for k, v in rep.items() if k.startswith('exact')}, indent=1))


if __name__ == '__main__':
    main(sys.argv[1])
