#!/usr/bin/env python3
"""Independent re-implementation of the two-sided 22-basis Eisenstein library check.

Code path deliberately different from followup/check_eisenstein_products.py:
  * rays are built from exponent tuples k in Z_6 (entry zeta^k, zeta = exp(i pi/3))
    or None (entry 0), phase-fixed so that the first nonzero entry is zeta^0;
  * the cross-party zero test is the PHYSICAL one for the maximally entangled
    state Phi_3:  P(a,b|x,y) = |alpha_a^T beta_b|^2 / 3, i.e. the BILINEAR form
    sum_i alpha_i beta_i = sum_i zeta^(k_i + l_i) is tested for zero exactly in
    the Z-basis {1, w} of Z[w] (w = exp(2 pi i/3)); no conjugation argument used;
  * bases are Hermitian-orthogonal triples (genuine orthonormal bases);
  * words/exclusion are computed with numpy boolean broadcasting;
  * the hitting-set question "can <= B Bob bases exclude every Alice word?"
    is decided by SAT (CaDiCaL 1.9.5 + totalizer cardinality encoding), and
    independently the exact minimum hitting set is computed by MILP (HiGHS).
Every SAT model is re-verified directly as a cover.

Usage: python -B lib_check.py OUT.json
"""
import itertools
import json
import sys
import time

import numpy as np
from pysat.card import CardEnc, EncType
from pysat.solvers import Solver
from scipy.optimize import Bounds, LinearConstraint, milp

# zeta^m in the Z-basis (1, w): zeta = 1 + w, zeta^2 = w, zeta^3 = -1,
# zeta^4 = w^2 = -1 - w, zeta^5 = -w.
ZETA = [(1, 0), (1, 1), (0, 1), (-1, 0), (-1, -1), (0, -1)]


def rays57():
    out = []
    for v in itertools.product([None, 0, 1, 2, 3, 4, 5], repeat=3):
        nz = [c for c in v if c is not None]
        if nz and nz[0] == 0:
            out.append(v)
    return out


def zsum_is_zero(exps):
    s0 = s1 = 0
    for m in exps:
        p = ZETA[m % 6]
        s0 += p[0]
        s1 += p[1]
    return s0 == 0 and s1 == 0


def herm_zero(x, y):
    """<x,y> = sum conj(x_i) y_i = sum zeta^(y_i - x_i)."""
    return zsum_is_zero([b - a for a, b in zip(x, y) if a is not None and b is not None])


def bil_zero(x, y):
    """x^T y = sum x_i y_i = sum zeta^(x_i + y_i)."""
    return zsum_is_zero([a + b for a, b in zip(x, y) if a is not None and b is not None])


def to_c(v):
    z = np.exp(1j * np.pi / 3)
    return np.array([0 if c is None else z ** c for c in v], dtype=complex)


def build():
    R = rays57()
    assert len(R) == 57
    n = len(R)
    # float sanity cross-check of both exact zero tests
    for i in range(n):
        for j in range(n):
            vi, vj = to_c(R[i]), to_c(R[j])
            assert herm_zero(R[i], R[j]) == (abs(np.vdot(vi, vj)) < 1e-9)
            assert bil_zero(R[i], R[j]) == (abs(np.dot(vi, vj)) < 1e-9)
    B = [t for t in itertools.combinations(range(n), 3)
         if herm_zero(R[t[0]], R[t[1]]) and herm_zero(R[t[0]], R[t[2]]) and herm_zero(R[t[1]], R[t[2]])]
    assert len(B) == 22, len(B)
    # Z[r, y, b] = True iff Alice's measured vector R[r] has alpha^T beta = 0
    # with element b of Bob's basis y.
    Z = np.zeros((n, len(B), 3), dtype=bool)
    for r in range(n):
        for y, t in enumerate(B):
            for b in range(3):
                Z[r, y, b] = bil_zero(R[r], R[t[b]])
    return R, B, Z


def exclusion_matrix(alice, B, Z):
    """excl[w, y] = True iff Bob basis y excludes Alice word w (all outcomes killed)."""
    H = np.zeros((1, len(B), 3), dtype=bool)
    for x in alice:
        Zx = Z[list(B[x])]                       # (3, 22, 3)
        H = (H[:, None, :, :] | Zx[None, :, :, :]).reshape(-1, len(B), 3)
    return H.all(axis=2)


def clause_rows(excl):
    pw = (1 << np.arange(excl.shape[1], dtype=np.int64))
    ints = np.unique(excl.astype(np.int64) @ pw)
    return [int(v) for v in ints]


def sat_cover(rows, nb, budget):
    enc = CardEnc.atmost(lits=list(range(1, nb + 1)), bound=budget, top_id=nb,
                         encoding=EncType.totalizer)
    with Solver(name='cadical195', bootstrap_with=enc.clauses) as s:
        for m in rows:
            s.add_clause([y + 1 for y in range(nb) if (m >> y) & 1])
        if s.solve():
            model = s.get_model()
            chosen = [y for y in range(nb) if model[y] > 0]
            return chosen
    return None


def milp_min_cover(rows, nb):
    A = np.array([[(m >> y) & 1 for y in range(nb)] for m in rows], dtype=float)
    res = milp(c=np.ones(nb), constraints=[LinearConstraint(A, lb=1, ub=np.inf)],
               integrality=np.ones(nb), bounds=Bounds(0, 1),
               options={'presolve': True, 'mip_rel_gap': 0})
    assert res.status == 0, res
    x = np.round(res.x).astype(int)
    k = int(x.sum())
    assert abs(res.fun - k) < 1e-6
    chosen = [y for y in range(nb) if x[y]]
    return k, chosen


def is_cover(excl, chosen):
    return bool(excl[:, chosen].any(axis=1).all())


def main(out):
    t0 = time.time()
    R, B, Z = build()
    nb = len(B)
    shapes = [(1, 22), (2, 22), (3, 14), (4, 11), (5, 8), (6, 7), (5, 9)]
    report = {'rays': len(R), 'bases': nb,
              'bases_as_exponent_tuples': [[list(R[i]) for i in t] for t in B],
              'shapes': []}
    for a, budget in shapes:
        ts = time.time()
        n_sub = n_blocked = n_unblocked = 0
        sat_covers = []
        milp_hist = {}
        for alice in itertools.combinations(range(nb), a):
            n_sub += 1
            excl = exclusion_matrix(alice, B, Z)
            if not excl.any(axis=1).all():
                n_blocked += 1          # some word survives every library basis
                continue
            n_unblocked += 1
            rows = clause_rows(excl)
            ch = sat_cover(rows, nb, budget)
            if ch is not None:
                assert len(ch) <= budget and is_cover(excl, ch)
                sat_covers.append({'alice': list(alice), 'bob': ch})
            k, chm = milp_min_cover(rows, nb)
            assert is_cover(excl, chm)
            milp_hist[k] = milp_hist.get(k, 0) + 1
            # consistency between the two solvers
            assert (ch is not None) == (k <= budget), (alice, ch, k)
        rec = {'shape': [a, budget], 'alice_subsets': n_sub,
               'blocked_some_word_unexcludable_by_all_22': n_blocked,
               'unblocked_sent_to_solvers': n_unblocked,
               'sat_covers_found': len(sat_covers),
               'sat_cover_examples': sat_covers[:5],
               'milp_min_cover_histogram_on_unblocked': {str(k): v for k, v in sorted(milp_hist.items())},
               'seconds': round(time.time() - ts, 2)}
        print(json.dumps(rec), flush=True)
        report['shapes'].append(rec)
        json.dump(report, open(out, 'w'), indent=1)
    report['total_seconds'] = round(time.time() - t0, 2)
    json.dump(report, open(out, 'w'), indent=1)


if __name__ == '__main__':
    main(sys.argv[1])
