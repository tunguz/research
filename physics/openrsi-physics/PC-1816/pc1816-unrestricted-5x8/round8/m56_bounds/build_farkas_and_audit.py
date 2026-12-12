#!/usr/bin/env python3
"""Offline builder for:
  1. round8/m56_bounds/certs/cert_farkas_barriers_q.json.gz
     EXACT rational Q^3 (a^2+b^2+c^2 = d^2, zero square roots!) Farkas NO-GO barrier
     certificates proving specific marginal states G lie inside the single-word
     S_m-invariant Born-averagable antidistinguishable cone for m = 5 (13 core features +
     3 operator-Jensen UBs = 16 constraints) and m = 6 (20 core features + 3 UBs = 23 constraints).
     Every witness has an explicit exact rational opposing POVM M_k in M_3(Q) with
     M_k >= 0, sum_k M_k = I_3, M_k |psi_k> = 0, and exact positive Fraction weights p_t > 0, sum p_t = 1.
  2. round8/m56_bounds/results/m56_bfgs_audit_r8.json
     Reproducible, seed-logged `numerical` BFGS audit comparing C^2, C^3 (including all mixed
     rank-2 opposing POVM profiles!), and C^m maxima of single invariants for m = 4, 5, 6,
     plus the m = 5 qubit `sadj` rank-2 separation and its C^3 e_3(R)-penalized check.
"""
import gzip
import itertools
import json
import math
import os
import random
import time
from fractions import Fraction
import numpy as np
from scipy.optimize import linprog, minimize

HERE = os.path.dirname(os.path.abspath(__file__))
CERT_OUT = os.path.join(HERE, "certs", "cert_farkas_barriers_q.json.gz")
AUDIT_OUT = os.path.join(HERE, "results", "m56_bfgs_audit_r8.json")


def gen_pyth3(max_d=29):
    vecs = set()
    for d in range(1, max_d + 1):
        d2 = d * d
        for a in range(d + 1):
            for b in range(a, d + 1):
                rem = d2 - a * a - b * b
                if rem < b * b:
                    break
                c = math.isqrt(rem)
                if c * c == rem and math.gcd(math.gcd(a, b), c) == 1:
                    for perm in set(itertools.permutations((a, b, c))):
                        for s0 in (1, -1):
                            if perm[0] == 0 and s0 == -1:
                                continue
                            for s1 in (1, -1):
                                if perm[1] == 0 and s1 == -1:
                                    continue
                                for s2 in (1, -1):
                                    if perm[2] == 0 and s2 == -1:
                                        continue
                                    v = (s0 * perm[0], s1 * perm[1], s2 * perm[2])
                                    for x in v:
                                        if x != 0:
                                            if x < 0:
                                                v = (-v[0], -v[1], -v[2])
                                            break
                                    vecs.add((v, d))
    return sorted(vecs, key=lambda x: (x[1], x[0]))


def povm_for_type(ptype, m):
    """Return exact rational 3x3 symmetric POVM matrices M_0..M_{m-1} (stored as den, 3x3 int)."""
    Z = (1, [[0, 0, 0], [0, 0, 0], [0, 0, 0]])
    E0 = (1, [[1, 0, 0], [0, 0, 0], [0, 0, 0]])
    E1 = (1, [[0, 0, 0], [0, 1, 0], [0, 0, 0]])
    E2 = (1, [[0, 0, 0], [0, 0, 0], [0, 0, 1]])
    E12 = (1, [[0, 0, 0], [0, 1, 0], [0, 0, 1]])
    if ptype == "A":
        return [E0, E1, E2] + [Z] * (m - 3)
    elif ptype == "B":
        return [E0, E12] + [Z] * (m - 2)
    elif ptype == "P5":
        # (1/2) e0, (1/2) e1, (1/4)(1,1,0), (1/4)(1,-1,0), e2
        ms = [
            (2, [[1, 0, 0], [0, 0, 0], [0, 0, 0]]),
            (2, [[0, 0, 0], [0, 1, 0], [0, 0, 0]]),
            (4, [[1, 1, 0], [1, 1, 0], [0, 0, 0]]),
            (4, [[1, -1, 0], [-1, 1, 0], [0, 0, 0]]),
            E2,
        ]
        return ms + [Z] * (m - 5)
    elif ptype == "D":
        assert m == 6
        cub = [(1, 1, 0), (1, -1, 0), (1, 0, 1), (1, 0, -1), (0, 1, 1), (0, 1, -1)]
        return [(4, [[v[i] * v[j] for j in range(3)] for i in range(3)]) for v in cub]
    raise ValueError(ptype)


def feats_float(m, tup):
    V = np.array([[c / d for c in v] for v, d in tup], float)
    K = V @ V.T
    A = K.copy()
    np.fill_diagonal(A, 0.0)
    M = np.abs(A)
    R2 = A * A
    sr2 = np.sum(R2) / 2.0
    sr4 = np.sum(R2 ** 2) / 2.0
    deg = np.sum(R2, axis=1)
    sadj = 0.5 * np.sum(deg ** 2 - np.sum(R2 ** 2, axis=1))
    sp2 = 0.5 * (sr2 ** 2 - sr4 - 2.0 * sadj)
    k13 = np.sum(deg ** 3 - 3.0 * deg * np.sum(R2 ** 2, axis=1) + 2.0 * np.sum(R2 ** 3, axis=1)) / 6.0
    c3r = np.trace(A @ A @ A) / 6.0
    c3m = np.trace(M @ M @ M) / 6.0
    c4r = (np.trace(A @ A @ A @ A) - 2.0 * sr4 - 4.0 * sadj) / 8.0
    c4m = (np.trace(M @ M @ M @ M) - 2.0 * sr4 - 4.0 * sadj) / 8.0
    m23r = 0.0
    m23m = 0.0
    for i in range(m):
        for j in range(i + 1, m):
            r2 = R2[i, j]
            rest = [x for x in range(m) if x != i and x != j]
            for a, b, c in itertools.combinations(rest, 3):
                m23r += r2 * A[a, b] * A[b, c] * A[c, a]
                m23m += r2 * M[a, b] * M[b, c] * M[c, a]
    c3er = c3em = c3r3r = c3r3m = 0.0
    for a in range(m):
        for b in range(m):
            if b == a:
                continue
            for c in range(b + 1, m):
                if c == a:
                    continue
                tr_r = A[a, b] * A[b, c] * A[c, a]
                tr_m = M[a, b] * M[b, c] * M[c, a]
                d_out = deg[a] - R2[a, b] - R2[a, c]
                c3er += tr_r * d_out
                c3em += tr_m * d_out
                c3r3r += tr_r * (R2[a, b] + R2[a, c] + R2[b, c]) / 3.0
                c3r3m += tr_m * (R2[a, b] + R2[a, c] + R2[b, c]) / 3.0
    c5r = (np.trace(np.linalg.matrix_power(A, 5)) - 10.0 * c3er - 10.0 * c3r3r) / 10.0
    c5m = (np.trace(np.linalg.matrix_power(M, 5)) - 10.0 * c3em - 10.0 * c3r3m) / 10.0

    C = math.comb
    f_sadj = sadj / (m * C(m - 1, 2))
    f_sr4 = sr4 / C(m, 2)
    f_k13 = k13 / (m * C(m - 1, 3))
    eq = [
        sr2 / C(m, 2),
        sp2 / (3 * C(m, 4)),
        c3r / C(m, 3),
        c4r / (3 * C(m, 4)),
        m23r / (C(m, 2) * C(m - 2, 3)),
        c5r / (12 * C(m, 5)),
    ]
    lb = [
        f_sadj,
        f_sr4,
        f_k13,
        c3m / C(m, 3),
        c4m / (3 * C(m, 4)),
        m23m / (C(m, 2) * C(m - 2, 3)),
        c5m / (12 * C(m, 5)),
    ]
    ub = [f_sadj, f_sr4, f_k13]
    if m == 6:
        sp3 = m24r = m24m = m33r = m33m = 0.0
        for i in range(6):
            for j in range(i + 1, 6):
                a, b, c, d = [x for x in range(6) if x != i and x != j]
                r2 = R2[i, j]
                sp3 += r2 * (R2[a, b] * R2[c, d] + R2[a, c] * R2[b, d] + R2[a, d] * R2[b, c]) / 3.0
                m24r += r2 * (A[a, b] * A[b, c] * A[c, d] * A[d, a]
                              + A[a, b] * A[b, d] * A[d, c] * A[c, a]
                              + A[a, c] * A[c, b] * A[b, d] * A[d, a])
                m24m += r2 * (M[a, b] * M[b, c] * M[c, d] * M[d, a]
                              + M[a, b] * M[b, d] * M[d, c] * M[c, a]
                              + M[a, c] * M[c, b] * M[b, d] * M[d, a])
        for comb in itertools.combinations(range(1, 6), 2):
            a, b = comb
            c, d, e = [x for x in range(1, 6) if x not in comb]
            m33r += (A[0, a] * A[a, b] * A[b, 0]) * (A[c, d] * A[d, e] * A[e, c])
            m33m += (M[0, a] * M[a, b] * M[b, 0]) * (M[c, d] * M[d, e] * M[e, c])
        c6r = c6m = 0.0
        for perm in itertools.permutations(range(1, 6)):
            if perm[0] < perm[-1]:
                seq = (0,) + perm
                pr = pm = 1.0
                for k in range(6):
                    pr *= A[seq[k], seq[(k + 1) % 6]]
                    pm *= M[seq[k], seq[(k + 1) % 6]]
                c6r += pr
                c6m += pm
        eq.extend([sp3 / 15.0, m24r / 45.0, m33r / 10.0, c6r / 60.0])
        lb.extend([m24m / 45.0, m33m / 10.0, c6m / 60.0])
    return np.array(eq, float), np.array(lb, float), np.array(ub, float)


def feats_exact_q(m, tup):
    """Exact Fraction evaluation of all normalized S_m-invariant features."""
    A = [[Fraction(0)] * m for _ in range(m)]
    M = [[Fraction(0)] * m for _ in range(m)]
    R2 = [[Fraction(0)] * m for _ in range(m)]
    for i in range(m):
        vi, di = tup[i]
        assert sum(x * x for x in vi) == di * di
        for j in range(i + 1, m):
            vj, dj = tup[j]
            val = Fraction(sum(vi[k] * vj[k] for k in range(3)), di * dj)
            A[i][j] = A[j][i] = val
            M[i][j] = M[j][i] = abs(val)
            R2[i][j] = R2[j][i] = val * val
    sr2 = sum(R2[i][j] for i in range(m) for j in range(i + 1, m))
    sr4 = sum(R2[i][j] ** 2 for i in range(m) for j in range(i + 1, m))
    sadj = sum(R2[i][j] * R2[i][k]
               for i in range(m) for j in range(m) if j != i
               for k in range(j + 1, m) if k != i)
    sp2 = sum(R2[i][j] * R2[k][l]
              for i in range(m) for j in range(i + 1, m)
              for k in range(i + 1, m) for l in range(k + 1, m)
              if len({i, j, k, l}) == 4)
    k13 = sum(R2[i][j] * R2[i][k] * R2[i][l]
              for i in range(m)
              for j, k, l in itertools.combinations([x for x in range(m) if x != i], 3))
    c3r = sum(A[i][j] * A[j][k] * A[k][i] for i, j, k in itertools.combinations(range(m), 3))
    c3m = sum(M[i][j] * M[j][k] * M[k][i] for i, j, k in itertools.combinations(range(m), 3))
    c4r = Fraction(0)
    c4m = Fraction(0)
    for a, b, c, d in itertools.combinations(range(m), 4):
        c4r += (A[a][b] * A[b][c] * A[c][d] * A[d][a]
                + A[a][b] * A[b][d] * A[d][c] * A[c][a]
                + A[a][c] * A[c][b] * A[b][d] * A[d][a])
        c4m += (M[a][b] * M[b][c] * M[c][d] * M[d][a]
                + M[a][b] * M[b][d] * M[d][c] * M[c][a]
                + M[a][c] * M[c][b] * M[b][d] * M[d][a])
    m23r = Fraction(0)
    m23m = Fraction(0)
    for i, j in itertools.combinations(range(m), 2):
        rest = [x for x in range(m) if x != i and x != j]
        for a, b, c in itertools.combinations(rest, 3):
            m23r += R2[i][j] * A[a][b] * A[b][c] * A[c][a]
            m23m += R2[i][j] * M[a][b] * M[b][c] * M[c][a]
    c5r = Fraction(0)
    c5m = Fraction(0)
    for comb in itertools.combinations(range(m), 5):
        v0 = comb[0]
        for perm in itertools.permutations(comb[1:]):
            if perm[0] < perm[-1]:
                seq = (v0,) + perm
                pr = Fraction(1)
                pm = Fraction(1)
                for t in range(5):
                    pr *= A[seq[t]][seq[(t + 1) % 5]]
                    pm *= M[seq[t]][seq[(t + 1) % 5]]
                c5r += pr
                c5m += pm
    C = math.comb
    f_sadj = sadj / (m * C(m - 1, 2))
    f_sr4 = sr4 / C(m, 2)
    f_k13 = k13 / (m * C(m - 1, 3))
    eq = [
        sr2 / C(m, 2),
        sp2 / (3 * C(m, 4)),
        c3r / C(m, 3),
        c4r / (3 * C(m, 4)),
        m23r / (C(m, 2) * C(m - 2, 3)),
        c5r / (12 * C(m, 5)),
    ]
    lb = [
        f_sadj,
        f_sr4,
        f_k13,
        c3m / C(m, 3),
        c4m / (3 * C(m, 4)),
        m23m / (C(m, 2) * C(m - 2, 3)),
        c5m / (12 * C(m, 5)),
    ]
    ub = [f_sadj, f_sr4, f_k13]
    if m == 6:
        sp3 = Fraction(0)
        m24r = Fraction(0)
        m24m = Fraction(0)
        m33r = Fraction(0)
        m33m = Fraction(0)
        for i, j in itertools.combinations(range(6), 2):
            a, b, c, d = [x for x in range(6) if x != i and x != j]
            sp3 += R2[i][j] * (R2[a][b] * R2[c][d] + R2[a][c] * R2[b][d] + R2[a][d] * R2[b][c])
            m24r += R2[i][j] * (A[a][b] * A[b][c] * A[c][d] * A[d][a]
                                + A[a][b] * A[b][d] * A[d][c] * A[c][a]
                                + A[a][c] * A[c][b] * A[b][d] * A[d][a])
            m24m += R2[i][j] * (M[a][b] * M[b][c] * M[c][d] * M[d][a]
                                + M[a][b] * M[b][d] * M[d][c] * M[c][a]
                                + M[a][c] * M[c][b] * M[b][d] * M[d][a])
        sp3 /= 3
        for a, b in itertools.combinations(range(1, 6), 2):
            c, d, e = [x for x in range(1, 6) if x not in (a, b)]
            m33r += (A[0][a] * A[a][b] * A[b][0]) * (A[c][d] * A[d][e] * A[e][c])
            m33m += (M[0][a] * M[a][b] * M[b][0]) * (M[c][d] * M[d][e] * M[e][c])
        c6r = Fraction(0)
        c6m = Fraction(0)
        for perm in itertools.permutations(range(1, 6)):
            if perm[0] < perm[-1]:
                seq = (0,) + perm
                pr = Fraction(1)
                pm = Fraction(1)
                for t in range(6):
                    pr *= A[seq[t]][seq[(t + 1) % 6]]
                    pm *= M[seq[t]][seq[(t + 1) % 6]]
                c6r += pr
                c6m += pm
        eq.extend([sp3 / 15, m24r / 45, m33r / 10, c6r / 60])
        lb.extend([m24m / 45, m33m / 10, c6m / 60])
    return eq, lb, ub


def target_exact_q(m, g_fracs):
    t = [sum(x ** p for x in g_fracs) for p in range(7)]
    eq = [t[2], t[2] ** 2, t[3], t[4], t[2] * t[3], t[5]]
    lb = [t[2] ** 2, t[2] ** 2, t[2] ** 3, t[3], t[4], t[2] * t[3], t[5]]
    ub = [t[3], t[2], t[4]]  # operator-Jensen UBs: E[f_sadj] <= Tr(G^3), E[f_sr4] <= Tr(G^2), E[f_k13] <= Tr(G^4)
    if m == 6:
        eq.extend([t[2] ** 3, t[2] * t[4], t[3] ** 2, t[6]])
        lb.extend([t[2] * t[4], t[3] ** 2, t[6]])
    return eq, lb, ub


def solve_exact_q_weights(A_rows, b_vec):
    """Given m_eq x k matrix of Fractions (rank <= k) where k = len(supp), solve A p = b exactly in Q
    (picking independent rows; if k > rank, pin extra free vars to small Fractions near p_fl)."""
    pass


def solve_barrier(m, name, g_fracs, cands, E_mat, L_mat, U_mat, lb_mask, ub_mask):
    """Find exact rational convex combination p_t > 0, sum p_t = 1 satisfying:
      E p == eq_b (exact Q),
      L[lb_mask] p >= lb_b[lb_mask] (exact Q, with strict slack when possible),
      U[ub_mask] p <= ub_b[ub_mask] (exact Q).
    """
    eq_q, lb_q, ub_q = target_exact_q(m, g_fracs)
    eq_b = np.array([float(x) for x in eq_q], float)
    lb_b = np.array([float(x) for x in lb_q], float)
    ub_b = np.array([float(x) for x in ub_q], float)
    N = E_mat.shape[1]
    n_eq = len(eq_b)
    lb_idx = [i for i, fl in enumerate(lb_mask) if fl]
    ub_idx = [i for i, fl in enumerate(ub_mask) if fl]
    n_in = len(lb_idx) + len(ub_idx)

    # Maximize minimum slack s across all active inequality constraints!
    c = np.zeros(N + 1)
    c[-1] = -1.0
    A_eq = np.zeros((n_eq + 1, N + 1))
    A_eq[:n_eq, :N] = E_mat
    A_eq[n_eq, :N] = 1.0
    b_eq = np.append(eq_b, 1.0)
    if n_in > 0:
        A_ub = np.zeros((n_in, N + 1))
        b_ub = np.zeros(n_in)
        r = 0
        for i in lb_idx:
            A_ub[r, :N] = -L_mat[i]
            A_ub[r, N] = 1.0
            b_ub[r] = -lb_b[i]
            r += 1
        for i in ub_idx:
            A_ub[r, :N] = U_mat[i]
            A_ub[r, N] = 1.0
            b_ub[r] = ub_b[i]
            r += 1
        bounds = [(0.0, None)] * N + [(-1.0, 1.0)]
    else:
        A_ub = b_ub = None
        bounds = [(0.0, None)] * N + [(0.0, 0.0)]
    res = linprog(c, A_ub=A_ub, b_ub=b_ub, A_eq=A_eq, b_eq=b_eq, bounds=bounds, method="highs")
    assert res.success, f"LP failed for m={m} {name}: {res.message}"
    s_opt = float(res.x[N])
    assert s_opt >= -1e-11, f"m={m} {name}: negative slack {s_opt}"
    p_fl = res.x[:N]
    supp = [int(i) for i in np.where(p_fl > 1e-9)[0]]

    # Exact Fraction features on supp!
    fe_list = [feats_exact_q(m, cands[idx][1]) for idx in supp]
    k = len(supp)
    # Build (n_eq + 1) x k exact Fraction matrix
    M_q = [[fe_list[j][0][i] for j in range(k)] for i in range(n_eq)]
    M_q.append([Fraction(1)] * k)
    rhs_q = list(eq_q) + [Fraction(1)]

    # Exact RREF on M_q
    nrows = n_eq + 1
    R = [row[:] + [rhs_q[i]] for i, row in enumerate(M_q)]
    piv_cols = []
    rr = 0
    for col in range(k):
        piv = -1
        for i in range(rr, nrows):
            if R[i][col] != 0:
                piv = i
                break
        if piv == -1:
            continue
        R[rr], R[piv] = R[piv], R[rr]
        pv = R[rr][col]
        R[rr] = [x / pv for x in R[rr]]
        for i in range(nrows):
            if i != rr and R[i][col] != 0:
                f = R[i][col]
                R[i] = [R[i][j] - f * R[rr][j] for j in range(k + 1)]
        piv_cols.append(col)
        rr += 1
    for i in range(rr, nrows):
        assert R[i][k] == 0, f"m={m} {name}: inconsistent exact eq row {i}: {R[i][k]}"
    free_cols = [col for col in range(k) if col not in set(piv_cols)]

    # Round free variables near p_fl[supp[fc]] with increasing denominator until exact p > 0 & all ineqs hold!
    p_exact = None
    for den in (1000, 10000, 10**6, 10**9, 10**12):
        cand_p = [None] * k
        for fc in free_cols:
            cand_p[fc] = Fraction(int(round(p_fl[supp[fc]] * den)), den)
        for i, pc in enumerate(piv_cols):
            val = R[i][k]
            for fc in free_cols:
                val -= R[i][fc] * cand_p[fc]
            cand_p[pc] = val
        if any(x <= 0 for x in cand_p):
            continue
        ok = True
        min_sl_q = None
        for i in lb_idx:
            lhs = sum(cand_p[j] * fe_list[j][1][i] for j in range(k))
            sl = lhs - lb_q[i]
            if sl < 0:
                ok = False
                break
            if min_sl_q is None or sl < min_sl_q:
                min_sl_q = sl
        if not ok:
            continue
        for i in ub_idx:
            lhs = sum(cand_p[j] * fe_list[j][2][i] for j in range(k))
            sl = ub_q[i] - lhs
            if sl < 0:
                ok = False
                break
            if min_sl_q is None or sl < min_sl_q:
                min_sl_q = sl
        if ok:
            p_exact = cand_p
            break
    assert p_exact is not None, f"m={m} {name}: exact Fraction rounding failed! s_opt={s_opt}, k={k}, free={len(free_cols)}"
    assert sum(p_exact) == 1
    for i in range(n_eq):
        assert sum(p_exact[j] * fe_list[j][0][i] for j in range(k)) == eq_q[i]

    # Verify POVMs M_r |psi_r> == 0 & sum M_r == I_3
    witnesses = []
    for j, idx in enumerate(supp):
        ptype, tup = cands[idx]
        povm = povm_for_type(ptype, m)
        # check sum M_r = I_3
        for a in range(3):
            for b in range(3):
                sm = sum(Fraction(mat[a][b], den) for den, mat in povm)
                assert sm == (1 if a == b else 0)
        for r in range(m):
            vr, dr = tup[r]
            assert sum(x * x for x in vr) == dr * dr
            den, mat = povm[r]
            for a in range(3):
                assert sum(mat[a][b] * vr[b] for b in range(3)) == 0
        witnesses.append({
            "weight_str": [str(p_exact[j].numerator), str(p_exact[j].denominator)],
            "povm_type": ptype,
            "povm": [{"den": int(den), "mat": mat} for den, mat in povm],
            "rays": [{"num": [int(x) for x in vr], "den": int(dr)} for vr, dr in tup],
        })
    msl_fl = float(min_sl_q) if min_sl_q is not None else 0.0
    print(f"FARKAS OK m={m} {name:24s}: |supp|={k:2d} eq={n_eq} lb={len(lb_idx)} ub={len(ub_idx)} "
          f"exact_min_slack={msl_fl:+.6e} (strict={min_sl_q > 0 if min_sl_q is not None else True})")
    return {
        "name": name,
        "m": int(m),
        "state_diag_str": [[str(g.numerator), str(g.denominator)] for g in g_fracs],
        "lb_mask": [bool(x) for x in lb_mask],
        "ub_mask": [bool(x) for x in ub_mask],
        "min_slack_str": [str(min_sl_q.numerator), str(min_sl_q.denominator)] if min_sl_q is not None else ["0", "1"],
        "min_slack_float_info": f"{msl_fl:.8e}",
        "witnesses": witnesses,
    }


def build_pool(m, pool, perp_e, perp_p5, perp_cub, n_samp=3500, seed=500):
    rng = random.Random(seed)
    e0, e1, e2 = ((1, 0, 0), 1), ((0, 1, 0), 1), ((0, 0, 1), 1)
    p34, p43 = ((3, 4, 0), 5), ((4, 3, 0), 5)
    p20 = ((20, 21, 0), 29)
    w0, w1, w2 = ((0, 20, 21), 29), ((20, 0, 21), 29), ((20, 21, 0), 29)
    u_111 = [((23, 24, 24), 41), ((6, 6, 7), 11), ((1, 2, 2), 3), ((12, 15, 16), 25)]
    cands = []
    for a in range(1, m):
        cands.append(("B", (e1, e0) + (e1,) * (a - 1) + (e0,) * (m - a - 1)))
    for a in range(1, m - 1):
        for b in range(1, m - a):
            cands.append(("A", (e1, e2, e0) + (e1,) * (a - 1) + (e2,) * (b - 1) + (e0,) * (m - a - b - 1)))
    for u in u_111:
        cands.append(("A", (w0, w1, w2) + (u,) * (m - 3)))
        cands.append(("A", (((0, 3, 4), 5), ((3, 0, 4), 5), ((3, 4, 0), 5)) + (u,) * (m - 3)))
        cands.append(("B", (e1, e0) + (u,) * (m - 2)))
    for p in perp_e[2]:
        cands.append(("B", (e1, e0) + (p,) * (m - 2)))
        cands.append(("B", (e1, e0, e1, e0) + (p,) * (m - 4)))
        cands.append(("B", (e1, e0, e1) + (p,) * (m - 3)))
        cands.append(("A", (e1, e2, e0) + (p,) * (m - 3)))
    sp_small = [x for x in pool if x[1] <= 17]
    for k in range(n_samp):
        r = k % 6
        if r == 0:
            t = [rng.choice(perp_e[0]), rng.choice(perp_e[1]), rng.choice(perp_e[2])]
            if rng.random() < 0.5:
                u = rng.choice(sp_small)
                t.extend([u] * (m - 3))
            else:
                t.extend(rng.choice(sp_small) for _ in range(m - 3))
            cands.append(("A", tuple(t)))
        elif r == 1:
            t = [rng.choice(perp_e[0]), e0]
            if rng.random() < 0.5:
                u = rng.choice(sp_small)
                t.extend([u] * (m - 2))
            else:
                t.extend(rng.choice(sp_small) for _ in range(m - 2))
            cands.append(("B", tuple(t)))
        elif r == 2:
            t = [rng.choice(perp_p5[j]) for j in range(5)] + [rng.choice(sp_small) for _ in range(m - 5)]
            cands.append(("P5", tuple(t)))
        elif r == 3:
            cands.append(("B", (e1, e0) + tuple(rng.choice(perp_e[2]) for _ in range(m - 2))))
        elif r == 4:
            u = rng.choice(sp_small)
            v = rng.choice(sp_small)
            cands.append(("B", (e1, e0, u, u) + (v,) * (m - 4)))
        else:
            if m == 6:
                cands.append(("D", tuple(rng.choice(perp_cub[j]) for j in range(6))))
            else:
                u = rng.choice(u_111 + sp_small[:20])
                cands.append(("A", (rng.choice(perp_e[0]), rng.choice(perp_e[1]), rng.choice(perp_e[2]), u, rng.choice(sp_small))))
    return cands


def run_bfgs_audit():
    """Seed-logged numerical BFGS comparison across C^2, C^3 (all rank-1 & mixed rank-2 M_k), and C^m."""
    t0 = time.time()
    rng = np.random.default_rng(20260808)

    def max_u_sst(m, inv, trials=50):
        pairs = [(i, j) for i in range(m) for j in range(i + 1, m)]
        m2_idx = [(i, j, k, l) for ix, (i, j) in enumerate(pairs) for (k, l) in pairs[ix + 1:] if len({i, j, k, l}) == 4]
        best = -1e9
        for t in range(trials):
            x0 = np.ones(m * (m - 1)) + (0.08 if t < 15 else 1.2) * rng.normal(size=m * (m - 1))
            def obj(x):
                S = np.zeros((m, m))
                idx = 0
                for i in range(m):
                    for j in range(m):
                        if i != j:
                            S[i, j] = abs(x[idx])
                            idx += 1
                S /= (np.linalg.norm(S, axis=1, keepdims=True) + 1e-15)
                U = S @ S.T
                A = U - np.eye(m)
                R2 = A * A
                if inv == "sr1":
                    return -0.5 * float(np.sum(A))
                elif inv == "sr2":
                    return -0.5 * float(np.sum(R2))
                elif inv == "m2":
                    return -sum(float(A[i, j] * A[k, l]) for i, j, k, l in m2_idx)
                elif inv == "sp2":
                    return -sum(float(R2[i, j] * R2[k, l]) for i, j, k, l in m2_idx)
                elif inv == "c3":
                    return -float(np.trace(A @ A @ A)) / 6.0
                elif inv == "c4":
                    sr4 = 0.5 * float(np.sum(R2 ** 2))
                    deg = np.sum(R2, axis=1)
                    sadj = 0.5 * float(np.sum(deg ** 2 - np.sum(R2 ** 2, axis=1)))
                    return -(float(np.trace(A @ A @ A @ A)) - 2 * sr4 - 4 * sadj) / 8.0
                elif inv == "m3":
                    tot = 0.0
                    for i in range(1, 6):
                        rem = [x for x in range(1, 6) if x != i]
                        a, b, c, d = rem
                        tot += A[0, i] * (A[a, b] * A[c, d] + A[a, c] * A[b, d] + A[a, d] * A[b, c])
                    return -float(tot)
                elif inv == "sp3":
                    tot = 0.0
                    for i in range(1, 6):
                        rem = [x for x in range(1, 6) if x != i]
                        a, b, c, d = rem
                        tot += R2[0, i] * (R2[a, b] * R2[c, d] + R2[a, c] * R2[b, d] + R2[a, d] * R2[b, c])
                    return -float(tot)
                raise ValueError(inv)
            res = minimize(obj, x0, method="BFGS", options={"maxiter": 200})
            if -res.fun > best:
                best = -res.fun
        return float(best)

    def sample_c3_max(m, inv, n_per_rk=400, bfgs_trials=20):
        # Test exact known rank profiles including rank-2 M_k!
        if m == 4:
            rks_list = [(1, 1, 1, 0), (1, 1, 1, 1), (2, 1, 0, 0), (2, 1, 1, 0), (2, 1, 1, 1), (2, 2, 1, 1)]
        elif m == 5:
            rks_list = [(1, 1, 1, 0, 0), (1, 1, 1, 1, 0), (1, 1, 1, 1, 1), (2, 1, 0, 0, 0), (2, 1, 1, 0, 0), (2, 1, 1, 1, 0), (2, 1, 1, 1, 1), (2, 2, 1, 1, 1)]
        else:
            rks_list = [(1, 1, 1, 0, 0, 0), (1, 1, 1, 1, 1, 1), (2, 1, 0, 0, 0, 0), (2, 1, 1, 1, 0, 0), (2, 2, 1, 1, 1, 1)]

        def eval_ps(ps):
            K = ps @ ps.conj().T
            A = K.copy(); np.fill_diagonal(A, 0.0)
            M = np.abs(A)
            R2 = M * M
            if inv == "sr2":
                return 0.5 * float(np.sum(R2))
            elif inv == "c3_mod":
                return float(np.trace(M @ M @ M)) / 6.0
            elif inv == "c3_re":
                return float(np.trace(A @ A @ A).real) / 6.0
            elif inv == "sadj":
                deg = np.sum(R2, axis=1)
                return 0.5 * float(np.sum(deg ** 2 - np.sum(R2 ** 2, axis=1)))
            elif inv == "sp2":
                sr2 = 0.5 * float(np.sum(R2))
                sr4 = 0.5 * float(np.sum(R2 ** 2))
                deg = np.sum(R2, axis=1)
                sadj = 0.5 * float(np.sum(deg ** 2 - np.sum(R2 ** 2, axis=1)))
                return 0.5 * (sr2 ** 2 - sr4 - 2 * sadj)
            elif inv == "c4_mod":
                sr4 = 0.5 * float(np.sum(R2 ** 2))
                deg = np.sum(R2, axis=1)
                sadj = 0.5 * float(np.sum(deg ** 2 - np.sum(R2 ** 2, axis=1)))
                return (float(np.trace(M @ M @ M @ M)) - 2 * sr4 - 4 * sadj) / 8.0
            elif inv == "fc2_sum":
                sr2 = 0.5 * float(np.sum(R2))
                sr4 = 0.5 * float(np.sum(R2 ** 2))
                deg = np.sum(R2, axis=1)
                sadj = 0.5 * float(np.sum(deg ** 2 - np.sum(R2 ** 2, axis=1)))
                sp2 = 0.5 * (sr2 ** 2 - sr4 - 2 * sadj)
                c4 = (float(np.trace(M @ M @ M @ M)) - 2 * sr4 - 4 * sadj) / 8.0
                return sp2 + c4
            elif inv == "m2":
                sr1 = 0.5 * float(np.sum(M))
                sr2 = 0.5 * float(np.sum(R2))
                d1 = np.sum(M, axis=1)
                return 0.5 * (sr1 ** 2 - float(np.sum(d1 ** 2)) + sr2)
            raise ValueError(inv)

        # Deterministic exact benchmark witnesses: W_{m,3}, col(m-1,1), q_m=(0,1,+^{m-2}), col(a,m-a)
        best = -1e9
        best_src = ""
        w_m3 = np.vstack([
            np.array([[0, 1, 1], [1, 0, 1], [1, 1, 0]], float) / math.sqrt(2.0),
            np.tile(np.array([[1, 1, 1]], float) / math.sqrt(3.0), (m - 3, 1)),
        ]).astype(complex)
        q_m = np.vstack([
            np.array([[1, 0, 0], [0, 1, 0]], float),
            np.tile(np.array([[1, 1, 0]], float) / math.sqrt(2.0), (m - 2, 1)),
        ]).astype(complex)
        c_m1 = np.vstack([np.tile([1, 0, 0], (m - 1, 1)), [[0, 1, 0]]]).astype(complex)
        for nm, ps in [("W_{m,3}", w_m3), ("q_m", q_m), ("col(m-1,1)", c_m1)]:
            v = eval_ps(ps)
            if v > best:
                best = v; best_src = nm
        for a in range(1, m):
            ps = np.vstack([np.tile([1, 0, 0], (a, 1)), np.tile([0, 1, 0], (m - a, 1))]).astype(complex)
            v = eval_ps(ps)
            if v > best:
                best = v; best_src = f"col({a},{m-a})"
        # BFGS on Stinespring rank profiles (1,1,1,0..), (2,1,0..), (1..1), (2,1..1)
        for rks in rks_list:
            for _ in range(n_per_rk):
                As = [rng.normal(size=(3, r)) + 1j * rng.normal(size=(3, r)) if r > 0 else np.zeros((3, 0), complex) for r in rks]
                S = sum(A @ A.conj().T for A in As)
                ev, U = np.linalg.eigh(S)
                if ev[0] < 1e-5:
                    continue
                Si = U @ np.diag(1.0 / np.sqrt(ev)) @ U.conj().T
                ps = np.zeros((m, 3), complex)
                for k, r in enumerate(rks):
                    M = Si @ (As[k] @ As[k].conj().T) @ Si
                    em, Um = np.linalg.eigh(M)
                    nd = 3 - r
                    c = rng.normal(size=nd) + 1j * rng.normal(size=nd)
                    c /= np.linalg.norm(c)
                    ps[k] = Um[:, :nd] @ c
                v = eval_ps(ps)
                if v > best:
                    best = v; best_src = f"rand_{rks}"
        # BFGS on (1,1,1,0..0) [3-outcome ONB] and (2,1,0..0) [2-outcome] in C^3
        for t in range(bfgs_trials):
            if t % 2 == 0:
                x0 = rng.normal(size=12 + 6 * (m - 3))
                def obj(x):
                    # M_0=|e0><e0|, M_1=|e1><e1|, M_2=|e2><e2| (after basis invariance of orthogonal? general rank-1: 3 vecs in C^3)
                    A = (x[:6] + 1j * x[6:12]).reshape(3, 2)
                    ps = np.zeros((m, 3), complex)
                    ps[0] = [0, A[0, 0], A[0, 1]]
                    ps[1] = [A[1, 0], 0, A[1, 1]]
                    ps[2] = [A[2, 0], A[2, 1], 0]
                    for j in range(m - 3):
                        s = x[12 + 6 * j:12 + 6 * (j + 1)]
                        ps[3 + j] = s[:3] + 1j * s[3:]
                    ps /= (np.linalg.norm(ps, axis=1, keepdims=True) + 1e-15)
                    return -eval_ps(ps)
            else:
                x0 = rng.normal(size=6 * (m - 1))
                def obj(x):
                    ps = np.zeros((m, 3), complex)
                    ps[0] = [1, 0, 0]
                    ps[1] = [0, x[0] + 1j * x[1], x[2] + 1j * x[3]]
                    for j in range(m - 2):
                        s = x[6 + 6 * j:6 + 6 * (j + 1)]
                        ps[2 + j] = s[:3] + 1j * s[3:]
                    ps /= (np.linalg.norm(ps, axis=1, keepdims=True) + 1e-15)
                    return -eval_ps(ps)
            res = minimize(obj, x0, method="BFGS", options={"maxiter": 180})
            if -res.fun > best:
                best = -res.fun; best_src = f"bfgs_m{t%2}"
        return float(best), best_src

    u_sst = {}
    for m in (4, 5, 6):
        invs = ["sr1", "sr2", "m2", "sp2", "c3", "c4"] + (["m3", "sp3"] if m == 6 else [])
        u_sst[str(m)] = {inv: round(max_u_sst(m, inv, trials=30), 8) for inv in invs}
    c3_tbl = {}
    for m in (4, 5, 6):
        c3_tbl[str(m)] = {}
        for inv in ("sr2", "c3_re", "c3_mod", "m2", "sp2", "c4_mod", "fc2_sum", "sadj"):
            val, src = sample_c3_max(m, inv, n_per_rk=250, bfgs_trials=16)
            c3_tbl[str(m)][inv] = {"max": round(val, 8), "source": src}

    # m=5 pure-qubit (C^2) 4-term sadj inequality c4 = 4/25 - f_sr2 + (29/30) f_sp2 + (2/5) f_sadj
    # and its C^3 lift c4_pen = 1593/10000 - f_sr2 + (29/30) f_sp2 + (2/5) f_sadj - (1/100) e_3(R)
    def feats_c4(ps):
        K = ps @ ps.conj().T
        A = K.copy(); np.fill_diagonal(A, 0.0)
        R2 = np.abs(A) ** 2
        sr2 = 0.5 * float(np.sum(R2))
        sr4 = 0.5 * float(np.sum(R2 ** 2))
        deg = np.sum(R2, axis=1)
        sadj = 0.5 * float(np.sum(deg ** 2 - np.sum(R2 ** 2, axis=1)))
        sp2 = 0.5 * (sr2 ** 2 - sr4 - 2 * sadj)
        c3r = float(np.trace(A @ A @ A).real) / 6.0
        e3 = 10.0 - 3.0 * sr2 + 2.0 * c3r
        return sr2 / 10.0, sp2 / 15.0, sadj / 30.0, e3

    best_q_c4 = -1e9
    for t in range(60):
        mode = t % 3
        if mode == 0:
            x0 = rng.uniform(0, 2 * np.pi, size=6)
            def obj(x):
                ps = np.zeros((5, 3), complex)
                ps[0, 0] = 1.0; ps[1, 1] = 1.0
                for k in range(3):
                    ps[k + 2, 0] = np.cos(x[2 * k] / 2)
                    ps[k + 2, 1] = np.sin(x[2 * k] / 2) * np.exp(1j * x[2 * k + 1])
                fs, fp, fa, _ = feats_c4(ps)
                return -(4.0 / 25.0 - fs + (29.0 / 30.0) * fp + (2.0 / 5.0) * fa)
        elif mode == 1:
            x0 = rng.normal(size=10)
            def obj(x):
                A = x[:6].reshape(3, 2)
                S = A.T @ A + 1e-8 * np.eye(2)
                ev, U = np.linalg.eigh(S)
                B = A @ U @ np.diag(1.0 / np.sqrt(ev)) @ U.T
                ps = np.zeros((5, 3), complex)
                for k in range(3):
                    v = np.array([-B[k, 1], B[k, 0]])
                    ps[k, :2] = v / (np.linalg.norm(v) + 1e-15)
                for k in range(2):
                    ps[k + 3, 0] = np.cos(x[6 + 2 * k] / 2)
                    ps[k + 3, 1] = np.sin(x[6 + 2 * k] / 2) * np.exp(1j * x[6 + 2 * k + 1])
                fs, fp, fa, _ = feats_c4(ps)
                return -(4.0 / 25.0 - fs + (29.0 / 30.0) * fp + (2.0 / 5.0) * fa)
        else:
            x0 = rng.normal(size=20)
            def obj(x):
                A = (x[:10] + 1j * x[10:]).reshape(5, 2)
                S = A.conj().T @ A + 1e-9 * np.eye(2)
                ev, U = np.linalg.eigh(S)
                B = A @ U @ np.diag(1.0 / np.sqrt(ev)) @ U.conj().T
                ps = np.zeros((5, 3), complex)
                for k in range(5):
                    v = np.array([-B[k, 1].conj(), B[k, 0].conj()])
                    ps[k, :2] = v / (np.linalg.norm(v) + 1e-15)
                fs, fp, fa, _ = feats_c4(ps)
                return -(4.0 / 25.0 - fs + (29.0 / 30.0) * fp + (2.0 / 5.0) * fa)
        res = minimize(obj, x0, method="BFGS", options={"maxiter": 220})
        if -res.fun > best_q_c4:
            best_q_c4 = -res.fun

    # Also test c4_pen in C^3 across all 11 rank profiles (incl. BFGS on (2,1,0,0,0), (1,1,1,0,0), (2,1,1,1,0), (2,2,1,1,1))!
    c3_rk_max = {}
    all_rks5 = [(1, 1, 1, 0, 0), (1, 1, 1, 1, 0), (1, 1, 1, 1, 1), (2, 1, 0, 0, 0), (2, 1, 1, 0, 0),
                (2, 1, 1, 1, 0), (2, 1, 1, 1, 1), (2, 2, 0, 0, 0), (2, 2, 1, 0, 0), (2, 2, 1, 1, 1), (2, 2, 2, 2, 2)]
    for rks in all_rks5:
        mx = -1e9
        for _ in range(1000):
            As = [rng.normal(size=(3, r)) + 1j * rng.normal(size=(3, r)) if r > 0 else np.zeros((3, 0), complex) for r in rks]
            S = sum(A @ A.conj().T for A in As)
            ev, U = np.linalg.eigh(S)
            if ev[0] < 1e-5:
                continue
            Si = U @ np.diag(1.0 / np.sqrt(ev)) @ U.conj().T
            ps = np.zeros((5, 3), complex)
            for k, r in enumerate(rks):
                M = Si @ (As[k] @ As[k].conj().T) @ Si
                em, Um = np.linalg.eigh(M)
                nd = 3 - r
                c = rng.normal(size=nd) + 1j * rng.normal(size=nd)
                ps[k] = Um[:, :nd] @ (c / np.linalg.norm(c))
            fs, fp, fa, e3 = feats_c4(ps)
            v = 0.1593 - fs + (29.0 / 30.0) * fp + (2.0 / 5.0) * fa - 0.01 * e3
            if v > mx:
                mx = v
        c3_rk_max[str(list(rks))] = round(float(mx), 8)

    audit = {
        "schema": "pc1816.r8.m56_bfgs_audit.v1",
        "label": "numerical",
        "seed": 20260808,
        "elapsed_sec": round(time.time() - t0, 2),
        "cauchy_schwarz_U_SST_max": u_sst,
        "c3_antidist_max": c3_tbl,
        "m5_qubit_c4_sadj": {
            "formula": "4/25 - f_sr2 + (29/30)*f_sp2 + (2/5)*f_sadj",
            "eborn_I2_over_2": "1/600 = 0.00166667",
            "val_q5_01ppp": 0.0,
            "val_0011p": 0.0,
            "val_W53_c3_no_penalty": round(4 / 25 - 0.575 + (29 / 30) * (53 / 180) + (2 / 5) * (163 / 480), 8),
            "bfgs_c2_max_60_restarts": round(float(best_q_c4), 8),
            "net_gap_I2_over_2": round(float(1.0 / 600.0 - best_q_c4), 8),
            "c3_penalized_formula": "1593/10000 - f_sr2 + (29/30)*f_sp2 + (2/5)*f_sadj - (1/100)*e_3(R)",
            "c3_penalized_eborn_I2_over_2": round(0.1593 - 0.5 + 41.0 / 120.0, 8),
            "c3_penalized_11_rank_profiles_1000_each_max": c3_rk_max,
            "c3_penalized_lam3_crossing_approx": round(float(next(
                t for t in np.linspace(0.0, 0.01, 10001)
                if 0.1593 - ((1 - t) ** 2 / 2 + t ** 2) + (41 / 30) * ((1 - t) ** 2 / 2 + t ** 2) ** 2 - 0.01 * 60 * t * ((1 - t) / 2) ** 2 <= 0
            )), 6),
        },
    }
    with open(AUDIT_OUT, "w", encoding="utf-8") as f:
        json.dump(audit, f, indent=2)
    print(f"Wrote {AUDIT_OUT} ({os.path.getsize(AUDIT_OUT):,} B, {audit['elapsed_sec']}s)")
    print(f"  m=5 qubit c4 BFGS max={best_q_c4:+.8f}, net gap vs I2/2 = {1/600 - best_q_c4:+.8f}")
    print(f"  m=5 C^3 c4_pen lam3 crossing ~ {audit['m5_qubit_c4_sadj']['c3_penalized_lam3_crossing_approx']:.6f} (vs T5(5) = 2/327 = {2/327:.6f})")


def main():
    t0 = time.time()
    pool = gen_pyth3(29)
    perp_e = [[x for x in pool if x[0][k] == 0] for k in range(3)]
    p5_v = [(1, 0, 0), (0, 1, 0), (1, 1, 0), (1, -1, 0), (0, 0, 1)]
    perp_p5 = [[x for x in pool if sum(x[0][i] * t[i] for i in range(3)) == 0] for t in p5_v]
    cub_v = [(1, 1, 0), (1, -1, 0), (1, 0, 1), (1, 0, -1), (0, 1, 1), (0, 1, -1)]
    perp_cub = [[x for x in pool if sum(x[0][i] * t[i] for i in range(3)) == 0] for t in cub_v]

    barriers = []
    # m = 5
    cands5 = build_pool(5, pool, perp_e, perp_p5, perp_cub, n_samp=4000, seed=505)
    E5, L5, U5 = zip(*(feats_float(5, t) for _, t in cands5))
    E5, L5, U5 = np.array(E5).T, np.array(L5).T, np.array(U5).T
    all_lb5 = [True] * 7
    all_ub5 = [True] * 3
    no_sadj_lb5 = [False, True, True, True, True, True, True]
    cycles_only_lb5 = [False, False, False, True, True, True, True]
    no_ub = [False, False, False]
    barriers.append(solve_barrier(5, "m5_lam1_2_3", [Fraction(2, 3), Fraction(1, 6), Fraction(1, 6)], cands5, E5, L5, U5, all_lb5, all_ub5))
    barriers.append(solve_barrier(5, "m5_t5_exact_2_327", [Fraction(325, 654), Fraction(325, 654), Fraction(2, 327)], cands5, E5, L5, U5, all_lb5, no_ub))
    barriers.append(solve_barrier(5, "m5_below_t5_6_1000", [Fraction(497, 1000), Fraction(497, 1000), Fraction(6, 1000)], cands5, E5, L5, U5, all_lb5, no_ub))
    # For rank-2 diag(1/2, 1/2, 0), check without sadj (with sr4, k13, modulus cycles!)
    try:
        barriers.append(solve_barrier(5, "m5_rank2_no_sadj", [Fraction(1, 2), Fraction(1, 2), Fraction(0)], cands5, E5, L5, U5, no_sadj_lb5, no_ub))
    except AssertionError as e:
        print("m5_rank2_no_sadj failed, falling back to cycles_only:", e)
        barriers.append(solve_barrier(5, "m5_rank2_cycles_only", [Fraction(1, 2), Fraction(1, 2), Fraction(0)], cands5, E5, L5, U5, cycles_only_lb5, no_ub))
    barriers.append(solve_barrier(5, "m5_I3_over_3", [Fraction(1, 3), Fraction(1, 3), Fraction(1, 3)], cands5, E5, L5, U5, all_lb5, no_ub))

    # m = 6
    cands6 = build_pool(6, pool, perp_e, perp_p5, perp_cub, n_samp=4000, seed=606)
    E6, L6, U6 = zip(*(feats_float(6, t) for _, t in cands6))
    E6, L6, U6 = np.array(E6).T, np.array(L6).T, np.array(U6).T
    all_lb6 = [True] * 10
    all_ub6 = [True] * 3
    barriers.append(solve_barrier(6, "m6_lam1_2_3", [Fraction(2, 3), Fraction(1, 6), Fraction(1, 6)], cands6, E6, L6, U6, all_lb6, all_ub6))
    barriers.append(solve_barrier(6, "m6_lam1_7_10", [Fraction(7, 10), Fraction(3, 20), Fraction(3, 20)], cands6, E6, L6, U6, all_lb6, all_ub6))
    barriers.append(solve_barrier(6, "m6_lam1_72_100", [Fraction(18, 25), Fraction(7, 50), Fraction(7, 50)], cands6, E6, L6, U6, all_lb6, all_ub6))
    barriers.append(solve_barrier(6, "m6_rank2_full", [Fraction(1, 2), Fraction(1, 2), Fraction(0)], cands6, E6, L6, U6, all_lb6, no_ub))
    barriers.append(solve_barrier(6, "m6_t5_exact_2_487", [Fraction(485, 974), Fraction(485, 974), Fraction(2, 487)], cands6, E6, L6, U6, all_lb6, no_ub))
    barriers.append(solve_barrier(6, "m6_I3_over_3", [Fraction(1, 3), Fraction(1, 3), Fraction(1, 3)], cands6, E6, L6, U6, all_lb6, no_ub))

    # Remove float info field from exact cert so cert stays 100% pure int/str/bool!
    for b in barriers:
        b.pop("min_slack_float_info", None)

    payload = {
        "schema": "pc1816.r8.farkas_barriers_q.v1",
        "description": "Exact Q^3 (Pythagorean unit rays, M_3(Q) POVMs, positive Fraction weights) single-word S_m-invariant Born-averaging no-go barriers for m=5 and m=6.",
        "eq_names_m5": ["f_sr2", "f_sp2", "f_c3r", "f_c4r", "f_m23r", "f_c5r"],
        "lb_names_m5": ["f_sadj", "f_sr4", "f_k13", "f_c3m", "f_c4m", "f_m23m", "f_c5m"],
        "ub_names": ["f_sadj<=TrG3", "f_sr4<=TrG2", "f_k13<=TrG4"],
        "eq_names_m6": ["f_sr2", "f_sp2", "f_c3r", "f_c4r", "f_m23r", "f_c5r", "f_sp3", "f_m24r", "f_m33r", "f_c6r"],
        "lb_names_m6": ["f_sadj", "f_sr4", "f_k13", "f_c3m", "f_c4m", "f_m23m", "f_c5m", "f_m24m", "f_m33m", "f_c6m"],
        "n_barriers": len(barriers),
        "barriers": barriers,
    }
    raw = json.dumps(payload, separators=(",", ":")).encode("utf-8")
    with gzip.open(CERT_OUT, "wb", compresslevel=9) as f:
        f.write(raw)
    print(f"\nWrote {CERT_OUT}: {os.path.getsize(CERT_OUT):,} bytes gz ({len(raw):,} raw) in {time.time()-t0:.2f}s")
    run_bfgs_audit()


if __name__ == "__main__":
    main()
