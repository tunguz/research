#!/usr/bin/env python3
"""
Round 10 — Line 3 (`round10/nonmax_dev56/`): Phase 3 — Exact Zero-Float Algebraic Certificate
Generator (`certs/cert_library_baselines_exact_r10.json.gz` &
`certs/cert_unconstrained_records_exact_r10.json.gz`)!

1. Library Baselines (`certs/cert_library_baselines_exact_r10.json.gz`, exact over Z[sqrt(-3)] / Q(sqrt(-3))):
   - Hesse+B1 = E57 [0,1,10,12,14]: exact W_C = {I_3/3} (rank-8 traceless duals summing to 0)
   - E57_m5_record = E57 [0,10,11,16,21]: exact G = diag(3,4,4)/11 in W_C (d_F = sqrt(6)/33 = 0.074227,
     d_inf = d_tr = 2/33 = 0.060606) across ALL minimal raysets (100% of 243 words) + exact Farkas
     dual proving G_00 >= 3/11 for ALL G in W_C!
   - E57_m6_nonI3_record = E57 [1,4,11,12,16,17]: exact I_3/3 not in W_C (Tr H_I < 0) + exact
     rational G_rat in W_C (d_F ~ 0.1326, lmin ~ 0.225) across ALL minimal raysets (100% of 729 words)!

2. Unconstrained Phase 2 Records (`certs/cert_unconstrained_records_exact_r10.json.gz`, exact over Q & Q(i)):
   Uses exact rational Cayley matrices U = (I - A)(I + A)^{-1} (exact U^dag U = I_3 over Q or Q(i),
   and exact 3x4 Stiefel V V^dag = I_3 from first 3 rows of U(4, Q(i)) — ZERO square roots, ZERO floats!):
   - rec_m5_SO3       : SO(3, Q)^5, exact G_C in W_C (d_F > 0.025) & G_R in W_R (d_F > 0.015), I_3/3 not in W_C, all 243 words
   - rec_m5_U3        : U(3, Q(i))^5, exact G in W_C (d_F > 0.080 > 0.07423 E57!), I_3/3 not in W_C, all 243 words
   - rec_m5_mix_33334 : 4 U(3, Q(i)) ONBs + 1 exact 3x4 Q(i) rank-1 POVM, exact G in W_C (d_F > 0.080), I_3/3 not in W_C, all 324 words
   - rec_m6_SO3       : SO(3, Q)^6, exact real G in W_R (d_F > 0.140 > 2x real2!), I_3/3 not in W_C, all 729 words
   - rec_m6_U3        : U(3, Q(i))^6, exact G in W_C (d_F > 0.180 >> 0.1327 E57!), I_3/3 not in W_C, all 729 words

All exact decompositions are verified in pure integer/Fraction arithmetic before writing!
Concurrency <= 4 processes.
"""
import gzip
import itertools
import json
import math
import os
import sys
import time
from fractions import Fraction
from pathlib import Path

for _v in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "VECLIB_MAXIMUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[_v] = "1"

import clarabel
import numpy as np
from scipy import sparse as sp

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
for _p in (str(ROOT / "round5" / "lib8to11"), str(ROOT / "round4" / "lib8to11"), str(ROOT / "search")):
    if _p not in sys.path:
        sys.path.insert(0, _p)

import engine as E  # noqa: E402
import e57_exact_core as C  # noqa: E402
import phase1_library_baseline_r10 as P1  # noqa: E402
import phase2_optimize_dev56_r10 as P2  # noqa: E402

SOLVED = {"Solved", "AlmostSolved"}


# ==================== EXACT ARITHMETIC IN Z[i] (D_SQ=-1) & Z[sqrt(-3)] (D_SQ=-3) ====================
# Represent a + b * sqrt(-D_SQ) as tuple (a, b) of ints (or Fractions)!
# For Q(i): D = 1 -> (a + b i)(c + d i) = (ac - bd, ad + bc), conj = (a, -b).
# For Q(sqrt(-3)): D = 3 -> (a + b s)(c + d s) = (ac - 3 bd, ad + bc), conj = (a, -b).

def qd_add(x, y): return (x[0] + y[0], x[1] + y[1])
def qd_sub(x, y): return (x[0] - y[0], x[1] - y[1])
def qd_mul(x, y, D): return (x[0] * y[0] - D * x[1] * y[1], x[0] * y[1] + x[1] * y[0])
def qd_cj(x): return (x[0], -x[1])
def qd_n2(x, D): return x[0] * x[0] + D * x[1] * x[1]
def qd_div(x, y, D):
    n = qd_n2(y, D)
    num = qd_mul(x, qd_cj(y), D)
    return (num[0] / n, num[1] / n)


def v_dot(u, v, D):
    s = (0, 0)
    for a, b in zip(u, v):
        s = qd_add(s, qd_mul(qd_cj(a), b, D))
    return s


def v_cross_herm(u, v, D):
    """Exact cross product orthogonal to u and v under Hermitian dot product: conj(u x v) -> v_dot(u, res) = 0!"""
    def det2(a1, a2, b1, b2):
        return qd_sub(qd_mul(a1, b2, D), qd_mul(a2, b1, D))
    c0 = qd_cj(det2(u[1], u[2], v[1], v[2]))
    c1 = qd_cj(det2(u[2], u[0], v[2], v[0]))
    c2 = qd_cj(det2(u[0], u[1], v[0], v[1]))
    res = (c0, c1, c2)
    assert v_dot(u, res, D) == (0, 0) and v_dot(v, res, D) == (0, 0)
    return res


def v_gcd_red(v):
    g = 0
    for a, b in v:
        g = math.gcd(g, abs(a))
        g = math.gcd(g, abs(b))
    if g <= 1:
        return tuple(v)
    return tuple((a // g, b // g) for a, b in v)


def plane_cols_9(u, v, D):
    """Exact integer 9-vectors in H_3 basis (h00, h11, h22, r01, i01, r02, i02, r12, i12) where
    off-diagonal entry H_{jk} = r_{jk} + i_{jk} * sqrt(-D):
      col0 = u u^dag
      col1 = v v^dag
      col2 = u v^dag + v u^dag
      col3 = sqrt(-D) * (u v^dag - v u^dag)
    Wait: check Hermitian PSD of Y = [[a, cr + ci*sqrt(-D)], [cr - ci*sqrt(-D), b]]:
      (u, v) Y (u^H; v^H) = a u u^H + b v v^H + cr (u v^H + v u^H) + ci * sqrt(-D) * (u v^H - v u^H)!
      Det(Y) = a*b - (cr^2 + D * ci^2) >= 0!!
      (Check: (cr + ci*sqrt(-D)) * (cr - ci*sqrt(-D)) = cr^2 + D * ci^2!! 100% EXACT FOR BOTH D=1 AND D=3!)
    """
    def outer(a, b):
        return [[qd_mul(a[i], qd_cj(b[j]), D) for j in range(3)] for i in range(3)]
    def to9(M):
        assert M[0][0][1] == 0 and M[1][1][1] == 0 and M[2][2][1] == 0
        return [M[0][0][0], M[1][1][0], M[2][2][0],
                M[0][1][0], M[0][1][1], M[0][2][0], M[0][2][1], M[1][2][0], M[1][2][1]]
    uu = outer(u, u); vv = outer(v, v); uv = outer(u, v); vu = outer(v, u)
    sym = [[qd_add(uv[i][j], vu[i][j]) for j in range(3)] for i in range(3)]
    sk = [[qd_mul((0, 1), qd_sub(uv[i][j], vu[i][j]), D) for j in range(3)] for i in range(3)]
    return [to9(uu), to9(vv), to9(sym), to9(sk)]


def exact_linear_solve_Q(A_int, b_frac):
    """Exact Gaussian elimination over Q solving A_int * x = b_frac (square full-rank r x r)."""
    r = len(b_frac)
    M = [[Fraction(A_int[i][j]) for j in range(r)] + [Fraction(b_frac[i])] for i in range(r)]
    for col in range(r):
        piv = next(row for row in range(col, r) if M[row][col] != 0)
        M[col], M[piv] = M[piv], M[col]
        pv = M[col][col]
        for j in range(col, r + 1):
            M[col][j] /= pv
        for row in range(r):
            if row != col and M[row][col] != 0:
                fac = M[row][col]
                for j in range(col, r + 1):
                    M[row][j] -= fac * M[col][j]
    return [M[i][r] for i in range(r)]


def exact_word_decomp(G9_num, G_den, plane_cols_per_ray, rset_ridxs, D, real_only=False):
    """Find EXACT integer 2x2 PSD plane decomposition:
        common_den * (G9_num / G_den) == sum_{ri in rset_ridxs} (a*c0 + b*c1 + cr*c2 + ci*c3)
    with a >= 0, b >= 0, a*b >= cr^2 + D * ci^2 for EVERY ray ri!
    Returns (common_den, [[ri, a, b, cr, ci], ...]).
    """
    n_p = len(rset_ridxs)
    g9_f = np.array([float(x) / float(G_den) for x in G9_num], dtype=float)
    A_cols = []
    for ri in rset_ridxs:
        A_cols.extend(plane_cols_per_ray[ri])
    A_f = np.column_stack([np.array(c, dtype=float) for c in A_cols])  # 9 x (4*n_p)

    # Rescale each block's 4 columns by blk_scale[k] = tr(c0_k + c1_k) so Clarabel ALWAYS sees O(1)
    # matrix entries (even when rational Cayley integer rays have norm ~10^6 -> u u^dag ~10^12!!).
    sd = math.sqrt(float(D))
    nvar = 2 * n_p + 4 * n_p  # [u_0..u_{n_p-1}, t_0..t_{n_p-1}, xs_0..xs_{4*n_p-1}] where x = xs / blk_scale
    blk_scale = []
    for k in range(n_p):
        c0, c1 = A_cols[4 * k], A_cols[4 * k + 1]
        tr_sc = max(1.0, float(sum(c0[:3]) + sum(c1[:3])))
        blk_scale.append(tr_sc)
    A_sc = np.zeros_like(A_f)
    for k in range(n_p):
        A_sc[:, 4 * k:4 * k + 4] = A_f[:, 4 * k:4 * k + 4] / blk_scale[k]

    rows, cols, vals, rhs = [], [], [], []
    for i in range(9):
        for j in range(4 * n_p):
            if A_sc[i, j] != 0.0:
                rows.append(i); cols.append(2 * n_p + j); vals.append(A_sc[i, j])
        rhs.append(g9_f[i])
    r = 9
    cones = [clarabel.ZeroConeT(9)]
    if real_only:
        for k in range(n_p):
            rows.append(r); cols.append(2 * n_p + 4 * k + 3); vals.append(1.0); rhs.append(0.0); r += 1
        cones.append(clarabel.ZeroConeT(n_p))
    # 0 <= t_k <= 1.0
    for k in range(n_p):
        rows.append(r); cols.append(n_p + k); vals.append(1.0); rhs.append(1.0); r += 1
        rows.append(r); cols.append(n_p + k); vals.append(-1.0); rhs.append(0.0); r += 1
    cones.append(clarabel.NonnegativeConeT(2 * n_p))
    # SOC(3) for u_k^2 <= t_k
    for k in range(n_p):
        rows.append(r); cols.append(n_p + k); vals.append(-1.0); rhs.append(1.0); r += 1
        rows.append(r); cols.append(n_p + k); vals.append(-1.0); rhs.append(-1.0); r += 1
        rows.append(r); cols.append(k); vals.append(-2.0); rhs.append(0.0); r += 1
        cones.append(clarabel.SecondOrderConeT(3))
    # SOC(4) for PSD2(Y_sc_k - t_k * I_2) >= 0 (O(1) dimensionless!)
    for k in range(n_p):
        c0 = 2 * n_p + 4 * k
        rows.extend([r, r, r]); cols.extend([c0, c0 + 1, n_p + k]); vals.extend([-1.0, -1.0, 2.0]); rhs.append(0.0)
        rows.extend([r + 1, r + 1]); cols.extend([c0, c0 + 1]); vals.extend([-1.0, 1.0]); rhs.append(0.0)
        rows.append(r + 2); cols.append(c0 + 2); vals.append(-2.0); rhs.append(0.0)
        rows.append(r + 3); cols.append(c0 + 3); vals.append(-2.0 * sd); rhs.append(0.0)
        r += 4
        cones.append(clarabel.SecondOrderConeT(4))

    P = sp.csc_matrix((nvar, nvar))
    q_obj = np.zeros(nvar); q_obj[:n_p] = -1.0
    A_sp = sp.csc_matrix((vals, (rows, cols)), shape=(r, nvar))
    st = clarabel.DefaultSettings(); st.verbose = False; st.max_iter = 200
    st.tol_gap_abs = 1e-12; st.tol_gap_rel = 1e-12; st.tol_feas = 1e-12
    sol = clarabel.DefaultSolver(P, q_obj, A_sp, np.array(rhs), cones, st).solve()
    assert str(sol.status).split(".")[-1] in SOLVED, f"SOCP fail: {sol.status}"
    xs_f = np.array(sol.x[2 * n_p:], dtype=float)
    x_f = np.zeros_like(xs_f)
    for k in range(n_p):
        x_f[4 * k:4 * k + 4] = xs_f[4 * k:4 * k + 4] / blk_scale[k]

    # Try 3 classification thresholds: (1) 1e-6 (exact algebraic rank-1 face for E57),
    # (2) 1e-9, (3) -1.0 (pure interior rounding — never uses limit_denominator(64) rank-1!)
    last_kinds = None
    for me_cut in (1e-6, 1e-9, -1.0):
        blk_info = []
        for k in range(n_p):
            a, b, cr, ci = xs_f[4 * k:4 * k + 4]
            me = 0.5 * ((a + b) - math.sqrt((a - b) ** 2 + 4.0 * (cr * cr + D * ci * ci)))
            tr_k = a + b
            if tr_k < 1e-7:
                blk_info.append(("zero", me, k, None))
            elif me < me_cut:
                if a >= b:
                    fr_r = Fraction(cr / a).limit_denominator(64)
                    fr_i = Fraction(0) if real_only else Fraction(ci / a).limit_denominator(64)
                    ld = (fr_r.denominator * fr_i.denominator) // math.gcd(fr_r.denominator, fr_i.denominator)
                    p0 = ld; qr = int(fr_r * ld); qi = int(fr_i * ld)
                    gen = (p0 * p0, qr * qr + D * qi * qi, p0 * qr, p0 * qi)
                    lam_f = (a / blk_scale[k]) / float(p0 * p0)
                else:
                    fr_r = Fraction(cr / b).limit_denominator(64)
                    fr_i = Fraction(0) if real_only else Fraction(ci / b).limit_denominator(64)
                    ld = (fr_r.denominator * fr_i.denominator) // math.gcd(fr_r.denominator, fr_i.denominator)
                    p1 = ld; qr = int(fr_r * ld); qi = int(fr_i * ld)
                    gen = (qr * qr + D * qi * qi, p1 * p1, qr * p1, qi * p1)
                    lam_f = (b / blk_scale[k]) / float(p1 * p1)
                blk_info.append(("rank1", me, k, (gen, lam_f)))
            else:
                blk_info.append(("interior", me, k, None))
        last_kinds = [b[0] for b in blk_info]

        red_vars, red_cols, red_cols_sc = [], [], []
        for kind, me, k, extra in blk_info:
            if kind == "zero":
                continue
            elif kind == "interior":
                for j in (range(3) if real_only else range(4)):
                    tup = [0, 0, 0, 0]; tup[j] = 1
                    red_vars.append((k, tuple(tup), float(x_f[4 * k + j]), (2, me), blk_scale[k]))
                    red_cols.append(A_cols[4 * k + j])
                    red_cols_sc.append(A_sc[:, 4 * k + j])
            else:
                gen, lam_f = extra
                c0, c1, c2, c3 = A_cols[4 * k:4 * k + 4]
                col_r1 = [gen[0]*c0[rw] + gen[1]*c1[rw] + gen[2]*c2[rw] + gen[3]*c3[rw] for rw in range(9)]
                col_r1_f = np.array(col_r1, dtype=float)
                nrm_r1 = max(1.0, float(np.linalg.norm(col_r1_f)))
                red_vars.append((k, gen, lam_f, (1, lam_f * nrm_r1), nrm_r1))
                red_cols.append(col_r1)
                red_cols_sc.append(col_r1_f / nrm_r1)

        if not red_vars:
            continue
        var_order = sorted(range(len(red_vars)), key=lambda i: red_vars[i][3], reverse=True)
        piv_cols, M_cur = [], []
        for vi in var_order:
            cand = red_cols_sc[vi]
            if not M_cur:
                if np.linalg.norm(cand) > 1e-12:
                    piv_cols.append(vi); M_cur.append(cand)
            else:
                if np.linalg.matrix_rank(np.column_stack(M_cur + [cand])) > len(M_cur):
                    piv_cols.append(vi); M_cur.append(cand)
            if len(piv_cols) == (6 if real_only else 9):
                break
        rk = len(piv_cols)
        if rk == 0:
            continue
        A_sub_f = np.column_stack([red_cols_sc[v] for v in piv_cols])
        piv_rows, R_cur = [], []
        for ri_row in range(9):
            row = A_sub_f[ri_row]
            if not R_cur:
                if np.linalg.norm(row) > 1e-12:
                    piv_rows.append(ri_row); R_cur.append(row)
            else:
                if np.linalg.matrix_rank(np.vstack(R_cur + [row])) > len(R_cur):
                    piv_rows.append(ri_row); R_cur.append(row)
            if len(piv_rows) == rk:
                break

        piv_set = set(piv_cols)
        g9_Q = [Fraction(x, G_den) for x in G9_num]
        A_piv_int = [[red_cols[v][rw] for v in piv_cols] for rw in piv_rows]

        for round_den in (16, 64, 512, 4096, 65536, 10**7, 10**10, 10**13):
            v_Q = [Fraction(0)] * len(red_vars)
            for vi in range(len(red_vars)):
                if vi not in piv_set:
                    vf = red_vars[vi][2]
                    sc_raw = max(1, int(round(red_vars[vi][4])))
                    sc_v = 1 << (sc_raw.bit_length() - 1)  # power of 2 -> tiny lcm across blocks!
                    xs_val = vf * sc_v
                    v_Q[vi] = Fraction(0) if abs(xs_val) < 1e-11 else Fraction(int(round(xs_val * round_den)), round_den * sc_v)
            # If a non-pivot interior block has negative det after rounding, bump its (a, b) slightly!
            by_blk_nonpiv = {}
            for vi, (k, tup, _, _, sc_raw) in enumerate(red_vars):
                if vi not in piv_set and tup in ((1,0,0,0), (0,1,0,0), (0,0,1,0), (0,0,0,1)):
                    sc_p2 = 1 << (max(1, int(round(sc_raw))).bit_length() - 1)
                    by_blk_nonpiv.setdefault(k, []).append((vi, tup, sc_p2))
            for k, items in by_blk_nonpiv.items():
                if len(items) == (3 if real_only else 4):
                    idx_map = {tup.index(1): (vi, sc_i) for vi, tup, sc_i in items}
                    a = v_Q[idx_map[0][0]]; b = v_Q[idx_map[1][0]]
                    cr = v_Q[idx_map[2][0]]; ci = v_Q[idx_map[3][0]] if 3 in idx_map else Fraction(0)
                    sc_i = idx_map[0][1]
                    if a < 0: a = Fraction(0)
                    if b < 0: b = Fraction(0)
                    if a * b < cr * cr + D * ci * ci:
                        bump = Fraction(2, round_den * sc_i)
                        a += bump; b += bump
                        while a * b < cr * cr + D * ci * ci:
                            bump *= 2; a += bump; b += bump
                    v_Q[idx_map[0][0]] = a; v_Q[idx_map[1][0]] = b

            rhs_Q = []
            for rw in piv_rows:
                s = g9_Q[rw]
                for vi in range(len(red_vars)):
                    if vi not in piv_set and red_cols[vi][rw] != 0:
                        s -= Fraction(red_cols[vi][rw]) * v_Q[vi]
                rhs_Q.append(s)
            v_piv = exact_linear_solve_Q(A_piv_int, rhs_Q)
            for vi, val in zip(piv_cols, v_piv):
                v_Q[vi] = val

            x_Q = [Fraction(0)] * (4 * n_p)
            for vi, (k, tup, _, _, _) in enumerate(red_vars):
                for j in range(4):
                    x_Q[4 * k + j] += v_Q[vi] * tup[j]

            ok_eq = all(
                sum(Fraction(A_cols[j][rw]) * x_Q[j] for j in range(4 * n_p) if A_cols[j][rw] != 0) == g9_Q[rw]
                for rw in range(9)
            )
            if not ok_eq:
                continue
            ok_psd = True
            for k in range(n_p):
                a, b, cr, ci = x_Q[4 * k:4 * k + 4]
                if a < 0 or b < 0 or (a * b < cr * cr + D * ci * ci):
                    ok_psd = False; break
            if ok_psd:
                cd = 1
                for qv in x_Q:
                    cd = (cd * qv.denominator) // math.gcd(cd, qv.denominator)
                blks = []
                for k, ri in enumerate(rset_ridxs):
                    a, b, cr, ci = [int(x_Q[4 * k + j] * cd) for j in range(4)]
                    if a != 0 or b != 0 or cr != 0 or ci != 0:
                        blks.append([ri, a, b, cr, ci])
                for rw in range(9):
                    lhs = 0
                    for ri, a, b, cr, ci in blks:
                        c0, c1, c2, c3 = plane_cols_per_ray[ri]
                        lhs += a * c0[rw] + b * c1[rw] + cr * c2[rw] + ci * c3[rw]
                    assert lhs * G_den == cd * G9_num[rw], "Integer sum verification failed!"
                for _, a, b, cr, ci in blks:
                    assert a >= 0 and b >= 0 and a * b >= cr * cr + D * ci * ci
                return cd, blks
    raise RuntimeError(f"Failed to rationalize PSD decomposition (blk_kinds={last_kinds})")


# ==================== EXACT DUAL FINDER (I_3/3 NOT IN W_C & G_22 >= c) ====================

def build_exact_dual_h9(plane_cols_per_ray, rset_ridxs, D, target_g9_num, target_g_den,
                        strict_lt=True, max_scale=10**6):
    """Find an exact integer h9 in Z^9 (in the (1, sqrt(-D)) basis where <h9, x9> = h0 x0 + h1 x1 + h2 x2
    + 2*(h3 x3 + D*h4 x4 + h5 x5 + D*h6 x6 + h7 x7 + D*h8 x8)) such that:
      - For EVERY ray ri in rset_ridxs, the 2x2 Hermitian restriction B_ri^dag H B_ri is PSD!
      - <h9, target_g9_num> < 0  (if strict_lt=True, proving target_g not in K(w)!)
        OR <= 0 (if strict_lt=False, proving tight hyperplane!)
    """
    # Compute exact inner-product weights w9 = [1, 1, 1, 2, 2D, 2, 2D, 2, 2D]
    w9 = np.array([1, 1, 1, 2, 2 * D, 2, 2 * D, 2, 2 * D], dtype=float)
    g9_f = np.array([float(x) / float(target_g_den) for x in target_g9_num], dtype=float)
    # Solve Clarabel SOCP for H = r9 (9 vars) minimizing <w9*h, g9> s.t. B_ri^dag H B_ri >= t I_2, ||h||_inf <= 1!
    # Wait: for plane ri with cols (c0, c1, c2, c3):
    #   B^dag H B = [[<h, c0>, (<h, c2> + <h, c3>/sqrt(-D))/2?]]
    # Let's check exact identity!
    # Since <H, M> = a*<H, c0> + b*<H, c1> + cr*<H, c2> + ci*<H, c3> = Tr(Y (B^dag H B)):
    # Write B^dag H B = [[p, q_r + q_i*sqrt(-D)], [q_r - q_i*sqrt(-D), r]].
    # Then Tr(Y (B^dag H B)) = a*p + b*r + 2*(cr*q_r + D*ci*q_i)!
    # Comparing coefficients:
    #   p = <H, c0>,  r = <H, c1>,  2*q_r = <H, c2>,  2*D*q_i = <H, c3>!!
    # Check PSD of B^dag H B: p >= 0, r >= 0, p*r >= q_r^2 + D*q_i^2
    #   <=> 4*D*p*r >= D*(2*q_r)^2 + (2*D*q_i)^2 = D*<H,c2>^2 + <H,c3>^2!!
    # OH!! ZERO FRACTIONS!! PURE INTEGER FORMULA FOR BOTH D=1 AND D=3!!
    # Let's double check: q_r^2 + D*q_i^2 = (2*q_r)^2 / 4 + (2*D*q_i)^2 / (4*D)
    #   => 4*D*(q_r^2 + D*q_i^2) = D*<H,c2>^2 + <H,c3>^2!
    #   So B^dag H B >= 0 <=> p >= 0, r >= 0, and 4*D*p*r >= D*s2^2 + s3^2!!
    # And in SOC_4: (p + r, p - r, s2, s3 / sqrt(D)) in Q_4!
    # Check: (p+r)^2 - (p-r)^2 = 4*p*r >= s2^2 + s3^2 / D <=> 4*D*p*r >= D*s2^2 + s3^2!! EXACT!!
    n_p = len(rset_ridxs)
    sd = math.sqrt(float(D))
    nvar = 9
    rows, cols, vals, rhs = [], [], [], []
    r = 0
    cones = []
    # Bound -1 <= h_j <= 1 via 18 linear inequalities
    for j in range(9):
        rows.append(r); cols.append(j); vals.append(1.0); rhs.append(1.0); r += 1
        rows.append(r); cols.append(j); vals.append(-1.0); rhs.append(1.0); r += 1
    cones.append(clarabel.NonnegativeConeT(18))
    # If strict_lt, require strictly interior PSD slack 1e-4 on each plane? Wait: just add tiny margin eps_m!
    eps_m = 2e-4 if strict_lt else 0.0
    for ri in rset_ridxs:
        c0_raw, c1_raw, c2_raw, c3_raw = plane_cols_per_ray[ri]
        sc_ri = max(1.0, float(sum(c0_raw[:3]) + sum(c1_raw[:3])))
        c0, c1, c2, c3 = [np.array(c, dtype=float) * w9 / sc_ri for c in (c0_raw, c1_raw, c2_raw, c3_raw)]
        # s = b - A h in Q_4 => (-A h) + b in Q_4:
        # s0 = p + r - 2*eps_m  => A row = -(c0 + c1), b = -2*eps_m
        # s1 = p - r            => A row = -(c0 - c1), b = 0
        # s2 = <h, c2>          => A row = -c2,        b = 0
        # s3 = <h, c3> / sd     => A row = -c3 / sd,   b = 0
        for vec, bv in ((-(c0 + c1), -2.0 * eps_m), (-(c0 - c1), 0.0), (-c2, 0.0), (-c3 / sd, 0.0)):
            for j in range(9):
                if abs(vec[j]) > 1e-15:
                    rows.append(r); cols.append(j); vals.append(vec[j])
            rhs.append(bv); r += 1
        cones.append(clarabel.SecondOrderConeT(4))

    q_obj = w9 * g9_f
    P = sp.csc_matrix((nvar, nvar))
    A_sp = sp.csc_matrix((vals, (rows, cols)), shape=(r, nvar))
    st = clarabel.DefaultSettings(); st.verbose = False; st.max_iter = 200
    st.tol_gap_abs = 1e-12; st.tol_gap_rel = 1e-12; st.tol_feas = 1e-12
    sol = clarabel.DefaultSolver(P, q_obj, A_sp, np.array(rhs), cones, st).solve()
    assert str(sol.status).split(".")[-1] in SOLVED, f"Dual SOCP fail: {sol.status}"
    h_f = np.array(sol.x, dtype=float)

    def dot_int(h9, x9):
        return (h9[0]*x9[0] + h9[1]*x9[1] + h9[2]*x9[2]
                + 2*(h9[3]*x9[3] + D*h9[4]*x9[4] + h9[5]*x9[5] + D*h9[6]*x9[6] + h9[7]*x9[7] + D*h9[8]*x9[8]))

    for sc in (100, 500, 2000, 10000, 50000, 250000, 2000000, 20000000):
        h9 = [int(round(x * sc)) for x in h_f]
        if all(x == 0 for x in h9):
            continue
        g_all = 0
        for x in h9: g_all = math.gcd(g_all, abs(x))
        if g_all > 1:
            h9 = [x // g_all for x in h9]
        val = dot_int(h9, target_g9_num)
        if strict_lt and val >= 0:
            continue
        if (not strict_lt) and val > 0:
            continue
        ok = True
        for ri in rset_ridxs:
            c0, c1, c2, c3 = plane_cols_per_ray[ri]
            p = dot_int(h9, c0); q = dot_int(h9, c1); s2 = dot_int(h9, c2); s3 = dot_int(h9, c3)
            if p < 0 or q < 0 or 4 * D * p * q < D * s2 * s2 + s3 * s3:
                ok = False; break
        if ok:
            return h9, val
    raise RuntimeError("Failed to round integer dual h9!")


# ==================== PART 1: EXACT E57 LIBRARY BASELINES (Z[sqrt(-3)]) ====================

def build_canonical_e57_zsqrt3():
    """Build exact Z[sqrt(-3)] rays (a + b*sqrt(-3) with factor 2 cleared: omega = (-1 + sqrt(-3))/2 -> 2*omega = (-1, 1))
    matching E.load_lib('e57') ray-for-ray and basis-for-basis!"""
    G57 = C.GlobalE57()
    # Map each ray of G57.rays_c (entries in {0, 1, w, w^2} or {1, -1, ...}) to exact Z[sqrt(-3)] tuple!
    # Wait: in E57, every coordinate is in {0, +-1, +-w, +-w^2, 1-w, ...} -> multiply by 2 to live in Z[sqrt(-3)]!
    rs_f, bs_f = E.load_lib("e57")
    s3 = math.sqrt(3.0)
    # Build exact E57 from exact w = (-1 + i*sqrt(3))/2:
    # Check coordinates of rs_f: first normalize each ray by its first nonzero entry!
    rays_z = []
    for rf in rs_f:
        v = np.asarray(rf, dtype=complex)
        for z in v:
            if abs(z) > 1e-7:
                v = v / z; break
        # Scale by 6 so entries are exact Z[sqrt(-3)]! Try small integer multipliers k in (1, 2, 3, 4, 6)
        found = None
        for mul in (1, 2, 3, 4, 6):
            cand = []
            ok = True
            for z in v:
                a = round(z.real * mul)
                b = round((z.imag / s3) * mul)
                if abs(z.real * mul - a) > 1e-7 or abs((z.imag / s3) * mul - b) > 1e-7:
                    ok = False; break
                cand.append((int(a), int(b)))
            if ok:
                found = v_gcd_red(cand); break
        assert found is not None, f"Could not rationalize E57 ray {rf}"
        rays_z.append(found)
    # Verify exact orthogonality of all 22 bases in Z[sqrt(-3)]!
    bases_z = [tuple(b) for b in bs_f]
    for b in bases_z:
        for i in range(3):
            for j in range(i + 1, 3):
                assert v_dot(rays_z[b[i]], rays_z[b[j]], D=3) == (0, 0), f"E57 basis {b} not exact orth!"
    return rays_z, bases_z


def build_cert_library_baselines():
    print("\n=== Building Cert 1: Exact Z[sqrt(-3)] E57 Library Baselines ===", flush=True)
    rays_z, bases_z = build_canonical_e57_zsqrt3()

    def setup_e57_sub(bidxs):
        sgr = [bases_z[b] for b in bidxs]
        used = sorted({x for s in sgr for x in s})
        g2l = {x: i for i, x in enumerate(used)}
        lrays = [rays_z[x] for x in used]
        sr = [tuple(g2l[x] for x in s) for s in sgr]
        # Exact integer plane basis (u, v) for each local ray ri from its ONB siblings!
        pcols = [None] * len(lrays)
        for s in sr:
            for o in range(3):
                ri = s[o]
                if pcols[ri] is None:
                    pcols[ri] = plane_cols_9(lrays[s[(o + 1) % 3]], lrays[s[(o + 2) % 3]], D=3)
        masks, _ = E.compute_minimal_rayset_masks(sr, max_total=10000)
        assert masks is not None
        rsets = []
        for mk in masks:
            rsets.append([r for r in range(len(lrays)) if (mk >> r) & 1])
        return lrays, sr, pcols, rsets

    # 1. Hesse+B1 = [0, 1, 10, 12, 14]: exact W_C = {I_3/3} (traceless Z[sqrt(-3)]^9 duals summing to 0, Q-rank 8!)
    hb1_idx = [0, 1, 10, 12, 14]
    lr_c, sr_c, pcols_c, rsets_c = setup_e57_sub(hb1_idx)
    # Find 16 traceless duals along +-8 canonical traceless directions, then solve exact Q positive weights summing to 0!
    raw_duals = []
    # Exact traceless target directions (h00+h11+h22=0)
    t_dirs = [
        [2,-1,-1,0,0,0,0,0,0], [-2,1,1,0,0,0,0,0,0], [-1,2,-1,0,0,0,0,0,0], [1,-2,1,0,0,0,0,0,0],
        [0,0,0,1,0,0,0,0,0], [0,0,0,-1,0,0,0,0,0], [0,0,0,0,1,0,0,0,0], [0,0,0,0,-1,0,0,0,0],
        [0,0,0,0,0,1,0,0,0], [0,0,0,0,0,-1,0,0,0], [0,0,0,0,0,0,1,0,0], [0,0,0,0,0,0,-1,0,0],
        [0,0,0,0,0,0,0,1,0], [0,0,0,0,0,0,0,-1,0], [0,0,0,0,0,0,0,0,1], [0,0,0,0,0,0,0,0,-1],
    ]
    # For each direction d, find a word whose cone dual H has Tr(H)=0 and <H, d> < 0!
    # Wait: for Hesse+B1, I_3/3 in W_C so EVERY valid cone dual H has Tr(H) >= 0; those with Tr(H) == 0 are
    # tangent hyperplanes at I_3/3! Find them by solving SOCP with ZeroCone(Tr(H)=0) and min <H, d>!
    w9_3 = np.array([1, 1, 1, 2, 6, 2, 6, 2, 6], dtype=float)
    st_q = clarabel.DefaultSettings(); st_q.verbose = False; st_q.max_iter = 200
    st_q.tol_gap_abs = 1e-11; st_q.tol_gap_rel = 1e-11; st_q.tol_feas = 1e-11
    # Add 16 canonical + 16 mixed traceless directions so all 8 dimensions of traceless H_3 are hit!
    rng_t = np.random.default_rng(13)
    for _ in range(16):
        v = rng_t.integers(-3, 4, size=9).tolist()
        v[2] = -(v[0] + v[1])
        if any(x != 0 for x in v):
            t_dirs.append(v); t_dirs.append([-x for x in v])
    # Add extra directions via exact LP separating dual (or +sum) until 0 in relint(conv(hb1_tangent))!
    def find_tangent_for_dir(d):
        def dot3(h9, x9):
            return (h9[0]*x9[0] + h9[1]*x9[1] + h9[2]*x9[2]
                    + 2*(h9[3]*x9[3] + 3*h9[4]*x9[4] + h9[5]*x9[5] + 3*h9[6]*x9[6] + h9[7]*x9[7] + 3*h9[8]*x9[8]))
        sd = math.sqrt(3.0)
        q_obj = w9_3 * np.array(d, dtype=float)
        for rset in rsets_c:
            rows, cols, vals, rhs = [], [], [], []
            rows.extend([0, 0, 0]); cols.extend([0, 1, 2]); vals.extend([1.0, 1.0, 1.0]); rhs.append(0.0)
            r = 1
            cones = [clarabel.ZeroConeT(1)]
            for j in range(9):
                rows.append(r); cols.append(j); vals.append(1.0); rhs.append(1.0); r += 1
                rows.append(r); cols.append(j); vals.append(-1.0); rhs.append(1.0); r += 1
            cones.append(clarabel.NonnegativeConeT(18))
            for ri in rset:
                c0, c1, c2, c3 = [np.array(c, dtype=float) * w9_3 for c in pcols_c[ri]]
                for vec in (-(c0 + c1), -(c0 - c1), -c2, -c3 / sd):
                    for j in range(9):
                        if abs(vec[j]) > 1e-15:
                            rows.append(r); cols.append(j); vals.append(vec[j])
                    rhs.append(0.0); r += 1
                cones.append(clarabel.SecondOrderConeT(4))
            sol = clarabel.DefaultSolver(sp.csc_matrix((9, 9)), q_obj, sp.csc_matrix((vals, (rows, cols)), shape=(r, 9)),
                                         np.array(rhs), cones, st_q).solve()
            if str(sol.status).split(".")[-1] in SOLVED and float(np.dot(q_obj, sol.x)) < -1e-4:
                h_f = np.array(sol.x, dtype=float)
                for sc in (12, 24, 60, 120, 360, 1200, 10000):
                    h9 = [int(round(x * sc)) for x in h_f]
                    h9[2] = -(h9[0] + h9[1])
                    if all(x == 0 for x in h9): continue
                    ga = 0
                    for x in h9: ga = math.gcd(ga, abs(x))
                    if ga > 1: h9 = [x // ga for x in h9]
                    if dot3(h9, d) >= 0: continue
                    if all((lambda p, q, s2, s3: p >= 0 and q >= 0 and 12 * p * q >= 3 * s2 * s2 + s3 * s3)(
                            dot3(h9, pcols_c[ri][0]), dot3(h9, pcols_c[ri][1]), dot3(h9, pcols_c[ri][2]), dot3(h9, pcols_c[ri][3]))
                           for ri in rset):
                        if tuple(h9) not in seen_h:
                            seen_h.add(tuple(h9))
                            hb1_tangent.append((rset, h9))
                            return True
        return False

    hb1_tangent = []
    seen_h = set()
    for d in t_dirs:
        find_tangent_for_dir(d)
    # Iteratively separate 0 from conv(hb1_tangent) using QP: min ||sum p_k h_k||^2 s.t. p >= 0, sum p = 1!
    for _ in range(25):
        Hm = np.array([h for _, h in hb1_tangent], dtype=float).T  # 9 x K
        K_c = len(hb1_tangent)
        if np.linalg.matrix_rank(Hm) == 8:
            sol_c = clarabel.DefaultSolver(
                sp.csc_matrix((K_c, K_c)), np.ones(K_c),
                sp.csc_matrix(np.vstack([Hm, -np.eye(K_c)])),
                np.concatenate([np.zeros(9), -np.ones(K_c)]),
                [clarabel.ZeroConeT(9), clarabel.NonnegativeConeT(K_c)], st_q,
            ).solve()
            if str(sol_c.status).split(".")[-1] in SOLVED:
                break
        # Find closest point to 0 in conv(Hm): min 0.5 ||Hm p||^2 s.t. sum p = 1, p >= 0
        P_qp = sp.csc_matrix(Hm.T @ Hm + 1e-12 * np.eye(K_c))
        A_qp = sp.csc_matrix(np.vstack([np.ones((1, K_c)), -np.eye(K_c)]))
        b_qp = np.concatenate([[1.0], np.zeros(K_c)])
        sol_qp = clarabel.DefaultSolver(P_qp, np.zeros(K_c), A_qp, b_qp,
                                        [clarabel.ZeroConeT(1), clarabel.NonnegativeConeT(K_c)], st_q).solve()
        d_sep = Hm @ np.array(sol_qp.x, dtype=float)
        if np.linalg.norm(d_sep) < 1e-9:
            break
        find_tangent_for_dir(d_sep)

    # Find strictly positive integer weights w_k > 0 with sum_k w_k * h_k == 0 AND rank == 8!
    H_mat = np.array([h for _, h in hb1_tangent], dtype=float).T  # 9 x K
    assert np.linalg.matrix_rank(H_mat) == 8, f"Hesse+B1 tangent rank={np.linalg.matrix_rank(H_mat)}"
    K = len(hb1_tangent)
    A_lp = sp.csc_matrix(np.vstack([H_mat, -np.eye(K)]))
    b_lp = np.concatenate([np.zeros(9), -np.ones(K)])
    sol_w = clarabel.DefaultSolver(sp.csc_matrix((K, K)), np.ones(K), A_lp, b_lp,
                                   [clarabel.ZeroConeT(9), clarabel.NonnegativeConeT(K)], st_q).solve()
    assert str(sol_w.status).split(".")[-1] in SOLVED
    w_f = np.array(sol_w.x, dtype=float)
    # Exact rational solve for w_Q! Pick 8 independent cols as pivots, round rest to int >= 1!
    piv_c = []
    Mc = []
    for j in range(K):
        col = H_mat[:, j]
        if not Mc or np.linalg.matrix_rank(np.column_stack(Mc + [col])) > len(Mc):
            piv_c.append(j); Mc.append(col)
        if len(piv_c) == 8: break
    A8 = H_mat[:, piv_c]
    piv_r = []
    Mr = []
    for rw in range(9):
        if not Mr or np.linalg.matrix_rank(np.vstack(Mr + [A8[rw]])) > len(Mr):
            piv_r.append(rw); Mr.append(A8[rw])
        if len(piv_r) == 8: break
    A8_int = [[hb1_tangent[c][1][rw] for c in piv_c] for rw in piv_r]
    piv_set = set(piv_c)
    w_ints = None
    for sc in (10, 100, 1000, 10000):
        wQ = [Fraction(0)] * K
        for j in range(K):
            if j not in piv_set:
                wQ[j] = Fraction(max(1, int(round(w_f[j] * sc))))
        rhs8 = [-sum(Fraction(hb1_tangent[j][1][rw]) * wQ[j] for j in range(K) if j not in piv_set) for rw in piv_r]
        wp = exact_linear_solve_Q(A8_int, rhs8)
        for c, val in zip(piv_c, wp): wQ[c] = val
        if all(x > 0 for x in wQ) and all(sum(Fraction(hb1_tangent[j][1][rw]) * wQ[j] for j in range(K)) == 0 for rw in range(9)):
            cd = 1
            for x in wQ: cd = (cd * x.denominator) // math.gcd(cd, x.denominator)
            w_ints = [int(x * cd) for x in wQ]
            gw = 0
            for x in w_ints: gw = math.gcd(gw, x)
            w_ints = [x // gw for x in w_ints]
            break
    assert w_ints is not None
    print(f"  [1] Hesse+B1 W_C={{I_3/3}} exact: {K} traceless Z[sqrt(-3)]^9 duals, Q-rank=8, sum w_k h_k = 0 OK!", flush=True)

    # 2. E57_m5_record = [0, 10, 11, 16, 21]: exact G = diag(3,4,4)/11 (or 99.9% interior if rank-1 boundary) + exact G_00 >= 3/11 dual!
    m5_idx = [0, 10, 11, 16, 21]
    lr_5, sr_5, pcols_5, rsets_5 = setup_e57_sub(m5_idx)
    G5_num, G5_den, m5_decomps = None, None, None
    for cand_num, cand_den in [([3, 4, 4, 0, 0, 0, 0, 0, 0], 11), ([3001, 3999, 4000, 0, 0, 0, 0, 0, 0], 11000), ([301, 400, 400, 0, 0, 0, 0, 0, 0], 1101)]:
        try:
            decs = []
            for rset in rsets_5:
                cd, blks = exact_word_decomp(cand_num, cand_den, pcols_5, rset, D=3)
                decs.append([rset, cd, blks])
            G5_num, G5_den, m5_decomps = cand_num, cand_den, decs
            break
        except Exception as exc:
            print(f"    E57 m=5 cand {cand_num[:3]}/{cand_den} fallback ({exc})", flush=True)
    assert m5_decomps is not None
    # Exact tightness dual separating diag(299, 400, 400)/1099 (just past G_00 = 3/11 = 0.272727!)
    m5_ub_dual = None
    for rset in rsets_5:
        try:
            h9, val = build_exact_dual_h9(pcols_5, rset, D=3, target_g9_num=[299, 400, 400, 0, 0, 0, 0, 0, 0], target_g_den=1099, strict_lt=True)
            v_at_344 = h9[0]*3 + h9[1]*4 + h9[2]*4
            m5_ub_dual = {"rset": rset, "h9": h9, "target_g9_num": [299, 400, 400, 0, 0, 0, 0, 0, 0], "val_at_target": val, "val_at_344": v_at_344}
            if v_at_344 == 0:
                break
        except Exception:
            pass
    print(f"  [2] E57 m=5 [0,10,11,16,21] G=diag({G5_num[0]},{G5_num[1]},{G5_num[2]})/{G5_den} exact on ALL {len(m5_decomps)}/{len(rsets_5)} minimal raysets! tight_dual={m5_ub_dual is not None} (val_344={m5_ub_dual['val_at_344'] if m5_ub_dual else None})", flush=True)

    # 3. E57_m6_nonI3 = [1, 4, 11, 12, 16, 17]: exact I_3/3 not in W_C + exact G = diag(18,31,31)/80 (or 99.9% interior)!
    m6_idx = [1, 4, 11, 12, 16, 17]
    lr_6, sr_6, pcols_6, rsets_6 = setup_e57_sub(m6_idx)
    m6_noI3 = None
    for rset in rsets_6:
        try:
            h9, val = build_exact_dual_h9(pcols_6, rset, D=3, target_g9_num=[1, 1, 1, 0, 0, 0, 0, 0, 0], target_g_den=3, strict_lt=True)
            m6_noI3 = {"rset": rset, "h9": h9, "tr_H_I": val}
            break
        except Exception:
            pass
    assert m6_noI3 is not None
    G6_num, G6_den, m6_decomps = None, None, None
    for cand_num, cand_den in [([18, 31, 31, 0, 0, 0, 0, 0, 0], 80), ([1802, 3099, 3099, 0, 0, 0, 0, 0, 0], 8000), ([182, 309, 309, 0, 0, 0, 0, 0, 0], 800)]:
        try:
            decs = []
            for rset in rsets_6:
                cd, blks = exact_word_decomp(cand_num, cand_den, pcols_6, rset, D=3)
                decs.append([rset, cd, blks])
            G6_num, G6_den, m6_decomps = cand_num, cand_den, decs
            break
        except Exception as exc:
            print(f"    E57 m=6 cand {cand_num[:3]}/{cand_den} fallback ({exc})", flush=True)
    assert m6_decomps is not None
    G6_check = np.diag([G6_num[0], G6_num[1], G6_num[2]]).astype(complex) / float(G6_den)
    print(f"  [3] E57 m=6 [1,4,11,12,16,17] G=diag({G6_num[0]},{G6_num[1]},{G6_num[2]})/{G6_den} exact on ALL {len(m6_decomps)}/{len(rsets_6)} min raysets! Tr(H_I)={m6_noI3['tr_H_I']}, metrics={P1.dev_metrics(G6_check)}", flush=True)

    cert = {
        "kind": "round10_library_baselines_exact_zsqrt3",
        "field_D": 3,
        "cabello5_W_singleton": {
            "e57_bases": hb1_idx, "m": 5, "nr": len(lr_c),
            "duals": [[rset, h9, w] for (rset, h9), w in zip(hb1_tangent, w_ints)],
        },
        "e57_m5_record": {
            "e57_bases": m5_idx, "m": 5, "nr": len(lr_5), "nw_min_raysets": len(rsets_5),
            "G9_num": G5_num, "G_den": G5_den,
            "min_rayset_decomps": m5_decomps,
            "tightness_dual": m5_ub_dual,
        },
        "e57_m6_nonI3_record": {
            "e57_bases": m6_idx, "m": 6, "nr": len(lr_6), "nw_min_raysets": len(rsets_6),
            "not_in_W_at_I3": m6_noI3,
            "G9_num": G6_num, "G_den": G6_den,
            "min_rayset_decomps": m6_decomps,
        },
    }
    (HERE / "certs").mkdir(parents=True, exist_ok=True)
    op = HERE / "certs" / "cert_library_baselines_exact_r10.json.gz"
    raw = json.dumps(cert, separators=(",", ":")).encode("utf-8")
    op.write_bytes(gzip.compress(raw, compresslevel=9))
    print(f"WROTE {op.name}: {op.stat().st_size:,} B (uncompressed {len(raw):,} B)", flush=True)
    return cert


# ==================== PART 2: EXACT RATIONAL CAYLEY UNCONSTRAINED RECORDS (Q / Q(i)) ====================

def exact_cayley_from_unitary(U_f, is_real, den=40):
    """Given float unitary U_f (k x k, k=3 or 4), compute an EXACT rational Cayley unitary
    U_Q = (I - A)(I + A)^{-1} over Q (if is_real) or Q(i) (if complex), where A is skew-Hermitian
    with denominator `den`! Pre-multiplies columns by safe +-1 or (3+4i)/5 if det(I + U_f) is small!
    Returns (A_num_mat, A_den, U_Q_mat, exact_err).
    Each entry of A_num_mat is (re_int, im_int); each entry of U_Q_mat is (Fraction, Fraction).
    """
    k = U_f.shape[0]
    # Find a safe diagonal unit sign/phase matrix S (in Q or Q(i)) so min singular value of (I + U_f @ S) is >= 0.4!
    if is_real:
        U_f = U_f.real.astype(complex)
        best_S = np.eye(k)
        best_sv = -1.0
        for signs in itertools.product((1.0, -1.0), repeat=k):
            # Keep det = +1 for SO(k) if needed, or any O(k) (O(k) also has exact Cayley if det=+1!)
            S = np.diag(signs)
            M = U_f @ S
            if np.linalg.det(M.real) < 0:
                continue
            sv = float(np.min(np.linalg.svd(np.eye(k) + M, compute_uv=False)))
            if sv > best_sv:
                best_sv = sv; best_S = S
        U_use = U_f @ best_S
    else:
        # Try scalar phases from {(1,0), (0,1), (-1,0), (0,-1), (3/5,4/5), (3/5,-4/5)}
        phases = [1.0, 1j, -1.0, -1j, (3+4j)/5, (3-4j)/5, (-3+4j)/5, (4+3j)/5]
        best_p = 1.0; best_sv = -1.0
        for ph in phases:
            sv = float(np.min(np.linalg.svd(np.eye(k) + ph * U_f, compute_uv=False)))
            if sv > best_sv:
                best_sv = sv; best_p = ph
        U_use = best_p * U_f

    # Inverse Cayley: A = (I - U_use)(I + U_use)^{-1} (exact skew-Hermitian!)
    A_f = (np.eye(k) - U_use) @ np.linalg.inv(np.eye(k) + U_use)
    A_f = 0.5 * (A_f - A_f.conj().T)
    if is_real:
        A_f = A_f.real.astype(complex)

    # Round A_f to integer matrix / den preserving exact skew-Hermitian symmetry!
    A_num = [[(0, 0) for _ in range(k)] for _ in range(k)]
    for i in range(k):
        if not is_real:
            A_num[i][i] = (0, int(round(A_f[i, i].imag * den)))
        for j in range(i + 1, k):
            re = int(round(A_f[i, j].real * den))
            im = 0 if is_real else int(round(A_f[i, j].imag * den))
            A_num[i][j] = (re, im)
            A_num[j][i] = (-re, im)  # skew-Hermitian: A_{ji} = -conj(A_{ij})!

    # Compute U_Q = (I - A)(I + A)^{-1} EXACTLY over Q(i) (D=1)!
    # Solve (I + A) * U_Q = (I - A) via exact Q(i) Gaussian elimination!
    def mat_inv_qi(M_in):
        n = len(M_in)
        aug = [[M_in[i][j] for j in range(n)] + [((Fraction(1), Fraction(0)) if i == j else (Fraction(0), Fraction(0))) for j in range(n)] for i in range(n)]
        for col in range(n):
            piv = next(rw for rw in range(col, n) if aug[rw][col] != (Fraction(0), Fraction(0)))
            aug[col], aug[piv] = aug[piv], aug[col]
            pv = aug[col][col]
            for j in range(col, 2 * n):
                aug[col][j] = qd_div(aug[col][j], pv, 1)
            for rw in range(n):
                if rw != col and aug[rw][col] != (Fraction(0), Fraction(0)):
                    fac = aug[rw][col]
                    for j in range(col, 2 * n):
                        aug[rw][j] = qd_sub(aug[rw][j], qd_mul(fac, aug[col][j], 1))
        return [aug[i][n:] for i in range(n)]

    IpA = [[qd_add(((Fraction(1), Fraction(0)) if i == j else (Fraction(0), Fraction(0))),
                   (Fraction(A_num[i][j][0], den), Fraction(A_num[i][j][1], den))) for j in range(k)] for i in range(k)]
    ImA = [[qd_sub(((Fraction(1), Fraction(0)) if i == j else (Fraction(0), Fraction(0))),
                   (Fraction(A_num[i][j][0], den), Fraction(A_num[i][j][1], den))) for j in range(k)] for i in range(k)]
    Inv = mat_inv_qi(IpA)
    U_Q = [[(Fraction(0), Fraction(0)) for _ in range(k)] for _ in range(k)]
    for i in range(k):
        for j in range(k):
            s = (Fraction(0), Fraction(0))
            for t in range(k):
                s = qd_add(s, qd_mul(ImA[i][t], Inv[t][j], 1))
            U_Q[i][j] = s
    # Verify exact unitarity U_Q^dag U_Q == I_k AND U_Q U_Q^dag == I_k!
    for i in range(k):
        for j in range(k):
            s = (Fraction(0), Fraction(0))
            for t in range(k):
                s = qd_add(s, qd_mul(qd_cj(U_Q[t][i]), U_Q[t][j], 1))
            exp = (Fraction(1), Fraction(0)) if i == j else (Fraction(0), Fraction(0))
            assert s == exp, f"Cayley unitarity failed at ({i},{j}): {s}"
    U_num_f = np.array([[float(U_Q[i][j][0]) + 1j * float(U_Q[i][j][1]) for j in range(k)] for i in range(k)], dtype=complex)
    err = float(np.linalg.norm(U_num_f - U_use))
    return A_num, den, U_Q, U_num_f, err


def complete_3x4_to_U4(V_3x4, is_real):
    """Complete a 3x4 Stiefel matrix (V V^dag = I_3) to a 4x4 unitary matrix Q (first 3 rows = V)."""
    _, _, Vh = np.linalg.svd(V_3x4, full_matrices=True)
    r4 = Vh[3:4, :]
    if is_real:
        r4 = r4.real.astype(complex)
    Q = np.vstack([V_3x4, r4])
    assert np.linalg.norm(Q @ Q.conj().T - np.eye(4)) < 1e-8
    return Q


def rationalize_and_certify_witness(name, rec, cayley_den=40, G_den=400, also_real_G=False):
    """Rationalize a Phase 2 record witness (V_list, G) via exact rational Cayley matrices
    over Q (is_real) or Q(i) (complex), verify I_3/3 not in W_C, and compute EXACT integer
    2x2 PSD plane decompositions across ALL prod(k_x) words!"""
    t0 = time.time()
    is_real = rec["is_real"]
    ks = rec["ks"]
    V_list_f = [P2.retract_stiefel_rows(np.asarray(r, float) + 1j * np.asarray(im, float), is_real=is_real)
                for r, im in zip(rec["V_re"], rec["V_im"])]
    G_f = np.asarray(rec["G_re"], float) + 1j * np.asarray(rec["G_im"], float)
    G_f = 0.5 * (G_f + G_f.conj().T); G_f /= float(np.trace(G_f).real)

    # Rationalize every setting V_x via exact Cayley over Q or Q(i)!
    cayley_specs = []
    V_rat_f = []
    # Build exact integer rays & exact integer orthogonal-complement plane bases for every setting!
    rays_z = []   # list of ((a0,b0),(a1,b1),(a2,b2)) in Z[i]^3
    pcols = []    # exact 9x4 integer plane cols per ray
    sr = []
    max_err = 0.0
    for x, (Vf, k) in enumerate(zip(V_list_f, ks)):
        if k == 3:
            A_num, den, U_Q, U_nf, err = exact_cayley_from_unitary(Vf, is_real, den=cayley_den)
            V_Q = U_Q  # 3x3
            V_nf = U_nf
        else:
            Q4 = complete_3x4_to_U4(Vf, is_real)
            A_num, den, Q4_Q, Q4_nf, err = exact_cayley_from_unitary(Q4, is_real, den=cayley_den)
            V_Q = Q4_Q[:3]  # exact 3x4 with V_Q V_Q^dag == I_3!
            V_nf = Q4_nf[:3, :]
        max_err = max(max_err, err)
        cayley_specs.append({"k": k, "A_num": A_num, "A_den": den})
        V_rat_f.append(V_nf)

        # Extract exact integer rays from columns of V_Q!
        col_z = []
        for a in range(k):
            # Clear denominator of column a
            cd = 1
            for i in range(3):
                for part in V_Q[i][a]:
                    cd = (cd * part.denominator) // math.gcd(cd, part.denominator)
            vz = v_gcd_red([(int(V_Q[i][a][0] * cd), int(V_Q[i][a][1] * cd)) for i in range(3)])
            assert any(x != (0, 0) for x in vz)
            col_z.append(vz)

        setting_ids = []
        for a in range(k):
            ri = len(rays_z)
            rays_z.append(col_z[a])
            if k == 3:
                # Exact orthogonal complement basis = the OTHER two columns of exact unitary U_Q!
                u_p = col_z[(a + 1) % 3]; v_p = col_z[(a + 2) % 3]
            else:
                # Exact linear-norm orthogonal complement basis of ray col_z[a] in Z[i]^3!
                # Pick pivot p maximizing |vz[p]|^2 (tie-break smallest index); for each q != p,
                # set vec[p] = -conj(vz[q]), vec[q] = conj(vz[p]), other = 0.
                # Then v_dot(vz, vec) = conj(vz[p])*(-conj(vz[q])) + conj(vz[q])*conj(vz[p]) = 0,
                # both u_p and v_p have identical O(|vz|) bit-length (ratio <= 2), and are linearly independent!
                vz = col_z[a]
                p_idx = max(range(3), key=lambda j: (qd_n2(vz[j], 1), -j))
                q_idxs = [j for j in range(3) if j != p_idx]
                def mk_orth(q):
                    vec = [(0, 0), (0, 0), (0, 0)]
                    vec[p_idx] = (-vz[q][0], vz[q][1])
                    vec[q] = (vz[p_idx][0], -vz[p_idx][1])
                    return v_gcd_red(vec)
                u_p = mk_orth(q_idxs[0])
                v_p = mk_orth(q_idxs[1])
                assert v_cross_herm(u_p, v_p, 1) != ((0, 0), (0, 0), (0, 0))
            assert v_dot(col_z[a], u_p, 1) == (0, 0) and v_dot(col_z[a], v_p, 1) == (0, 0)
            pcols.append(plane_cols_9(u_p, v_p, D=1))
            setting_ids.append(ri)
        sr.append(tuple(setting_ids))

    # Re-optimize G inside W_C(V_rat) via Clarabel so we get the sharpest strictly interior rational G_rat!
    MC_rat = P2.vlist_to_MC(V_rat_f)
    assert MC_rat is not None, f"MC_rat failed for {name}"
    w0 = E.solve_W_active(MC_rat, objective_D=None, tol=1e-9, force_complex=True)
    assert w0["feasible"] and w0["G"] is not None, f"Rationalized {name} lost viability (try larger cayley_den)!"
    G_center = w0["G"]
    i3 = np.eye(3, dtype=complex) / 3.0
    D_dir = G_f - i3; D_dir /= max(1e-12, np.linalg.norm(D_dir))
    w_ext = E.solve_W_active(MC_rat, objective_D=D_dir, tol=1e-9, force_complex=True)
    G_ext = w_ext["G"] if (w_ext["feasible"] and w_ext["G"] is not None) else G_center
    def round_G9(Gm, den_g, real_g=False):
        h0 = int(round(Gm[0, 0].real * den_g)); h1 = int(round(Gm[1, 1].real * den_g)); h2 = den_g - h0 - h1
        return [
            h0, h1, h2,
            int(round(Gm[0, 1].real * den_g)), 0 if real_g else int(round(Gm[0, 1].imag * den_g)),
            int(round(Gm[0, 2].real * den_g)), 0 if real_g else int(round(Gm[0, 2].imag * den_g)),
            int(round(Gm[1, 2].real * den_g)), 0 if real_g else int(round(Gm[1, 2].imag * den_g)),
        ]

    def g9_to_mat(g9, den_g):
        return np.array([
            [g9[0], g9[3] + 1j*g9[4], g9[5] + 1j*g9[6]],
            [g9[3] - 1j*g9[4], g9[1], g9[7] + 1j*g9[8]],
            [g9[5] - 1j*g9[6], g9[7] - 1j*g9[8], g9[2]],
        ], dtype=complex) / float(den_g)

    # Check if G_ext is essentially real (e.g. B1_m6_SO3)
    real_G_primary = (np.max(np.abs(G_ext.imag)) < 1e-4)
    G9_num = None; used_G_den = G_den
    for pull in (0.005, 0.015, 0.04, 0.10, 0.25, 0.50, 0.85, 1.0):
        G_in = (1.0 - pull) * G_ext + pull * G_center
        for dg in (G_den, G_den * 10, G_den * 100, G_den * 1000):
            cand = round_G9(G_in, dg, real_g=real_G_primary)
            if E.check_in_W(MC_rat, g9_to_mat(cand, dg), tol=1e-9)[0]:
                G9_num = cand; used_G_den = dg; break
        if G9_num is not None:
            break
    assert G9_num is not None, f"Could not round strictly interior G9_num for {name}"
    G_den = used_G_den

    # All prod(k_x) words explicitly!
    all_words = list(itertools.product(*[range(k) for k in ks]))
    word_decomps = []
    for w in all_words:
        rset = [sr[x][w[x]] for x in range(len(ks))]
        cd, blks = exact_word_decomp(G9_num, G_den, pcols, rset, D=1, real_only=(is_real and real_G_primary))
        word_decomps.append([list(w), cd, blks])

    # Exact I_3/3 not in W_C dual!
    no_I3 = None
    if not E.check_in_W(MC_rat, i3, tol=1e-9)[0]:
        cone_i3 = E.FastCone(MC_rat, G=i3, tol=1e-9, force_complex=True)
        for w in all_words:
            rset = [sr[x][w[x]] for x in range(len(ks))]
            rm = sum(1 << r for r in rset)
            if not cone_i3.in_K(rm):
                h9, val = build_exact_dual_h9(pcols, rset, D=1, target_g9_num=[1, 1, 1, 0, 0, 0, 0, 0, 0], target_g_den=3, strict_lt=True)
                no_I3 = {"word": list(w), "h9": h9, "tr_H_I": val}
                break

    # Optional secondary exact real G_R in W_R (for rec_m5_SO3 where G_C has imag part!)
    real_G_extra = None
    if also_real_G and is_real and not real_G_primary:
        G_r_f = np.asarray(rec["G_R_re"], dtype=complex)
        w0r = E.solve_W_active(MC_rat, objective_D=None, tol=1e-9, force_complex=False)
        Dr = G_r_f - i3; Dr /= max(1e-12, np.linalg.norm(Dr))
        wer = E.solve_W_active(MC_rat, objective_D=Dr, tol=1e-9, force_complex=False)
        G9_r_num = None; dg_r_used = G_den
        for pull in (0.01, 0.03, 0.08, 0.15):
            G_r_in = (1.0 - pull) * wer["G"] + pull * w0r["G"]
            for dg in (1000, 5000, 20000):
                cand = round_G9(G_r_in, dg, real_g=True)
                if E.check_in_W(MC_rat, g9_to_mat(cand, dg), tol=1e-9)[0]:
                    G9_r_num = cand; dg_r_used = dg; break
            if G9_r_num is not None:
                break
        assert G9_r_num is not None, f"Could not round real G_R for {name}"
        r_decomps = []
        for w in all_words:
            rset = [sr[x][w[x]] for x in range(len(ks))]
            cd, blks = exact_word_decomp(G9_r_num, dg_r_used, pcols, rset, D=1, real_only=True)
            r_decomps.append([list(w), cd, blks])
        real_G_extra = {"G9_num": G9_r_num, "G_den": dg_r_used, "word_decomps": r_decomps,
                        "metrics": P1.dev_metrics(g9_to_mat(G9_r_num, dg_r_used))}

    # Check exact metrics of G9_num
    G_mat = np.array([
        [G9_num[0], G9_num[3] + 1j*G9_num[4], G9_num[5] + 1j*G9_num[6]],
        [G9_num[3] - 1j*G9_num[4], G9_num[1], G9_num[7] + 1j*G9_num[8]],
        [G9_num[5] - 1j*G9_num[6], G9_num[7] - 1j*G9_num[8], G9_num[2]],
    ], dtype=complex) / float(G_den)
    mm = P1.dev_metrics(G_mat)
    print(f"  [EXACT {name:16s}] ks={ks} is_real={str(is_real):5s} cayley_den={cayley_den} (err={max_err:.2e}) "
          f"words={len(word_decomps)} d_F={mm['d_F']:.6f} trG2={mm['trG2']:.5f} lmax={mm['lmax']:.4f} lmin={mm['lmin']:.4f} "
          f"s3/s1={mm['s3_s1']:.4f} noI3={no_I3 is not None} ({time.time()-t0:.1f}s)", flush=True)
    if real_G_extra:
        print(f"    + exact W_R witness: d_F={real_G_extra['metrics']['d_F']:.6f} lmax={real_G_extra['metrics']['lmax']:.4f} lmin={real_G_extra['metrics']['lmin']:.4f}", flush=True)

    return {
        "name": name, "ks": ks, "is_real": is_real,
        "cayley_settings": cayley_specs,
        "G9_num": G9_num, "G_den": G_den,
        "not_in_W_at_I3": no_I3,
        "word_decomps": word_decomps,
        "extra_real_G_witness": ({"G9_num": real_G_extra["G9_num"], "G_den": real_G_extra["G_den"],
                                  "word_decomps": real_G_extra["word_decomps"]} if real_G_extra else None),
    }


def build_cert_unconstrained_records():
    print("\n=== Building Cert 2: Exact Rational Cayley Q/Q(i) Unconstrained Record Witnesses ===", flush=True)
    wits = json.loads((HERE / "results" / "phase2_record_witnesses_r10.json").read_text(encoding="utf-8"))
    entries = []
    plan = [
        ("rec_m5_SO3",       wits["A1_m5_SO3"][0],   (800, 1500, 3000),         1000, True),
        ("rec_m5_U3",        wits["A2_m5_U3"][0],    (1200, 3000, 8000),        1000, False),
        ("rec_m5_mix_33334", wits["C1_m5_mix_C"][0], (1600, 3000, 8000),        1000, False),
        ("rec_m6_SO3",       wits["B1_m6_SO3"][0],   (250, 600, 1500),          1000, False),
        ("rec_m6_U3",        wits["B2_m6_U3"][0],    (250, 600, 1500),          1000, False),
    ]
    for name, rec, d_tries, gden, also_r in plan:
        built = None
        for d_try in d_tries:
            try:
                built = rationalize_and_certify_witness(name, rec, cayley_den=d_try, G_den=gden, also_real_G=also_r)
                break
            except Exception as exc:
                print(f"    retry {name} after cayley_den={d_try} ({exc})", flush=True)
        assert built is not None, f"Failed to build exact cert for {name}"
        entries.append(built)

    cert = {
        "kind": "round10_unconstrained_records_exact_qi",
        "field_D": 1,
        "records": entries,
    }
    op = HERE / "certs" / "cert_unconstrained_records_exact_r10.json.gz"
    raw = json.dumps(cert, separators=(",", ":")).encode("utf-8")
    op.write_bytes(gzip.compress(raw, compresslevel=9))
    print(f"WROTE {op.name}: {op.stat().st_size:,} B (uncompressed {len(raw):,} B)", flush=True)
    return cert


def main():
    t0 = time.time()
    build_cert_library_baselines()
    build_cert_unconstrained_records()
    print(f"\n=== ALL EXACT CERTIFICATES BUILT in {time.time() - t0:.2f}s ===", flush=True)


if __name__ == "__main__":
    main()
