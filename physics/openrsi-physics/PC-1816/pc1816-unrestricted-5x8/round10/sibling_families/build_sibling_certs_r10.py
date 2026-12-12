#!/usr/bin/env python3
"""Complete exact zero-float certificate builder for round10/sibling_families/ over Q(i, sqrt(3)) = Q(zeta_12).

Builds FOUR self-contained, zero-float, gzip-compressed JSON certificates in certs/:
  1. certs/cert_w_empty_siblings_r10.json.gz
       Five exact Farkas dual W_C = empty proofs over Q(i, sqrt(3)):
         - H_3_1(H_0), H_3_1(U_Qi_345), H_3_0(H_0), H_4_0(H_0), H_4_2(H_0).
  2. certs/cert_h40_f3_allstate_q12.json.gz
       Complete exact ALL-STATE solution of H_4_0(F_3) [m=5, C_4 1-axis <diag(1,1,i)> at F_3]:
         - Exact W_C(H_4_0(F_3)) = {I_3/3} (18 exact traceless cuts sum==0 rank==8 + 72 C_4-orbits I_3/3 in W_C)
         - Exact ALL-STATE 17-clique (136 exact pair separators) => min_POVM >= f_cov >= 17!
  3. certs/cert_h42_f3_allstate_q12.json.gz
       Complete exact ALL-STATE geometry & lower bound of H_4_2(F_3) [m=5, C_4 <diag(1,i,-1)> at F_3]:
         - Exact 1D Line Segment Theorem: W_C(H_4_2(F_3)) = conv{I_3/3, diag(4/11, 3/11, 4/11)}
           (24 segment-tight cuts sum==0 rank==7 + H_bot + H_top + 72 C_4-orbits at BOTH endpoints!)
         - Exact ALL-STATE 11-clique on conv{G_0, G_1} (55 exact pair separators) => min_POVM >= f_cov >= 11!
  4. certs/cert_nonmax_only_h60_q12.json.gz
       Exact strictly non-maximal-only viable witness H_6_0(U_Qi_2021) [m=7, C_6 1-axis, U in Q(i)]:
         - Exact proof I_3/3 not in W_C (explicit 1-axis dual H^{(0,k)} with Tr < 0)
         - Exact proof G_0 = diag(3/10, 3/10, 4/10) in W_C (369 C_6-orbits covering all 2,187 words!)
         - Exact 10-clique at G_0 (45 exact pair separators) => min_POVM(G_0) >= 10 > 6!
"""
import gzip
import itertools
import json
import math
import os
import sys
import time
import warnings
from fractions import Fraction

for _v in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "VECLIB_MAXIMUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[_v] = "1"
warnings.filterwarnings("ignore")

import cvxpy as cp
import numpy as np
from scipy.linalg import qr as scipy_qr
from scipy.optimize import linprog

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
for p in (
    os.path.join(ROOT, "round4", "lib8to11"),
    os.path.join(ROOT, "round5", "lib8to11"),
    os.path.join(ROOT, "round8", "hunt_alg_povm"),
    os.path.join(ROOT, "search"),
):
    if p not in sys.path:
        sys.path.insert(0, p)

import engine as E
import povm_core_r8 as PC

sys.path.insert(0, HERE)
import classify_and_scan_r10 as CS

S3 = math.sqrt(3.0)

# ============================================================
# Exact Q(i, sqrt(3)) = Q(zeta_12) arithmetic
# ============================================================
Q12_0 = (0, 0, 0, 0)
Q12_1 = (1, 0, 0, 0)
Q12_I = (0, 1, 0, 0)
Q12_MI = (0, -1, 0, 0)
Q12_2 = (2, 0, 0, 0)
Q12_2W = (-1, 0, 0, 1)
Q12_2W2 = (-1, 0, 0, -1)

def q12_add(x, y):
    return (x[0] + y[0], x[1] + y[1], x[2] + y[2], x[3] + y[3])

def q12_sub(x, y):
    return (x[0] - y[0], x[1] - y[1], x[2] - y[2], x[3] - y[3])

def q12_neg(x):
    return (-x[0], -x[1], -x[2], -x[3])

def q12_mul(x, y):
    a0, b0, c0, d0 = x
    a1, b1, c1, d1 = y
    return (
        a0*a1 - b0*b1 + 3*c0*c1 - 3*d0*d1,
        a0*b1 + b0*a1 + 3*c0*d1 + 3*d0*c1,
        a0*c1 - b0*d1 + c0*a1 - d0*b1,
        a0*d1 + b0*c1 + c0*b1 + d0*a1,
    )

def q12_conj(x):
    return (x[0], -x[1], x[2], -x[3])

def q12_scale_int(k, x):
    return (k*x[0], k*x[1], k*x[2], k*x[3])

def q12_is_zero(x):
    return x[0] == 0 and x[1] == 0 and x[2] == 0 and x[3] == 0

def q12_is_real(x):
    return x[1] == 0 and x[3] == 0

def q12_real_sign(a, c):
    if a == 0 and c == 0:
        return 0
    if a >= 0 and c >= 0:
        return 1
    if a <= 0 and c <= 0:
        return -1
    lhs = a * a
    rhs = 3 * c * c
    if a > 0:
        return 1 if lhs > rhs else (-1 if lhs < rhs else 0)
    return 1 if rhs > lhs else (-1 if rhs < lhs else 0)

def q12_to_complex(x, den=1):
    return complex(x[0] + x[2]*S3, x[1] + x[3]*S3) / den

def q12_vec_dot(u, v):
    s = Q12_0
    for uk, vk in zip(u, v):
        s = q12_add(s, q12_mul(q12_conj(uk), vk))
    return s

def q12_cross(u, v):
    c0 = q12_sub(q12_mul(u[1], v[2]), q12_mul(u[2], v[1]))
    c1 = q12_sub(q12_mul(u[2], v[0]), q12_mul(u[0], v[2]))
    c2 = q12_sub(q12_mul(u[0], v[1]), q12_mul(u[1], v[0]))
    return (q12_conj(c0), q12_conj(c1), q12_conj(c2))

def q12_gcd_vec(v):
    g = 0
    for x in v:
        for t in x:
            g = math.gcd(g, abs(int(t)))
    if g <= 1:
        return v
    return tuple(tuple(int(t)//g for t in x) for x in v)

def q12_mat_mul(A, B):
    m = len(A); k = len(B); n = len(B[0])
    out = []
    for i in range(m):
        row = []
        for j in range(n):
            s = Q12_0
            for t in range(k):
                s = q12_add(s, q12_mul(A[i][t], B[t][j]))
            row.append(s)
        out.append(row)
    return out

def q12_mat_dag(A):
    m = len(A); n = len(A[0])
    return [[q12_conj(A[i][j]) for i in range(m)] for j in range(n)]

def q12_det2(M):
    return q12_sub(q12_mul(M[0][0], M[1][1]), q12_mul(M[0][1], M[1][0]))

def q12_det3(M):
    t0 = q12_mul(M[0][0], q12_sub(q12_mul(M[1][1], M[2][2]), q12_mul(M[1][2], M[2][1])))
    t1 = q12_mul(M[0][1], q12_sub(q12_mul(M[1][0], M[2][2]), q12_mul(M[1][2], M[2][0])))
    t2 = q12_mul(M[0][2], q12_sub(q12_mul(M[1][0], M[2][1]), q12_mul(M[1][1], M[2][0])))
    return q12_add(q12_sub(t0, t1), t2)

def q12_is_pd_2x2(M):
    if not (q12_is_real(M[0][0]) and q12_is_real(M[1][1]) and M[0][1] == q12_conj(M[1][0])):
        return False
    if q12_real_sign(M[0][0][0], M[0][0][2]) <= 0:
        return False
    d = q12_det2(M)
    return q12_is_real(d) and q12_real_sign(d[0], d[2]) > 0

def q12_is_psd_2x2(M):
    if not (q12_is_real(M[0][0]) and q12_is_real(M[1][1]) and M[0][1] == q12_conj(M[1][0])):
        return False
    if q12_real_sign(M[0][0][0], M[0][0][2]) < 0 or q12_real_sign(M[1][1][0], M[1][1][2]) < 0:
        return False
    d = q12_det2(M)
    return q12_is_real(d) and q12_real_sign(d[0], d[2]) >= 0

def q12_is_pd_3x3(M):
    for i in range(3):
        if not q12_is_real(M[i][i]):
            return False
        for j in range(i + 1, 3):
            if M[i][j] != q12_conj(M[j][i]):
                return False
    if q12_real_sign(M[0][0][0], M[0][0][2]) <= 0:
        return False
    d2 = q12_det2([[M[0][0], M[0][1]], [M[1][0], M[1][1]]])
    if not (q12_is_real(d2) and q12_real_sign(d2[0], d2[2]) > 0):
        return False
    d3 = q12_det3(M)
    return q12_is_real(d3) and q12_real_sign(d3[0], d3[2]) > 0

def q12_quad_form(v, H):
    Hv = []
    for i in range(3):
        s = Q12_0
        for j in range(3):
            s = q12_add(s, q12_mul(H[i][j], v[j]))
        Hv.append(s)
    return q12_vec_dot(v, Hv)

def q12_tr_prod(H, G):
    s = Q12_0
    for i in range(3):
        for j in range(3):
            s = q12_add(s, q12_mul(H[i][j], G[j][i]))
    return s

def pack_herm_q12(H):
    return [
        int(H[0][0][0]), int(H[0][0][2]),
        int(H[1][1][0]), int(H[1][1][2]),
        int(H[2][2][0]), int(H[2][2][2]),
        *[int(t) for t in H[0][1]],
        *[int(t) for t in H[0][2]],
        *[int(t) for t in H[1][2]],
    ]

def round_herm_to_zi(H_np, scale):
    H = [[Q12_0 for _ in range(3)] for _ in range(3)]
    for i in range(3):
        H[i][i] = (int(round(float(H_np[i, i].real) * scale)), 0, 0, 0)
    for i in range(3):
        for j in range(i + 1, 3):
            H[i][j] = (int(round(float(H_np[i, j].real) * scale)),
                       int(round(float(H_np[i, j].imag) * scale)), 0, 0)
            H[j][i] = q12_conj(H[i][j])
    return H

def q12_perp_basis_from_basis(B_rays, a_idx):
    cols = [B_rays[j] for j in range(3) if j != a_idx]
    return [[cols[0][r], cols[1][r]] for r in range(3)]

def q12_restrict_2x2(H, B_cols):
    return q12_mat_mul(q12_mat_dag(B_cols), q12_mat_mul(H, B_cols))

def conj_phase(H, p0, p1, p2, den_sq=1):
    ps = [p0, p1, p2]
    out = [[None]*3 for _ in range(3)]
    for r in range(3):
        for c in range(3):
            v = q12_mul(q12_mul(ps[r], H[r][c]), q12_conj(ps[c]))
            assert all(t % den_sq == 0 for t in v)
            out[r][c] = tuple(t // den_sq for t in v)
    return out

def phase_q12(k, n):
    k = k % n
    if n == 3:
        return [Q12_2, Q12_2W, Q12_2W2][k]
    if n == 4:
        return [(2, 0, 0, 0), (0, 2, 0, 0), (-2, 0, 0, 0), (0, -2, 0, 0)][k]
    if n == 6:
        return [(2, 0, 0, 0), (1, 0, 0, 1), (-1, 0, 0, 1), (-2, 0, 0, 0), (-1, 0, 0, -1), (1, 0, 0, -1)][k]
    raise ValueError(n)

def exact_U_F3():
    return [
        (Q12_2, Q12_2, Q12_2),
        (Q12_2, Q12_2W, Q12_2W2),
        (Q12_2, Q12_2W2, Q12_2W),
    ]

def exact_U_H0():
    return [
        ((1, 0, 0, 0), (2, 0, 0, 0), (2, 0, 0, 0)),
        ((2, 0, 0, 0), (1, 0, 0, 0), (-2, 0, 0, 0)),
        ((2, 0, 0, 0), (-2, 0, 0, 0), (1, 0, 0, 0)),
    ]

def exact_U_Qi_ckm(ca, sa, da, cb, sb, db, cc, sc, dc):
    M1 = [
        [(cb*ca, 0, 0, 0), (cb*sa, 0, 0, 0), (sb*da, 0, 0, 0)],
        [(-db*sa, 0, 0, 0), (db*ca, 0, 0, 0), Q12_0],
        [(-sb*ca, 0, 0, 0), (-sb*sa, 0, 0, 0), (cb*da, 0, 0, 0)],
    ]
    M2 = [M1[0], [q12_mul(Q12_I, x) for x in M1[1]], M1[2]]
    R23 = [
        [(dc, 0, 0, 0), Q12_0, Q12_0],
        [Q12_0, (cc, 0, 0, 0), (sc, 0, 0, 0)],
        [Q12_0, (-sc, 0, 0, 0), (cc, 0, 0, 0)],
    ]
    U_mat = q12_mat_mul(R23, M2)
    cols = [tuple(U_mat[r][c] for r in range(3)) for c in range(3)]
    norm_sq = (da * db * dc) ** 2
    for i in range(3):
        assert q12_vec_dot(cols[i], cols[i]) == (norm_sq, 0, 0, 0)
        for j in range(i + 1, 3):
            assert q12_is_zero(q12_vec_dot(cols[i], cols[j]))
    return cols

def build_exact_bases_q12(H_class, U_cols):
    n = H_class["order"]
    bases = [[(Q12_1, Q12_0, Q12_0), (Q12_0, Q12_1, Q12_0), (Q12_0, Q12_0, Q12_1)]]
    for elem in H_class["elements_mod_n"]:
        ph = [phase_q12(e, n) for e in elem]
        B = [q12_gcd_vec(tuple(q12_mul(ph[r], u[r]) for r in range(3))) for u in U_cols]
        bases.append(B)
    for B in bases:
        for i in range(3):
            assert not q12_is_zero(q12_vec_dot(B[i], B[i]))
            for j in range(i + 1, 3):
                assert q12_is_zero(q12_vec_dot(B[i], B[j]))
    return bases

def exact_bases_to_numpy(bases):
    out = []
    for B in bases:
        arr = []
        for v in B:
            z = np.array([q12_to_complex(x) for x in v], dtype=complex)
            z /= np.linalg.norm(z)
            arr.append(z)
        out.append(arr)
    return out

def herm_to_18(H):
    return [
        H[0][0][0], H[0][0][2],
        H[1][1][0], H[1][1][2],
        H[2][2][0], H[2][2][2],
        H[0][1][0], H[0][1][2], H[0][1][1], H[0][1][3],
        H[0][2][0], H[0][2][2], H[0][2][1], H[0][2][3],
        H[1][2][0], H[1][2][2], H[1][2][1], H[1][2][3],
    ]

def exact_rref_rank_q12_herm(H_list):
    def rs_sub(x, y): return (x[0] - y[0], x[1] - y[1])
    def rs_mul(x, y): return (x[0]*y[0] + 3*x[1]*y[1], x[0]*y[1] + x[1]*y[0])
    def rs_inv(x):
        den = x[0]*x[0] - 3*x[1]*x[1]
        return (x[0] / den, -x[1] / den)
    def rs_zero(x): return x[0] == 0 and x[1] == 0
    rows = []
    for H in H_list:
        rows.append([
            (Fraction(H[0][0][0]), Fraction(H[0][0][2])),
            (Fraction(H[1][1][0]), Fraction(H[1][1][2])),
            (Fraction(H[2][2][0]), Fraction(H[2][2][2])),
            (Fraction(H[0][1][0]), Fraction(H[0][1][2])),
            (Fraction(H[0][1][1]), Fraction(H[0][1][3])),
            (Fraction(H[0][2][0]), Fraction(H[0][2][2])),
            (Fraction(H[0][2][1]), Fraction(H[0][2][3])),
            (Fraction(H[1][2][0]), Fraction(H[1][2][2])),
            (Fraction(H[1][2][1]), Fraction(H[1][2][3])),
        ])
    rk = 0
    m = len(rows)
    for col in range(9):
        piv = next((r for r in range(rk, m) if not rs_zero(rows[r][col])), -1)
        if piv < 0:
            continue
        rows[rk], rows[piv] = rows[piv], rows[rk]
        invp = rs_inv(rows[rk][col])
        rows[rk] = [rs_mul(x, invp) for x in rows[rk]]
        for r in range(m):
            if r != rk and not rs_zero(rows[r][col]):
                f = rows[r][col]
                rows[r] = [rs_sub(rows[r][j], rs_mul(f, rows[rk][j])) for j in range(9)]
        rk += 1
    return rk

def snap_real_to_q_sqrt3(x, dens=(1, 2, 3, 4, 6, 8, 12, 16, 24, 36, 48, 52), c_lim=40, tol=1e-7):
    """Snap float x to exact (a, c, D) meaning (a + c*sqrt(3)) / D with minimal D and |a|+|c|."""
    best = None
    for D in dens:
        y = x * D
        for c in range(-c_lim, c_lim + 1):
            a = int(round(y - c * S3))
            err = abs(y - (a + c * S3)) / D
            if err < tol:
                score = (D, abs(a) + abs(c), err)
                if best is None or score < best[0]:
                    best = (score, (a, c, D))
        if best is not None:
            return best[1]
    try:
        import mpmath as mp
        mp.mp.dps = 18
        for mtol in (1e-8, 1e-7, 1e-6):
            rel = mp.pslq([mp.mpf(x), mp.mpf(1), mp.sqrt(3)], tol=mtol, maxcoeff=2000)
            if rel is not None and rel[0] != 0:
                q, p, r = int(rel[0]), int(rel[1]), int(rel[2])
                if q < 0:
                    q, p, r = -q, -p, -r
                a, c, D = -p, -r, q
                if abs(x - (a + c * S3) / D) < max(tol, 1e-6):
                    return (a, c, D)
    except Exception:
        pass
    return None

def snap_complex_to_q12(z, tol=1e-7):
    """Snap complex z to exact ((a, b, c, d), D) meaning (a + b*i + c*sqrt(3) + d*i*sqrt(3)) / D."""
    r = snap_real_to_q_sqrt3(float(z.real), tol=tol)
    im = snap_real_to_q_sqrt3(float(z.imag), tol=tol)
    if r is None or im is None:
        return None
    a, c, Dr = r
    b, d, Di = im
    D = (Dr * Di) // math.gcd(Dr, Di)
    fr, fi = D // Dr, D // Di
    return ((a * fr, b * fi, c * fr, d * fi), D)


# ============================================================
# 1. Exact W = empty Farkas Dual Certificate Builder
# ============================================================
def build_w_empty_farkas(name, H_class, U_label, U_cols):
    t0 = time.time()
    bases = build_exact_bases_q12(H_class, U_cols)
    m = len(bases)
    np_bases = exact_bases_to_numpy(bases)
    distinct = []; s_ridx = []
    for B in np_bases:
        ri = []
        for v in B:
            found = next((k for k, u in enumerate(distinct) if abs(np.vdot(u, v)) > 1.0 - 1e-9), -1)
            if found < 0:
                found = len(distinct); distinct.append(v)
            ri.append(found)
        s_ridx.append(ri)
    MC = PC.build_mc_r8(distinct, s_ridx, max_exact=8500)
    rw = E.solve_W_active(MC, objective_D=None, max_rounds=40, batch_add=14, tol=1e-9)
    assert rw["feasible"] is False, f"{name} is NOT W=empty!"

    active_words = set()
    G_var = cp.Variable((3, 3), hermitian=True)
    cons = [G_var >> 0, cp.trace(G_var) == 1]
    for _ in range(30):
        prob = cp.Problem(cp.Minimize(0), cons)
        prob.solve(solver=cp.SCS, eps=1e-9, max_iters=6000)
        if prob.status in ("infeasible", "infeasible_inaccurate") or G_var.value is None:
            break
        G_cur = (G_var.value + G_var.value.conj().T) / 2.0
        G_cur /= max(float(np.trace(G_cur).real), 1e-12)
        cone_cur = PC.make_cone_safe(MC, G=G_cur)
        bad = []
        for wi, rm in enumerate(MC.rset_masks):
            if not cone_cur.in_K(rm):
                val, H_cut = cone_cur.word_margin_dual(rm)
                if val < -1e-7:
                    bad.append((val, wi, H_cut))
        if not bad:
            raise RuntimeError(f"{name}: found feasible G!")
        bad.sort(key=lambda x: x[0])
        for val, wi, H_cut in bad[:12]:
            active_words.add(wi)
            cons.append(cp.real(cp.trace(H_cut @ G_var)) >= 0)
    S_words = sorted(active_words)
    all_words = list(itertools.product(range(3), repeat=m))
    np_perp = {(bi, ai): np.column_stack([np_bases[bi][j] for j in range(3) if j != ai]) for bi in range(m) for ai in range(3)}
    q12_perp = {(bi, ai): q12_perp_basis_from_basis(bases[bi], ai) for bi in range(m) for ai in range(3)}

    H_vars = [cp.Variable((3, 3), hermitian=True) for _ in S_words]
    t_var = cp.Variable()
    f_cons = [t_var >= 0]
    for idx, wi in enumerate(S_words):
        for bi, ai in enumerate(all_words[wi]):
            B2 = np_perp[(bi, ai)]
            f_cons.append(B2.conj().T @ H_vars[idx] @ B2 >> t_var * np.eye(2))
        f_cons.append(cp.norm(H_vars[idx], "fro") <= 1.0)
    f_cons.append(-sum(H_vars) >> t_var * np.eye(3))
    f_prob = cp.Problem(cp.Maximize(t_var), f_cons)
    f_prob.solve(solver=cp.SCS, eps=1e-9, max_iters=15000)
    assert f_prob.status in ("optimal", "optimal_inaccurate") and float(t_var.value) > 1e-5
    kept = [(wi, H_vars[idx].value) for idx, wi in enumerate(S_words) if np.linalg.norm(H_vars[idx].value, "fro") > 1e-4]

    exact_entries = None; used_scale = None
    for scale in (16, 32, 64, 128, 256, 512, 1024, 2048, 4096):
        cand = []; ok = True; sumH = [[Q12_0]*3 for _ in range(3)]
        for wi, Hv in kept:
            He = round_herm_to_zi(Hv, scale)
            w_tup = all_words[wi]
            for bi, ai in enumerate(w_tup):
                if not q12_is_pd_2x2(q12_restrict_2x2(He, q12_perp[(bi, ai)])):
                    ok = False; break
            if not ok:
                break
            for r in range(3):
                for c in range(3):
                    sumH[r][c] = q12_add(sumH[r][c], He[r][c])
            cand.append({"word": list(w_tup), "H": pack_herm_q12(He)})
        if ok and q12_is_pd_3x3([[q12_neg(sumH[r][c]) for c in range(3)] for r in range(3)]):
            exact_entries = cand; used_scale = scale; break
    assert exact_entries is not None
    print(f"  [W=empty EXACT] {name}: |S|={len(exact_entries)}, scale={used_scale} ({time.time()-t0:.2f}s)", flush=True)
    return {
        "name": name, "H_id": H_class["id"], "H_order": H_class["order"],
        "H_elements": [list(e) for e in H_class["elements_mod_n"]],
        "U_label": U_label, "U_cols_q12": [[list(x) for x in col] for col in U_cols],
        "scale": used_scale, "cuts": exact_entries,
    }


# ============================================================
# 2. Exact W-membership builder (psd2 for interior + rank1 over Z[sqrt(3)]_{>0} for boundary!)
# ============================================================
def build_exact_W_membership_hybrid(bases, H_class, G_q12, G_den, boundary_duals=None):
    m = len(bases)
    n = H_class["order"]
    elems = [tuple(e) for e in H_class["elements_mod_n"]]
    gen = tuple(H_class["generator"])
    def add_mod(x, y):
        t = tuple((x[i] + y[i]) % n for i in range(3))
        return tuple((t[i] - t[0]) % n for i in range(3))
    perm = [elems.index(add_mod(e, gen)) for e in elems]
    inv_perm = [0] * n
    for j, pj in enumerate(perm):
        inv_perm[pj] = j

    all_words = list(itertools.product(range(3), repeat=m))
    seen = set(); reps = []
    for w in all_words:
        if w in seen:
            continue
        cur = w; orb = set()
        for _ in range(n):
            orb.add(cur)
            cur = (cur[0],) + tuple(cur[1 + inv_perm[k]] for k in range(n))
        seen |= orb
        reps.append(min(orb))

    G_np = np.array([[q12_to_complex(G_q12[r][c], G_den) for c in range(3)] for r in range(3)], dtype=complex)
    G_np = (G_np + G_np.conj().T) / 2.0

    q12_perp = {}
    np_perp = {}
    for bi in range(m):
        for ai in range(3):
            B_q = q12_perp_basis_from_basis(bases[bi], ai)
            q12_perp[(bi, ai)] = B_q
            B_np = np.array([[q12_to_complex(B_q[r][c]) for c in range(2)] for r in range(3)], dtype=complex)
            sc = float(np.linalg.norm(B_np, "fro"))
            np_perp[(bi, ai)] = (B_np / sc, sc)

    E2_q12 = [
        [[Q12_1, Q12_0], [Q12_0, Q12_0]],
        [[Q12_0, Q12_0], [Q12_0, Q12_1]],
        [[Q12_0, Q12_1], [Q12_1, Q12_0]],
        [[Q12_0, Q12_I], [Q12_MI, Q12_0]],
    ]
    gen18 = {}
    for bi in range(m):
        for ai in range(3):
            B_q = q12_perp[(bi, ai)]
            B_dag = q12_mat_dag(B_q)
            cols = []
            for mult_s3 in (False, True):
                for t in range(4):
                    E_mat = E2_q12[t]
                    if mult_s3:
                        E_mat = [[q12_mul((0, 0, 1, 0), x) for x in row] for row in E_mat]
                    img = q12_mat_mul(q12_mat_mul(B_q, E_mat), B_dag)
                    cols.append(herm_to_18(img))
            gen18[(bi, ai)] = cols

    rhs18 = herm_to_18(G_q12)
    decomps = []
    n_psd2 = 0; n_rank1 = 0

    for w in reps:
        # Scale each basis block bi by exact integer congruence diag(g0, g1) where g_j = isqrt(norm^2(v_j))
        # so M_b = diag(1/g0, 1/g1) Y_b diag(1/g0, 1/g1) >> 0 <=> Y_b >> 0 AND every column of A_flt is O(1)!
        A_int = np.zeros((18, 8 * m), dtype=object)
        A_flt = np.zeros((18, 8 * m), dtype=float)
        col_n2 = [1] * (8 * m)
        for bi, ai in enumerate(w):
            v0, v1 = [bases[bi][j] for j in range(3) if j != ai]
            g0 = max(1, math.isqrt(max(1, int(q12_vec_dot(v0, v0)[0]))))
            g1 = max(1, math.isqrt(max(1, int(q12_vec_dot(v1, v1)[0]))))
            scs = [g0 * g0, g1 * g1, g0 * g1, g0 * g1, g0 * g0, g1 * g1, g0 * g1, g0 * g1]
            g_cols = gen18[(bi, ai)]
            for k in range(8):
                col_n2[8*bi + k] = scs[k]
                for r in range(18):
                    A_int[r, 8*bi + k] = int(g_cols[k][r])
                    A_flt[r, 8*bi + k] = float(g_cols[k][r]) / float(scs[k])

        # Solve 18-equation SDP in O(1)-scaled variable y_var (where x_c = y_c / col_n2[c])!
        y_var = cp.Variable(8 * m)
        t_var = cp.Variable()
        cons = [t_var >= 0, A_flt @ y_var == np.array(rhs18, dtype=float), cp.norm_inf(y_var) <= 40.0]
        for bi, ai in enumerate(w):
            s0 = y_var[8*bi + 0] + S3 * y_var[8*bi + 4]
            s1 = y_var[8*bi + 1] + S3 * y_var[8*bi + 5]
            sr = y_var[8*bi + 2] + S3 * y_var[8*bi + 6]
            si = y_var[8*bi + 3] + S3 * y_var[8*bi + 7]
            Mb_expr = cp.bmat([[s0, sr + 1j * si], [sr - 1j * si, s1]])
            cons.append(Mb_expr >> t_var * np.eye(2))
        prob = cp.Problem(cp.Maximize(t_var), cons)
        try:
            prob.solve(solver=cp.CLARABEL)
        except Exception:
            prob.solve(solver=cp.SCS, eps=1e-9, max_iters=15000)
        t_val = float(t_var.value) if (prob.status in ("optimal", "optimal_inaccurate") and t_var.value is not None) else -1.0

        solved = None
        if t_val > 1e-5:
            y_flt = np.array(y_var.value, dtype=float)
            _, R_r, P_r = scipy_qr(A_flt.T, pivoting=True)
            rank = int(np.sum(np.abs(np.diag(R_r)) > 1e-8 * np.max(np.abs(np.diag(R_r)))))
            piv_rows = sorted(int(x) for x in P_r[:rank])
            _, R_c, P_c = scipy_qr(A_flt[piv_rows, :], pivoting=True)
            piv_cols = [int(x) for x in P_c[:rank]]
            free_cols = [int(x) for x in P_c[rank:]]

            for D in (8, 16, 64, 256, 1024, 4096, 16384):
                x_free = [Fraction(int(round(y_flt[c] * D)), D * col_n2[c]) for c in free_cols]
                b_vec = [Fraction(rhs18[r]) for r in piv_rows]
                for c, xf in zip(free_cols, x_free):
                    if xf != 0:
                        for ii, r in enumerate(piv_rows):
                            if A_int[r, c] != 0:
                                b_vec[ii] -= A_int[r, c] * xf
                M_sys = [[Fraction(A_int[r, c]) for c in piv_cols] + [b_vec[ii]] for ii, r in enumerate(piv_rows)]
                sing = False
                for col in range(rank):
                    piv = next((row for row in range(col, rank) if M_sys[row][col] != 0), -1)
                    if piv < 0:
                        sing = True; break
                    if piv != col:
                        M_sys[col], M_sys[piv] = M_sys[piv], M_sys[col]
                    pv = M_sys[col][col]
                    M_sys[col] = [z / pv for z in M_sys[col]]
                    for row in range(rank):
                        if row != col and M_sys[row][col] != 0:
                            f = M_sys[row][col]
                            M_sys[row] = [M_sys[row][j] - f * M_sys[col][j] for j in range(rank + 1)]
                if sing:
                    break
                x_full = [Fraction(0)] * (8 * m)
                for c, xf in zip(free_cols, x_free):
                    x_full[c] = xf
                for ii, c in enumerate(piv_cols):
                    x_full[c] = M_sys[ii][rank]
                if not all(sum(A_int[r, c] * x_full[c] for c in range(8 * m) if x_full[c] != 0) == rhs18[r] for r in range(18)):
                    continue
                L = 1
                for z in x_full:
                    L = (L * z.denominator) // math.gcd(L, z.denominator)
                x_int = [int(z * L) for z in x_full]
                ok_psd = True; M_list = []
                for bi in range(m):
                    a0, a1, a2, a3, c0, c1, c2, c3 = x_int[8*bi : 8*bi + 8]
                    Mb = [[(a0, 0, c0, 0), (a2, a3, c2, c3)], [(a2, -a3, c2, -c3), (a1, 0, c1, 0)]]
                    if not q12_is_psd_2x2(Mb):
                        ok_psd = False; break
                    M_list.append([a0, c0, a1, c1, a2, a3, c2, c3])
                if ok_psd:
                    solved = {"word": list(w), "kind": "psd2", "scale": int(L), "M": M_list}
                    n_psd2 += 1
                    break

        if solved is None:
            # Mode 2: Boundary word!
            exact_terms_cand = []  # list of (bi, v_q12)
            if boundary_duals is not None and w in boundary_duals:
                # 100% EXACT analytic kernel extraction from exact Z[i,sqrt(3)] tight dual H_w!
                H_w = boundary_duals[w]
                for bi, ai in enumerate(w):
                    Bq = q12_perp[(bi, ai)]
                    M2 = q12_restrict_2x2(H_w, Bq)
                    other = [bases[bi][j] for j in range(3) if j != ai]
                    if all(q12_is_zero(M2[r][c]) for r in range(2) for c in range(2)):
                        exact_terms_cand.append((bi, other[0]))
                        exact_terms_cand.append((bi, other[1]))
                    elif q12_is_zero(q12_det2(M2)):
                        if not q12_is_zero(M2[0][0]) or not q12_is_zero(M2[0][1]):
                            c0, c1 = q12_neg(M2[0][1]), M2[0][0]
                        else:
                            c0, c1 = M2[1][1], q12_neg(M2[1][0])
                        v_q = tuple(q12_add(q12_mul(c0, other[0][r]), q12_mul(c1, other[1][r])) for r in range(3))
                        v_q = q12_gcd_vec(v_q)
                        assert q12_is_zero(q12_vec_dot(bases[bi][ai], v_q))
                        exact_terms_cand.append((bi, v_q))
            else:
                # Fallback: Clarabel SDP + exact Q(i,sqrt(3)) snap (works for simple small-denom boundaries!)
                M_vars = [cp.Variable((2, 2), hermitian=True) for _ in range(m)]
                cons2 = [M >> 0 for M in M_vars]
                S_expr = sum(np_perp[(bi, ai)][0] @ M_vars[bi] @ np_perp[(bi, ai)][0].conj().T for bi, ai in enumerate(w))
                cons2.append(S_expr == G_np)
                cp.Problem(cp.Minimize(0), cons2).solve(
                    solver=cp.CLARABEL, tol_gap_abs=1e-12, tol_gap_rel=1e-12, tol_feas=1e-12
                )
                for bi, ai in enumerate(w):
                    Mv = M_vars[bi].value
                    evals, evecs = np.linalg.eigh(Mv)
                    other = [bases[bi][j] for j in range(3) if j != ai]
                    for ev, cvec in zip(evals, evecs.T):
                        if ev > 1e-6:
                            if abs(cvec[0]) >= abs(cvec[1]):
                                sn = snap_complex_to_q12(cvec[1] / cvec[0], tol=1e-5)
                                assert sn is not None, f"Failed Q12 snap on {w} b={bi}: ratio={cvec[1]/cvec[0]}"
                                c1_q, D = sn
                                v_q = tuple(q12_add(q12_scale_int(D, other[0][r]), q12_mul(c1_q, other[1][r])) for r in range(3))
                            else:
                                sn = snap_complex_to_q12(cvec[0] / cvec[1], tol=1e-5)
                                assert sn is not None, f"Failed Q12 snap on {w} b={bi}: ratio={cvec[0]/cvec[1]}"
                                c0_q, D = sn
                                v_q = tuple(q12_add(q12_mul(c0_q, other[0][r]), q12_scale_int(D, other[1][r])) for r in range(3))
                            v_q = q12_gcd_vec(v_q)
                            assert q12_is_zero(q12_vec_dot(bases[bi][ai], v_q))
                            exact_terms_cand.append((bi, v_q))
            # Solve EXACT linear system: sum_k (a_k + c_k * sqrt(3)) * |v_k><v_k| = G_q12 over Q!
            # Each ray k contributes 2 rational unknowns (a_k, c_k) -> 2*K unknowns, 18 rational equations!
            K = len(exact_terms_cand)
            cols18 = []  # length 2*K: [1*|v><v|, sqrt(3)*|v><v|] for each k
            for bi, v in exact_terms_cand:
                outer1 = [[q12_mul(v[r], q12_conj(v[c])) for c in range(3)] for r in range(3)]
                outerS = [[q12_mul((0, 0, 1, 0), outer1[r][c]) for c in range(3)] for r in range(3)]
                cols18.append(herm_to_18(outer1))
                cols18.append(herm_to_18(outerS))
            # Solve via exact RREF on independent subset of columns (or minimum-norm LP to select positive weights)!
            A_flt = np.array(cols18, dtype=float).T  # 18 x 2K
            b_flt = np.array(rhs18, dtype=float)
            nz_rows = [r for r in range(18) if np.max(np.abs(A_flt[r])) > 0 or b_flt[r] != 0]
            # Use LP with constraint a_k + c_k*sqrt(3) >= 0 (and minimize sum |c_k| to prefer simple Q weights when possible!)
            # Variables: a_k (free), c_k (free), t_k >= |c_k| -> minimize sum t_k subject to A_eq x = b, a_k + s3*c_k >= 0!
            c_obj = np.zeros(3 * K)
            c_obj[2*K:] = 1.0
            A_eq = np.hstack([A_flt[nz_rows], np.zeros((len(nz_rows), K))])
            # Inequalities: -(a_k + s3*c_k) <= 0, c_k - t_k <= 0, -c_k - t_k <= 0
            A_ub_rows = []; b_ub_rows = []
            for k in range(K):
                r1 = np.zeros(3 * K); r1[2*k] = -1.0; r1[2*k + 1] = -S3; A_ub_rows.append(r1); b_ub_rows.append(0.0)
                r2 = np.zeros(3 * K); r2[2*k + 1] = 1.0; r2[2*K + k] = -1.0; A_ub_rows.append(r2); b_ub_rows.append(0.0)
                r3 = np.zeros(3 * K); r3[2*k + 1] = -1.0; r3[2*K + k] = -1.0; A_ub_rows.append(r3); b_ub_rows.append(0.0)
            bounds = [(None, None)] * (2 * K) + [(0, None)] * K
            res = linprog(c_obj, A_ub=np.array(A_ub_rows), b_ub=np.array(b_ub_rows),
                          A_eq=A_eq, b_eq=b_flt[nz_rows], bounds=bounds, method="highs")
            assert res.success, f"Exact Q(sqrt(3)) weight LP failed on boundary word {w}!"
            # Keep active columns (nonzero a_k or c_k) and solve exact Fraction system!
            x_lp = res.x[:2*K]
            act_cols = [j for j in range(2*K) if abs(x_lp[j]) > 1e-9]
            _, R_c, P_c = scipy_qr(A_flt[nz_rows][:, act_cols], pivoting=True)
            rk = int(np.sum(np.abs(np.diag(R_c)) > 1e-8 * np.max(np.abs(np.diag(R_c)))))
            sel = [act_cols[int(P_c[k])] for k in range(rk)]
            _, R_r, P_r = scipy_qr(A_flt[nz_rows][:, sel].T, pivoting=True)
            pr = [nz_rows[int(P_r[k])] for k in range(rk)]
            M_sys = [[Fraction(cols18[j][r]) for j in sel] + [Fraction(rhs18[r])] for r in pr]
            for col in range(rk):
                piv = next(row for row in range(col, rk) if M_sys[row][col] != 0)
                if piv != col:
                    M_sys[col], M_sys[piv] = M_sys[piv], M_sys[col]
                pv = M_sys[col][col]
                M_sys[col] = [z / pv for z in M_sys[col]]
                for row in range(rk):
                    if row != col and M_sys[row][col] != 0:
                        f = M_sys[row][col]
                        M_sys[row] = [M_sys[row][j] - f * M_sys[col][j] for j in range(rk + 1)]
            y_full = [Fraction(0)] * (2 * K)
            for ii, j in enumerate(sel):
                y_full[j] = M_sys[ii][rk]
            assert all(sum(cols18[j][r] * y_full[j] for j in range(2*K) if y_full[j] != 0) == rhs18[r] for r in range(18)), f"Residual mismatch on {w}!"
            L = 1
            for z in y_full:
                L = (L * z.denominator) // math.gcd(L, z.denominator)
            terms = []
            for k in range(K):
                wa = int(y_full[2*k] * L)
                wc = int(y_full[2*k + 1] * L)
                if wa == 0 and wc == 0:
                    continue
                assert q12_real_sign(wa, wc) > 0, f"Non-positive Z[sqrt(3)] weight ({wa}, {wc}) on {w}!"
                bi, v = exact_terms_cand[k]
                terms.append([[wa, wc], int(bi), [list(x) for x in v]])
            solved = {"word": list(w), "kind": "rank1", "scale": int(L), "terms": terms}
            n_rank1 += 1
        decomps.append(solved)

    return {"n_orbits": len(reps), "n_psd2": n_psd2, "n_rank1": n_rank1, "perm": perm, "decomps": decomps}


# ============================================================
# 3. Exact Pair Separator Builder
# ============================================================
def build_exact_pair_separator_q12(bases, w1, w2, G_list_q12, G_dens):
    m = len(bases)
    np_bases = exact_bases_to_numpy(bases)
    r1 = [(bi, w1[bi]) for bi in range(m)]
    r2 = [(bi, w2[bi]) for bi in range(m)]
    shared = []; lines_q12 = []; lines_np = []
    for bi1, ai1 in r1:
        v1 = bases[bi1][ai1]; v1_np = np_bases[bi1][ai1]
        for bi2, ai2 in r2:
            v2 = bases[bi2][ai2]; v2_np = np_bases[bi2][ai2]
            cr = q12_cross(v1, v2)
            if all(q12_is_zero(x) for x in cr):
                shared.append((bi1, ai1))
            else:
                lines_q12.append(q12_gcd_vec(cr))
                u_np = np.cross(v1_np, v2_np).conj()
                u_np /= np.linalg.norm(u_np)
                lines_np.append(u_np)
    shared_uniq = sorted(set(shared))
    G_nps = [np.array([[q12_to_complex(G[r][c], gd) for c in range(3)] for r in range(3)], dtype=complex)
             for G, gd in zip(G_list_q12, G_dens)]

    H_var = cp.Variable((3, 3), hermitian=True)
    t_var = cp.Variable()
    cons = [t_var >= 0, cp.norm(H_var, "fro") <= 1.0]
    for bi, ai in shared_uniq:
        B2 = np.column_stack([np_bases[bi][j] for j in range(3) if j != ai])
        cons.append(B2.conj().T @ H_var @ B2 >> t_var * np.eye(2))
    for u_np in lines_np:
        cons.append(cp.real(cp.quad_form(u_np, H_var)) >= t_var)
    for G_np in G_nps:
        cons.append(cp.real(cp.trace(H_var @ G_np)) <= -t_var)
    prob = cp.Problem(cp.Maximize(t_var), cons)
    prob.solve(solver=cp.SCS, eps=1e-9, max_iters=12000)
    if prob.status not in ("optimal", "optimal_inaccurate") or t_var.value is None or float(t_var.value) <= 1e-6:
        return None
    Hv = H_var.value
    q12_perp = {(bi, ai): q12_perp_basis_from_basis(bases[bi], ai) for bi, ai in shared_uniq}
    for scale in (16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384):
        He = round_herm_to_zi(Hv, scale)
        ok = True
        for bi, ai in shared_uniq:
            if not q12_is_pd_2x2(q12_restrict_2x2(He, q12_perp[(bi, ai)])):
                ok = False; break
        if not ok:
            continue
        for u in lines_q12:
            qf = q12_quad_form(u, He)
            if not (q12_is_real(qf) and q12_real_sign(qf[0], qf[2]) > 0):
                ok = False; break
        if not ok:
            continue
        for G_q in G_list_q12:
            tr = q12_tr_prod(He, G_q)
            if not (q12_is_real(tr) and q12_real_sign(tr[0], tr[2]) < 0):
                ok = False; break
        if ok:
            return pack_herm_q12(He)
    return None


def main():
    t_all = time.time()
    os.makedirs(os.path.join(HERE, "certs"), exist_ok=True)
    cls_map = CS.classify_diagonal_subgroups((3, 4, 5, 6))
    H_by_id = {c["id"]: c for n in (3, 4, 5, 6) for c in cls_map[n]["classes"]}

    U_F3 = exact_U_F3()
    U_H0 = exact_U_H0()
    U_Qi_small = exact_U_Qi_ckm(4, 3, 5, 4, 3, 5, 4, 3, 5)
    U_Qi_2021 = exact_U_Qi_ckm(21, 20, 29, 4, 3, 5, 21, 20, 29)
    I3_q12 = [[Q12_1 if i == j else Q12_0 for j in range(3)] for i in range(3)]
    all_w5 = list(itertools.product(range(3), repeat=5))
    all_w7 = list(itertools.product(range(3), repeat=7))

    # ============================================================
    # CERT 1: Five Exact Zero-Float W = empty Farkas Certificates
    # ============================================================
    print("=== 1. Building cert_w_empty_siblings_r10.json.gz ===", flush=True)
    w_empty_certs = [
        build_w_empty_farkas("H_3_1_at_H0", H_by_id["H_3_1"], "H0_rational", U_H0),
        build_w_empty_farkas("H_3_1_at_U_Qi_345", H_by_id["H_3_1"], "U_Qi_345_complex", U_Qi_small),
        build_w_empty_farkas("H_3_0_at_H0", H_by_id["H_3_0"], "H0_rational", U_H0),
        build_w_empty_farkas("H_4_0_at_H0", H_by_id["H_4_0"], "H0_rational", U_H0),
        build_w_empty_farkas("H_4_2_at_H0", H_by_id["H_4_2"], "H0_rational", U_H0),
    ]
    p1 = os.path.join(HERE, "certs", "cert_w_empty_siblings_r10.json.gz")
    with gzip.open(p1, "wt", encoding="utf-8") as f:
        json.dump({"kind": "w_empty_farkas_siblings_r10", "field": "Q(i,sqrt(3))", "certs": w_empty_certs}, f, separators=(",", ":"))
    print(f"  Wrote {p1} ({os.path.getsize(p1)} B)", flush=True)

    # ============================================================
    # CERT 2: H_4_0(F_3) Complete All-State Certificate
    # ============================================================
    print("\n=== 2. Building cert_h40_f3_allstate_q12.json.gz ===", flush=True)
    t0 = time.time()
    H40 = H_by_id["H_4_0"]
    bases40 = build_exact_bases_q12(H40, U_F3)
    h40_w_cuts = []
    for i_axis in (0, 1):
        for k in range(3):
            w_u = (i_axis, k, k, k, k)
            h01 = q12_neg(phase_q12((3 - k) % 3, 3))
            H_u = [[Q12_0]*3 for _ in range(3)]
            H_u[i_axis][i_axis] = (-2, 0, 0, 0); H_u[2][2] = (2, 0, 0, 0)
            H_u[0][1] = h01; H_u[1][0] = q12_conj(h01)
            h40_w_cuts.append((w_u, H_u, 4))
    H_seed40 = [
        [(2, 0, 0, 0), (-1, 0, 0, -1), (-3, -3, 1, -1)],
        [(-1, 0, 0, 1), (2, 0, 0, 0), (-3, -3, -1, 1)],
        [(-3, 3, 1, 1), (-3, 3, -1, -1), (-4, 0, 0, 0)],
    ]
    w_seed40 = (2, 0, 2, 2, 0)
    for t in range(4):
        for k in range(3):
            w_img = (w_seed40[0],) + tuple((w_seed40[1 + (j - t) % 4] + k) % 3 for j in range(4))
            p0 = phase_q12(0, 3); p1 = phase_q12(k, 3)
            p2 = tuple(x // 2 for x in q12_mul(phase_q12(t, 4), phase_q12((2*k) % 3, 3)))
            H_img = conj_phase(H_seed40, p0, p1, p2, den_sq=4)
            h40_w_cuts.append((w_img, H_img, 1))
    sumH = [[Q12_0]*3 for _ in range(3)]
    for w_c, H_c, wt in h40_w_cuts:
        assert q12_is_zero(q12_add(q12_add(H_c[0][0], H_c[1][1]), H_c[2][2]))
        for bi, ai in enumerate(w_c):
            assert q12_is_psd_2x2(q12_restrict_2x2(H_c, q12_perp_basis_from_basis(bases40[bi], ai)))
        for r in range(3):
            for c in range(3):
                sumH[r][c] = q12_add(sumH[r][c], q12_scale_int(wt, H_c[r][c]))
    assert all(q12_is_zero(sumH[r][c]) for r in range(3) for c in range(3))
    assert exact_rref_rank_q12_herm([H_c for _, H_c, _ in h40_w_cuts]) == 8

    # Build exact boundary_duals map for ALL 15 boundary orbits of H_4_0(F3)!
    bduals40 = {w_c: H_c for w_c, H_c, _ in h40_w_cuts}
    # Add the 24-element C_4 x C_3 x swap(0<->1) orbit of H_dual on (0, 0, 0, 1, 1)!
    # Scaled by 2 in Z[i,sqrt(3)]: diag=[-10, 6, 4], h01=14*w=(-7,0,0,7),
    # h02=3*(-3+i*s3)*(1-i) = (-9+3*s3) + i*(9+3*s3) = (-9, 9, 3, 3),
    # h12=(-3-s3) + i*(3-s3) = (-3, 3, -1, -1)
    H_orbB = [
        [(-10, 0, 0, 0), (-7, 0, 0, 7), (-9, 9, 3, 3)],
        [(-7, 0, 0, -7), (6, 0, 0, 0), (-3, 3, -1, -1)],
        [(-9, -9, 3, -3), (-3, -3, -1, 1), (4, 0, 0, 0)],
    ]
    w_orbB = (0, 0, 0, 1, 1)
    for swap01 in (False, True):
        if swap01:
            # Swap coordinates 0 and 1 (also conjugates F3 cols 1 <-> 2? Wait: F3[0]=(1,1,1), F3[1]=(1,w,w^2) -> (w,1,w^2) = w*(1,w^2,w) = F3[2]!)
            # So swapping coords 0 <-> 1 maps basis 0: 0<->1, and bases 1..4: col 0->0, 1<->2!
            P01 = [1, 0, 2]
            H_sw = [[H_orbB[P01[r]][P01[c]] for c in range(3)] for r in range(3)]
            w_sw = (1, 0, 0, 2, 2)
        else:
            H_sw = H_orbB; w_sw = w_orbB
        for t in range(4):
            for k in range(3):
                w_img = (w_sw[0],) + tuple((w_sw[1 + (j - t) % 4] + k) % 3 for j in range(4))
                p0 = phase_q12(0, 3); p1 = phase_q12(k, 3)
                p2 = tuple(x // 2 for x in q12_mul(phase_q12(t, 4), phase_q12((2*k) % 3, 3)))
                H_img = conj_phase(H_sw, p0, p1, p2, den_sq=4)
                bduals40[w_img] = H_img

    wmem40 = build_exact_W_membership_hybrid(bases40, H40, I3_q12, 3, boundary_duals=bduals40)
    print(f"  H_4_0(F3) I/3 in W_C: {wmem40['n_orbits']} orbits (psd2={wmem40['n_psd2']}, rank1={wmem40['n_rank1']}) VERIFIED!", flush=True)

    np40 = exact_bases_to_numpy(bases40)
    MC40 = PC.build_mc_r8([v for B in np40 for v in B], [[3*i+j for j in range(3)] for i in range(5)], max_exact=20000)
    cone40 = PC.make_cone_safe(MC40)
    eligs40 = [MC40.elig_word(w0) for w0 in range(MC40.nw)]
    hard40 = sorted(range(MC40.nw), key=lambda w0: (eligs40[w0].bit_count(), w0))
    clq40_idx = E.find_clique(MC40, cone40, hard40[:120], 17, budget=50000)
    clq40_words = [all_w5[wi] for wi in clq40_idx]
    assert len(clq40_words) == 17
    seps40 = []
    for i in range(len(clq40_words)):
        for j in range(i + 1, len(clq40_words)):
            H_pack = build_exact_pair_separator_q12(bases40, clq40_words[i], clq40_words[j], [I3_q12], [3])
            assert H_pack is not None, f"Pair sep failed for H_4_0 ({i},{j})"
            seps40.append([i, j, H_pack])
    print(f"  H_4_0(F3) exact 17-clique: {len(seps40)}/136 pair seps VERIFIED ({time.time()-t0:.1f}s)!", flush=True)

    cert40 = {
        "kind": "h40_f3_allstate_q12_r10",
        "H_id": "H_4_0", "H_order": 4, "H_elements": [list(e) for e in H40["elements_mod_n"]],
        "U_label": "F3", "U_cols_q12": [[list(x) for x in col] for col in U_F3],
        "W_singleton_cuts": [{"word": list(w_c), "wt": wt, "H": pack_herm_q12(H_c)} for w_c, H_c, wt in h40_w_cuts],
        "W_membership_I3": wmem40,
        "clique_words": [list(w) for w in clq40_words],
        "clique_pair_seps": seps40,
    }
    p2 = os.path.join(HERE, "certs", "cert_h40_f3_allstate_q12.json.gz")
    with gzip.open(p2, "wt", encoding="utf-8") as f:
        json.dump(cert40, f, separators=(",", ":"))
    print(f"  Wrote {p2} ({os.path.getsize(p2)} B)", flush=True)

    # ============================================================
    # CERT 3: H_4_2(F_3) Complete All-State 1D Segment + 11-Clique Certificate
    # ============================================================
    print("\n=== 3. Building cert_h42_f3_allstate_q12.json.gz ===", flush=True)
    t0 = time.time()
    H42 = H_by_id["H_4_2"]
    bases42 = build_exact_bases_q12(H42, U_F3)
    elems42 = [tuple(e) for e in H42["elements_mod_n"]]
    def add4(x, y):
        t = tuple((x[i] + y[i]) % 4 for i in range(3))
        return tuple((t[i] - t[0]) % 4 for i in range(3))
    perm42 = [elems42.index(add4(e, tuple(H42["generator"]))) for e in elems42]
    inv42 = [0] * 4
    for j, pj in enumerate(perm42):
        inv42[pj] = j

    H42_seg_seeds = [
        ((0, 0, 0, 2, 1), [
            [(-1, 0, 0, 0), (-1, 1, 0, 0), (0, 1, 0, 0)],
            [(-1, -1, 0, 0), Q12_0, Q12_0],
            [(0, -1, 0, 0), Q12_0, (1, 0, 0, 0)],
        ]),
        ((2, 0, 0, 2, 1), [
            [(1, 0, 0, 0), Q12_0, (0, 1, 0, 0)],
            [Q12_0, Q12_0, (-1, 1, 0, 0)],
            [(0, -1, 0, 0), (-1, -1, 0, 0), (-1, 0, 0, 0)],
        ]),
    ]
    h42_seg_cuts = []
    for w_s, H_s in H42_seg_seeds:
        for t in range(4):
            w_t = w_s
            for _ in range(t):
                w_t = (w_t[0],) + tuple(w_t[1 + inv42[j]] for j in range(4))
            for k in range(3):
                w_img = (w_t[0],) + tuple((w_t[1 + j] + k) % 3 for j in range(4))
                p0 = Q12_2
                p1 = tuple(x // 2 for x in q12_mul(phase_q12(t, 4), phase_q12(k, 3)))
                p2 = tuple(x // 2 for x in q12_mul(phase_q12((2*t) % 4, 4), phase_q12((2*k) % 3, 3)))
                H_img = conj_phase(H_s, p0, p1, p2, den_sq=2)
                assert q12_is_zero(H_img[1][1]) and q12_is_zero(q12_add(H_img[0][0], H_img[2][2]))
                for bi, ai in enumerate(w_img):
                    assert q12_is_psd_2x2(q12_restrict_2x2(H_img, q12_perp_basis_from_basis(bases42[bi], ai)))
                h42_seg_cuts.append((w_img, H_img))
    sumH42 = [[Q12_0]*3 for _ in range(3)]
    for _, H_c in h42_seg_cuts:
        for r in range(3):
            for c in range(3):
                sumH42[r][c] = q12_add(sumH42[r][c], H_c[r][c])
    assert all(q12_is_zero(sumH42[r][c]) for r in range(3) for c in range(3))
    assert exact_rref_rank_q12_herm([H_c for _, H_c in h42_seg_cuts]) == 7

    w_bot42 = (1, 0, 0, 2, 1)
    H_bot42 = [
        [(1, 0, 0, 0), (-1, 1, 0, 0), (0, 1, 0, 0)],
        [(-1, -1, 0, 0), (-2, 0, 0, 0), (-1, 1, 0, 0)],
        [(0, -1, 0, 0), (-1, -1, 0, 0), (1, 0, 0, 0)],
    ]
    w_top42 = (2, 1, 2, 1, 2)
    H_top42 = [
        [Q12_0, Q12_0, (0, 0, 0, -2)],
        [Q12_0, (4, 0, 0, 0), Q12_0],
        [(0, 0, 0, 2), Q12_0, (-3, 0, 0, 0)],
    ]
    for w_ep, H_ep in ((w_bot42, H_bot42), (w_top42, H_top42)):
        for bi, ai in enumerate(w_ep):
            assert q12_is_psd_2x2(q12_restrict_2x2(H_ep, q12_perp_basis_from_basis(bases42[bi], ai)))

    # Build exact boundary duals for H_4_2(F3) at G_0 and G_1!
    bduals42_G0 = {w_c: H_c for w_c, H_c in h42_seg_cuts}
    bduals42_G1 = {w_c: H_c for w_c, H_c in h42_seg_cuts}
    for t in range(4):
        w_t = w_bot42
        for _ in range(t):
            w_t = (w_t[0],) + tuple(w_t[1 + inv42[j]] for j in range(4))
        for k in range(3):
            w_img = (w_t[0],) + tuple((w_t[1 + j] + k) % 3 for j in range(4))
            p0 = Q12_2
            p1 = tuple(x // 2 for x in q12_mul(phase_q12(t, 4), phase_q12(k, 3)))
            p2 = tuple(x // 2 for x in q12_mul(phase_q12((2*t) % 4, 4), phase_q12((2*k) % 3, 3)))
            bduals42_G0[w_img] = conj_phase(H_bot42, p0, p1, p2, den_sq=2)
    # For G_1, add C_4 x C_3 x swap(0<->2) images of H_top42!
    # Check swap(0<->2) on H_4_2(F3): diag(1, i, -1) -> diag(-1, i, 1) ~ diag(1, -i, -1) = D^3!
    # And F3 cols: (1, w^k, w^{2k}) -> (w^{2k}, w^k, 1) = w^{2k}*(1, w^{2k}, w^k) = F3[(3-k)%3]!
    H_top42_sw = [[H_top42[r][c] for c in (2, 1, 0)] for r in (2, 1, 0)]
    w_top42_sw = (0, 2, 1, 2, 1)
    for w_s, H_s in ((w_top42, H_top42), (w_top42_sw, H_top42_sw)):
        for t in range(4):
            w_t = w_s
            for _ in range(t):
                w_t = (w_t[0],) + tuple(w_t[1 + inv42[j]] for j in range(4))
            for k in range(3):
                w_img = (w_t[0],) + tuple((w_t[1 + j] + k) % 3 for j in range(4))
                p0 = Q12_2
                p1 = tuple(x // 2 for x in q12_mul(phase_q12(t, 4), phase_q12(k, 3)))
                p2 = tuple(x // 2 for x in q12_mul(phase_q12((2*t) % 4, 4), phase_q12((2*k) % 3, 3)))
                bduals42_G1[w_img] = conj_phase(H_s, p0, p1, p2, den_sq=2)

    G1_42_q12 = [[(4,0,0,0), Q12_0, Q12_0], [Q12_0, (3,0,0,0), Q12_0], [Q12_0, Q12_0, (4,0,0,0)]]
    wmem42_G0 = build_exact_W_membership_hybrid(bases42, H42, I3_q12, 3, boundary_duals=bduals42_G0)
    print(f"  H_4_2(F3) G_0=I/3 in W_C: {wmem42_G0['n_orbits']} orbits (psd2={wmem42_G0['n_psd2']}, rank1={wmem42_G0['n_rank1']}) VERIFIED!", flush=True)
    wmem42_G1 = build_exact_W_membership_hybrid(bases42, H42, G1_42_q12, 11, boundary_duals=bduals42_G1)
    print(f"  H_4_2(F3) G_1=diag(4,3,4)/11 in W_C: {wmem42_G1['n_orbits']} orbits (psd2={wmem42_G1['n_psd2']}, rank1={wmem42_G1['n_rank1']}) VERIFIED!", flush=True)

    clq42_words = [
        (1, 0, 0, 2, 1), (1, 0, 2, 1, 0), (1, 0, 2, 1, 1), (1, 0, 2, 2, 1),
        (1, 1, 0, 2, 1), (0, 0, 0, 2, 1), (0, 0, 2, 1, 1), (0, 0, 2, 2, 1),
        (0, 0, 1, 0, 1), (0, 1, 2, 1, 2), (2, 0, 2, 0, 2),
    ]
    seps42 = []
    for i in range(len(clq42_words)):
        for j in range(i + 1, len(clq42_words)):
            H_pack = build_exact_pair_separator_q12(bases42, clq42_words[i], clq42_words[j], [I3_q12, G1_42_q12], [3, 11])
            assert H_pack is not None, f"All-state pair sep failed for H_4_2 ({i},{j})"
            seps42.append([i, j, H_pack])
    print(f"  H_4_2(F3) exact ALL-STATE 11-clique: {len(seps42)}/55 pair seps VERIFIED ({time.time()-t0:.1f}s)!", flush=True)

    cert42 = {
        "kind": "h42_f3_allstate_q12_r10",
        "H_id": "H_4_2", "H_order": 4, "H_elements": [list(e) for e in H42["elements_mod_n"]],
        "U_label": "F3", "U_cols_q12": [[list(x) for x in col] for col in U_F3],
        "W_segment_plane_cuts": [{"word": list(w_c), "H": pack_herm_q12(H_c)} for w_c, H_c in h42_seg_cuts],
        "W_lower_cut": {"word": list(w_bot42), "H": pack_herm_q12(H_bot42)},
        "W_upper_cut": {"word": list(w_top42), "H": pack_herm_q12(H_top42)},
        "W_membership_G0": wmem42_G0,
        "W_membership_G1": wmem42_G1,
        "G1_diag_num": [4, 3, 4], "G1_den": 11,
        "allstate_clique_words": [list(w) for w in clq42_words],
        "allstate_clique_pair_seps": seps42,
    }
    p3 = os.path.join(HERE, "certs", "cert_h42_f3_allstate_q12.json.gz")
    with gzip.open(p3, "wt", encoding="utf-8") as f:
        json.dump(cert42, f, separators=(",", ":"))
    print(f"  Wrote {p3} ({os.path.getsize(p3)} B)", flush=True)

    # ============================================================
    # CERT 4: H_6_0(U_Qi_2021) Strictly Non-Maximal-Only Viable Witness!
    # ============================================================
    print("\n=== 4. Building cert_nonmax_only_h60_q12.json.gz ===", flush=True)
    t0 = time.time()
    H60 = H_by_id["H_6_0"]
    bases60 = build_exact_bases_q12(H60, U_Qi_2021)
    G334_q12 = [[(3,0,0,0), Q12_0, Q12_0], [Q12_0, (3,0,0,0), Q12_0], [Q12_0, Q12_0, (4,0,0,0)]]

    H_noI = None; w_noI = None
    for i_ax in (0, 1):
        for k in range(3):
            a_k, b_k, c_k = U_Qi_2021[k]
            aa = q12_mul(a_k, q12_conj(a_k)); bb = q12_mul(b_k, q12_conj(b_k)); cc = q12_mul(c_k, q12_conj(c_k))
            ab = q12_mul(a_k, q12_conj(b_k))
            H_cand = [[Q12_0]*3 for _ in range(3)]
            H_cand[0][1] = q12_neg(ab); H_cand[1][0] = q12_conj(H_cand[0][1])
            H_cand[i_ax][i_ax] = q12_neg(aa if i_ax == 0 else bb); H_cand[2][2] = cc
            tr = q12_add(H_cand[i_ax][i_ax], H_cand[2][2])
            if q12_real_sign(tr[0], tr[2]) < 0:
                w_cand = (i_ax, k, k, k, k, k, k)
                for bi, ai in enumerate(w_cand):
                    assert q12_is_psd_2x2(q12_restrict_2x2(H_cand, q12_perp_basis_from_basis(bases60[bi], ai)))
                H_noI = H_cand; w_noI = w_cand; break
        if H_noI is not None:
            break
    assert H_noI is not None
    print(f"  H_6_0(U_Qi_2021) I_3/3 not in W_C witness: w={w_noI}, Tr={q12_add(H_noI[w_noI[0]][w_noI[0]], H_noI[2][2])[0]} < 0 VERIFIED!", flush=True)

    wmem60 = build_exact_W_membership_hybrid(bases60, H60, G334_q12, 10)
    print(f"  H_6_0(U_Qi_2021) diag(3,3,4)/10 in W_C: {wmem60['n_orbits']} orbits (psd2={wmem60['n_psd2']}, rank1={wmem60['n_rank1']}) VERIFIED!", flush=True)

    np60 = exact_bases_to_numpy(bases60)
    MC60 = PC.build_mc_r8([v for B in np60 for v in B], [[3*i+j for j in range(3)] for i in range(7)], max_exact=20000)
    cone60 = PC.make_cone_safe(MC60, G=np.diag([0.3, 0.3, 0.4]).astype(complex))
    eligs60 = [MC60.elig_word(w0) for w0 in range(MC60.nw)]
    hard60 = sorted(range(MC60.nw), key=lambda w0: (eligs60[w0].bit_count(), w0))
    clq60_idx = E.find_clique(MC60, cone60, hard60[:120], 10, budget=40000)
    clq60_words = [all_w7[wi] for wi in clq60_idx]
    assert len(clq60_words) == 10
    seps60 = []
    for i in range(len(clq60_words)):
        for j in range(i + 1, len(clq60_words)):
            H_pack = build_exact_pair_separator_q12(bases60, clq60_words[i], clq60_words[j], [G334_q12], [10])
            assert H_pack is not None, f"Pair sep failed for H_6_0(U_Qi) ({i},{j})"
            seps60.append([i, j, H_pack])
    print(f"  H_6_0(U_Qi_2021) exact 10-clique at diag(3,3,4)/10: {len(seps60)}/45 pair seps VERIFIED ({time.time()-t0:.1f}s)!", flush=True)

    cert60 = {
        "kind": "nonmax_only_h60_q12_r10",
        "H_id": "H_6_0", "H_order": 6, "H_elements": [list(e) for e in H60["elements_mod_n"]],
        "U_label": "U_Qi_2021_345_d90", "U_cols_q12": [[list(x) for x in col] for col in U_Qi_2021],
        "no_I3_witness": {"word": list(w_noI), "H": pack_herm_q12(H_noI)},
        "G0_diag_num": [3, 3, 4], "G0_den": 10,
        "W_membership_G0": wmem60,
        "clique_words_at_G0": [list(w) for w in clq60_words],
        "clique_pair_seps_at_G0": seps60,
    }
    p4 = os.path.join(HERE, "certs", "cert_nonmax_only_h60_q12.json.gz")
    with gzip.open(p4, "wt", encoding="utf-8") as f:
        json.dump(cert60, f, separators=(",", ":"))
    print(f"  Wrote {p4} ({os.path.getsize(p4)} B)", flush=True)
    print(f"\nALL 4 EXACT CERTIFICATES BUILT SUCCESSFULLY in {time.time()-t_all:.1f}s!", flush=True)


if __name__ == "__main__":
    main()
