#!/usr/bin/env python3
"""Build exact zero-float algebraic certificates for Round 9 `round9/nonmax_lattice/`:

  1. `certs/cert_twisted_controls_r9.json`:
     - Exact rational coordinate-transform identities (Q_G * G = c * I_3, exact
       completeness in tilde coordinates, exact Born probability identity for
       general finite Bob POVMs)
     - Exact 90/243 single-Bob-basis kill witnesses (z_counts = [5,1,1,1,1]) on Z^3
       for BOTH diagonal G = diag(4,3,2)/9 and non-diagonal M_5(1/2) = [[5,2,0],[2,4,0],[0,0,4]]/13,
       plus bonus 137/243 witness (z_counts = [5,1,1,3,3]) at diag(4,3,2)/9.

  2. `certs/cert_gauss2_nonmax_r9.json.gz`:
     - Exact Z[i] / Z^9 / Q(i) certificates for BOTH brand-new `gauss2`
       `W_nonempty_missing_I3` configs discovered in Phase 1:
         * `g2_near5_ext_m10` = [0,1,2,7,13,18,23,24,25,26] (m=10, K=4, nw=463)
         * `g2_near5_ext_m11` = [0,1,2,3,7,13,18,23,24,25,26] (m=11, K=4, nw=731)
       Proving EXACTLY for each:
         (a) `I_3/3 not in W_C(A)` (single-word Z[i] dual H_I with Tr(H_I) < 0),
         (b) `W_C(A) != empty` (explicit exact rational diagonal G_rat in W_C(A) with
             exact rational 2x2 PSD plane decompositions summing identically to G_rat
             on ALL minimal raysets: 463/463 and 731/731!),
         (c) All-state `min(A, G) >= 5 > T(m) = 4` over ALL complex pure/mixed states
             and ALL finite complex Bob POVMs (10-pair exact Z[i] 5-clique!).
     - Exact Z[i] / Z^9 `W_C(A) = empty` certificates (`-sum c_k C_k > 0`) for 2 standout
       `gauss2` configs (`m=5` dense orbit & `m=8` `g2_axis_m8 = [3,4,9,10,11,23,24,25]`).

Single-process builder (uses Clarabel for finding duals/interiors, then rounds &
verifies 100% exact integer / Fraction identities).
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
import scipy.sparse as sp

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
for _p in (str(ROOT / "round5" / "lib8to11"), str(ROOT / "round4" / "lib8to11"), str(ROOT / "search")):
    if _p not in sys.path:
        sys.path.insert(0, _p)

import engine as E  # noqa: E402

ZERO = (0, 0)
DW9 = np.array([1.0, 1.0, 1.0, 2.0, 2.0, 2.0, 2.0, 2.0, 2.0])
SOLVED = ("Solved", "AlmostSolved")


# ==================== EXACT Z[i] / Z^9 ARITHMETIC ====================
# (a, b) represents a + b*i.
# h9 = [h00, h11, h22, x01, y01, x02, y02, x12, y12] represents Hermitian:
#   H = [[h00, x01+i*y01, x02+i*y02], [x01-i*y01, h11, x12+i*y12], [x02-i*y02, x12-i*y12, h22]].

def zi_add(x, y): return (x[0] + y[0], x[1] + y[1])
def zi_sub(x, y): return (x[0] - y[0], x[1] - y[1])
def zi_cj(x): return (x[0], -x[1])
def zi_mul(x, y): return (x[0]*y[0] - x[1]*y[1], x[0]*y[1] + x[1]*y[0])
def zi_n2(x): return x[0]*x[0] + x[1]*x[1]


def vi_dot(u, v):
    return zi_add(zi_add(zi_mul(zi_cj(u[0]), v[0]), zi_mul(zi_cj(u[1]), v[1])), zi_mul(zi_cj(u[2]), v[2]))


def vi_cross(u, v):
    return (
        zi_sub(zi_mul(u[1], v[2]), zi_mul(u[2], v[1])),
        zi_sub(zi_mul(u[2], v[0]), zi_mul(u[0], v[2])),
        zi_sub(zi_mul(u[0], v[1]), zi_mul(u[1], v[0])),
    )


def vi_conj(u):
    return (zi_cj(u[0]), zi_cj(u[1]), zi_cj(u[2]))


def vi_par(u, v):
    return vi_cross(u, v) == (ZERO, ZERO, ZERO)


def vi_gcd_red(v):
    g = 0
    for a, b in v:
        g = math.gcd(g, math.gcd(abs(a), abs(b)))
    if g > 1:
        v = tuple((a // g, b // g) for a, b in v)
    while all((a + b) % 2 == 0 for a, b in v):
        v = tuple(((a + b) // 2, (b - a) // 2) for a, b in v)
    return v


def quad_vec9_zi(u):
    """Exact 9-int q with u^dag H u == sum q[k] * h9[k]."""
    p01 = zi_mul(zi_cj(u[0]), u[1])
    p02 = zi_mul(zi_cj(u[0]), u[2])
    p12 = zi_mul(zi_cj(u[1]), u[2])
    return (
        zi_n2(u[0]), zi_n2(u[1]), zi_n2(u[2]),
        2 * p01[0], -2 * p01[1],
        2 * p02[0], -2 * p02[1],
        2 * p12[0], -2 * p12[1],
    )


def bilin_vecs9_zi(u, v):
    """Exact (qr, qi) with u^dag H v = dot(qr, h9) + i * dot(qi, h9)."""
    d0 = zi_mul(zi_cj(u[0]), v[0])
    d1 = zi_mul(zi_cj(u[1]), v[1])
    d2 = zi_mul(zi_cj(u[2]), v[2])
    a01, b01 = zi_mul(zi_cj(u[0]), v[1]), zi_mul(zi_cj(u[1]), v[0])
    a02, b02 = zi_mul(zi_cj(u[0]), v[2]), zi_mul(zi_cj(u[2]), v[0])
    a12, b12 = zi_mul(zi_cj(u[1]), v[2]), zi_mul(zi_cj(u[2]), v[1])
    qr = (
        d0[0], d1[0], d2[0],
        a01[0] + b01[0], -(a01[1] - b01[1]),
        a02[0] + b02[0], -(a02[1] - b02[1]),
        a12[0] + b12[0], -(a12[1] - b12[1]),
    )
    qi = (
        d0[1], d1[1], d2[1],
        a01[1] + b01[1], a01[0] - b01[0],
        a02[1] + b02[1], a02[0] - b02[0],
        a12[1] + b12[1], a12[0] - b12[0],
    )
    return qr, qi


def dot9(q, h):
    return (q[0]*h[0] + q[1]*h[1] + q[2]*h[2] + q[3]*h[3] + q[4]*h[4]
            + q[5]*h[5] + q[6]*h[6] + q[7]*h[7] + q[8]*h[8])


def psd_plane9_zi(pinfo, h):
    qu, qv, qr, qi = pinfo
    a = dot9(qu, h)
    if a < 0: return False
    b = dot9(qv, h)
    if b < 0: return False
    cr = dot9(qr, h); ci = dot9(qi, h)
    return a * b >= cr * cr + ci * ci


def is_pd_h9_zi(h):
    h00, h11, h22, x01, y01, x02, y02, x12, y12 = h
    if h00 <= 0 or h11 <= 0 or h22 <= 0:
        return False
    n01 = x01*x01 + y01*y01
    if h00*h11 - n01 <= 0:
        return False
    n02 = x02*x02 + y02*y02
    n12 = x12*x12 + y12*y12
    pr = x01*x12 - y01*y12
    pi = x01*y12 + y01*x12
    cross_re = pr*x02 + pi*y02
    det = h00*h11*h22 + 2*cross_re - h00*n12 - h11*n02 - h22*n01
    return det > 0


def np_to_h9_zi(M, scale):
    M = 0.5 * (M + M.conj().T)
    return [
        int(round(M[0, 0].real * scale)),
        int(round(M[1, 1].real * scale)),
        int(round(M[2, 2].real * scale)),
        int(round(M[0, 1].real * scale)),
        int(round(M[0, 1].imag * scale)),
        int(round(M[0, 2].real * scale)),
        int(round(M[0, 2].imag * scale)),
        int(round(M[1, 2].real * scale)),
        int(round(M[1, 2].imag * scale)),
    ]


def h9_to_np_zi(h):
    h0, h1, h2, x01, y01, x02, y02, x12, y12 = h
    return np.array([
        [h0, x01 + 1j*y01, x02 + 1j*y02],
        [x01 - 1j*y01, h1, x12 + 1j*y12],
        [x02 - 1j*y02, x12 - 1j*y12, h2],
    ], dtype=complex)


def gcd_h9(h):
    g = 0
    for x in h:
        g = math.gcd(g, abs(x))
    return [x // g for x in h] if g > 1 else h


def repair_h9_planes_zi(hv, pidxs, planes_q):
    def ok(d):
        ht = [hv[0] + d, hv[1] + d, hv[2] + d] + hv[3:]
        return all(psd_plane9_zi(planes_q[p], ht) for p in pidxs)
    if ok(0):
        return hv
    hi = 1
    while not ok(hi):
        hi *= 2
        if hi > 10**13: return None
    lo = hi // 2
    while lo < hi:
        mid = (lo + hi) // 2
        if ok(mid): hi = mid
        else: lo = mid + 1
    return [hv[0] + lo, hv[1] + lo, hv[2] + lo] + hv[3:]


def repair_h9_gens_zi(hv, glist, lines_q, planes_q, nl):
    ls = [g for g in glist if g < nl]
    ps = [g - nl for g in glist if g >= nl]
    d_min = 0
    for li in ls:
        q = lines_q[li]; val = dot9(q, hv)
        if val < 0:
            n2 = q[0] + q[1] + q[2]
            need = (-val + n2 - 1) // n2
            if need > d_min: d_min = need
    def ok(d):
        ht = [hv[0] + d, hv[1] + d, hv[2] + d] + hv[3:]
        return all(dot9(lines_q[li], ht) >= 0 for li in ls) and all(psd_plane9_zi(planes_q[pi], ht) for pi in ps)
    if ok(d_min):
        return [hv[0] + d_min, hv[1] + d_min, hv[2] + d_min] + hv[3:]
    step = 1
    while not ok(d_min + step):
        step *= 2
        if step > 10**14: return None
    lo = d_min + step // 2; hi = d_min + step
    while lo < hi:
        mid = (lo + hi) // 2
        if ok(mid): hi = mid
        else: lo = mid + 1
    return [hv[0] + lo, hv[1] + lo, hv[2] + lo] + hv[3:]


def build_exact_gauss2_lib():
    """Construct exact Z[i] gauss2 library matching search/library_sweep.py order."""
    rs_f, bs_f = E.load_lib("gauss2")
    vals = [(0, 0), (1, 0), (-1, 0), (0, 1), (0, -1), (1, 1), (1, -1), (-1, 1), (-1, -1)]
    rays_z = []
    for v in itertools.product(vals, repeat=3):
        if v == (ZERO, ZERO, ZERO):
            continue
        if not any(vi_par(v, r) for r in rays_z):
            rays_z.append(vi_gcd_red(v))
    assert len(rays_z) == len(rs_f) == 151
    # Verify exact match with library_sweep order!
    def z2np(v):
        a = np.array([complex(x[0], x[1]) for x in v], dtype=complex)
        return a / np.linalg.norm(a)
    for i, (rz, rf) in enumerate(zip(rays_z, rs_f)):
        assert abs(np.vdot(z2np(rz), E.normalize(rf))) > 1.0 - 1e-12, f"ray {i} mismatch"
    bases_z = [
        (i, j, k)
        for i in range(151)
        for j in range(i + 1, 151) if vi_dot(rays_z[i], rays_z[j]) == ZERO
        for k in range(j + 1, 151) if vi_dot(rays_z[i], rays_z[k]) == ZERO and vi_dot(rays_z[j], rays_z[k]) == ZERO
    ]
    assert bases_z == [tuple(b) for b in bs_f] and len(bases_z) == 75
    return rays_z, bases_z


def build_cert_twisted_controls():
    """Part 1: Exact Z / Q twisted coordinate transform + 90/243 & 137/243 witnesses."""
    def comp_q(v0, v1, Q):
        qv0 = [sum(Q[i][j]*v0[j] for j in range(3)) for i in range(3)]
        qv1 = [sum(Q[i][j]*v1[j] for j in range(3)) for i in range(3)]
        v2 = (qv0[1]*qv1[2]-qv0[2]*qv1[1], qv0[2]*qv1[0]-qv0[0]*qv1[2], qv0[0]*qv1[1]-qv0[1]*qv1[0])
        g = math.gcd(abs(v2[0]), math.gcd(abs(v2[1]), abs(v2[2])))
        return [list(v0), list(v1), [x // g for x in v2]]

    Q_A = [[3, 0, 0], [0, 4, 0], [0, 0, 6]]
    Q_B = [[4, -2, 0], [-2, 5, 0], [0, 0, 4]]

    # Also include an explicit rational 4-outcome Bob POVM F_tilde (tet0 with weights 3/4 -> sum = I_3)
    # verifying exact coordinate-transform identity on non-projective POVMs too!
    povm_tilde = {
        "rays": [[1, 1, 1], [1, 1, -1], [1, -1, 1], [1, -1, -1]],
        "weights_num": [1, 1, 1, 1], "weights_den": 4,  # sum (1/4) v v^T = I_3!
    }

    cert = {
        "kind": "twisted_coordinate_and_90_witnesses_r9",
        "witnesses": [
            {
                "name": "diag_4_3_2_z51111_90",
                "G_num": [[4, 0, 0], [0, 3, 0], [0, 0, 2]], "G_den": 9, "Q_G": Q_A,
                "bob_star": [[1, 0, 1], [0, 1, 0], [1, 0, -1]],
                "alice_tilde": [
                    [[2, 0, 1], [0, 1, 0], [1, 0, -1]],
                    comp_q((1, 0, 2), (4, 1, -1), Q_A),
                    comp_q((1, 0, -2), (4, 1, 1), Q_A),
                    comp_q((1, 1, 1), (2, -3, 1), Q_A),
                    comp_q((1, 2, 1), (4, -3, 2), Q_A),
                ],
                "expected_z_counts": [5, 1, 1, 1, 1], "expected_killed": 90,
            },
            {
                "name": "nondiag_M5_12_z51111_90",
                "G_num": [[5, 2, 0], [2, 4, 0], [0, 0, 4]], "G_den": 13, "Q_G": Q_B,
                "bob_star": [[1, 0, 0], [0, 1, 0], [0, 0, 1]],
                "alice_tilde": [
                    [[5, 2, 0], [0, 1, 0], [0, 0, 1]],
                    comp_q((1, 0, 1), (1, 4, 1), Q_B),
                    comp_q((1, 0, -1), (1, 4, -1), Q_B),
                    comp_q((1, 1, 0), (3, -2, 1), Q_B),
                    comp_q((1, -1, 0), (7, 6, 1), Q_B),
                ],
                "expected_z_counts": [5, 1, 1, 1, 1], "expected_killed": 90,
            },
            {
                "name": "diag_4_3_2_z51133_137_bonus",
                "G_num": [[4, 0, 0], [0, 3, 0], [0, 0, 2]], "G_den": 9, "Q_G": Q_A,
                "bob_star": [[1, 0, 1], [0, 1, 0], [1, 0, -1]],
                "alice_tilde": [
                    [[2, 0, 1], [0, 1, 0], [1, 0, -1]],
                    comp_q((1, 0, 2), (4, 1, -1), Q_A),
                    comp_q((1, 0, -2), (4, 1, 1), Q_A),
                    comp_q((1, 1, 1), (2, 0, -1), Q_A),
                    comp_q((1, 2, 1), (2, 0, -1), Q_A),
                ],
                "expected_z_counts": [5, 1, 1, 3, 3], "expected_killed": 137,
            },
        ],
        "povm_transform_test": povm_tilde,
    }
    op = HERE / "certs" / "cert_twisted_controls_r9.json"
    op.write_text(json.dumps(cert, indent=2) + "\n", encoding="utf-8")
    print(f"WROTE {op.name}: {op.stat().st_size:,} B", flush=True)
    return cert


def build_exact_plane_decomp_zi(G_num, G_den, ray_vecs_z, plane_uv_z, rset_ridxs):
    """Find an EXACT rational/integer decomposition:
       den * (G_num / G_den) == sum_{ri in rset_ridxs} (a*u u^dag + b*v v^dag + (cr+i*ci)*u v^dag + (cr-i*ci)*v u^dag)
    where each 2x2 Hermitian matrix [[a, cr+i*ci], [cr-i*ci, b]] is strictly PSD (a>=0, b>=0, ab >= cr^2+ci^2)!
    Returns list of [ri, a_num, b_num, cr_num, ci_num, common_den] (all pure ints, common_den > 0).
    """
    G_f = np.array(G_num, dtype=float) / float(G_den)
    g9 = np.array([G_f[0,0], G_f[1,1], G_f[2,2], G_f[0,1], 0.0, G_f[0,2], 0.0, G_f[1,2], 0.0], dtype=float)
    # Exact integer 9x4 basis matrix for each plane ri: B_ri * [a, b, cr, ci]^T -> hvec9 of T_ri
    # Using unnormalized Z[i] plane basis (u, v)!
    # Check: u u^dag has hvec9 = [|u0|^2, |u1|^2, |u2|^2, Re(u0 u1*), Im(u0 u1*), ...]
    def z2c(v): return np.array([complex(x[0], x[1]) for x in v], dtype=complex)

    def plane_cols_exact(u, v):
        # Exact integer 9-vectors for:
        #   col0: u u^dag
        #   col1: v v^dag
        #   col2: u v^dag + v u^dag
        #   col3: i*(u v^dag - v u^dag)
        def mat_to_z9(M):
            return [M[0][0][0], M[1][1][0], M[2][2][0],
                    M[0][1][0], M[0][1][1], M[0][2][0], M[0][2][1], M[1][2][0], M[1][2][1]]
        def outer(a, b):
            return [[zi_mul(a[i], zi_cj(b[j])) for j in range(3)] for i in range(3)]
        uu = outer(u, u); vv = outer(v, v); uv = outer(u, v); vu = outer(v, u)
        sym = [[zi_add(uv[i][j], vu[i][j]) for j in range(3)] for i in range(3)]
        skew = [[zi_mul((0, 1), zi_sub(uv[i][j], vu[i][j])) for j in range(3)] for i in range(3)]
        return [mat_to_z9(uu), mat_to_z9(vv), mat_to_z9(sym), mat_to_z9(skew)]

    n_p = len(rset_ridxs)
    A_int_cols = []  # list of 9-int columns (4*n_p columns)
    for ri in rset_ridxs:
        u, v = plane_uv_z[ri]
        A_int_cols.extend(plane_cols_exact(u, v))
    A_f = np.column_stack([np.array(c, dtype=float) for c in A_int_cols])  # 9 x (4*n_p)

    # Solve Clarabel SOCP: maximize t (minimum eigenvalue of all 2x2 blocks, normalized by |u|^2+|v|^2)
    # Variables: [t, x_0..x_{4*n_p-1}] where for each block k: a = x0, b = x1, cr = x2, ci = x3
    # PSD2 constraint [[a - t, cr+i*ci], [cr-i*ci, b - t]] >= 0 <=>
    #   SOC_4: (a + b - 2t, a - b, 2*cr, 2*ci) in Q_4!
    nvar = 1 + 4 * n_p
    rows, cols, vals, rhs = [], [], [], []
    # 9 equality constraints: A_f x = g9
    for i in range(9):
        for j in range(4 * n_p):
            if A_f[i, j] != 0.0:
                rows.append(i); cols.append(1 + j); vals.append(A_f[i, j])
        rhs.append(g9[i])
    r = 9
    cones = [clarabel.ZeroConeT(9)]
    # Cap t <= 1.0 so objective is bounded!
    rows.append(r); cols.append(0); vals.append(1.0); rhs.append(1.0); r += 1
    cones.append(clarabel.NonnegativeConeT(1))
    # For each block k: s = b - A_sub x in Q_4 => -A_sub x in Q_4
    for k in range(n_p):
        c0 = 1 + 4 * k
        # row r+0: -(a + b - 2t) + s0 = 0 => -a - b + 2t + s0 = 0
        rows.extend([r, r, r]); cols.extend([c0, c0 + 1, 0]); vals.extend([-1.0, -1.0, 2.0]); rhs.append(0.0)
        # row r+1: -(a - b) + s1 = 0
        rows.extend([r+1, r+1]); cols.extend([c0, c0 + 1]); vals.extend([-1.0, 1.0]); rhs.append(0.0)
        # row r+2: -2*cr + s2 = 0
        rows.append(r+2); cols.append(c0 + 2); vals.append(-2.0); rhs.append(0.0)
        # row r+3: -2*ci + s3 = 0
        rows.append(r+3); cols.append(c0 + 3); vals.append(-2.0); rhs.append(0.0)
        r += 4
        cones.append(clarabel.SecondOrderConeT(4))
    P = sp.csc_matrix((nvar, nvar))
    q_obj = np.zeros(nvar); q_obj[0] = -1.0
    A_sp = sp.csc_matrix((vals, (rows, cols)), shape=(r, nvar))
    st = clarabel.DefaultSettings(); st.verbose = False; st.max_iter = 200
    st.tol_gap_abs = 1e-11; st.tol_gap_rel = 1e-11; st.tol_feas = 1e-11
    sol = clarabel.DefaultSolver(P, q_obj, A_sp, np.array(rhs), cones, st).solve()
    assert str(sol.status).split(".")[-1] in SOLVED, f"SOCP interior fail: {sol.status}"
    x_f = np.array(sol.x[1:], dtype=float)
    t_val = float(sol.x[0])

    # Select pivot columns for exact Q projection (preferring columns from blocks with largest min_eig!)
    blk_slack = []
    for k in range(n_p):
        a, b, cr, ci = x_f[4*k: 4*k+4]
        me = 0.5 * ((a + b) - math.sqrt((a - b)**2 + 4*(cr*cr + ci*ci)))
        blk_slack.append((me, k))
    blk_slack.sort(reverse=True)
    # Order columns by block slack descending, pick independent basis of row space of A_int!
    col_order = [4*k + j for _, k in blk_slack for j in range(4)]
    piv_cols = []
    M_cur = []
    for c_idx in col_order:
        cand = np.array(A_int_cols[c_idx], dtype=float)
        if not M_cur:
            if np.linalg.norm(cand) > 1e-12:
                piv_cols.append(c_idx); M_cur.append(cand)
        else:
            mat = np.column_stack(M_cur + [cand])
            if np.linalg.matrix_rank(mat) > len(M_cur):
                piv_cols.append(c_idx); M_cur.append(cand)
        if len(piv_cols) == 9:
            break
    # Exact rational row-basis solver!
    r_rank = len(piv_cols)
    # Pick r_rank independent rows of A_sub
    A_sub_f = np.column_stack([np.array(A_int_cols[c], dtype=float) for c in piv_cols])
    piv_rows = []
    R_cur = []
    for i in range(9):
        rv_i = A_sub_f[i, :]
        if not R_cur:
            if np.linalg.norm(rv_i) > 1e-12:
                piv_rows.append(i); R_cur.append(rv_i)
        else:
            if np.linalg.matrix_rank(np.vstack(R_cur + [rv_i])) > len(R_cur):
                piv_rows.append(i); R_cur.append(rv_i)
        if len(piv_rows) == r_rank:
            break

    def solve_q_linear(mat_q, rhs_q):
        n = len(rhs_q)
        M = [list(mat_q[i]) + [rhs_q[i]] for i in range(n)]
        for col in range(n):
            piv = next(r for r in range(col, n) if M[r][col] != 0)
            M[col], M[piv] = M[piv], M[col]
            pv = M[col][col]
            for j in range(col, n + 1): M[col][j] /= pv
            for r in range(n):
                if r != col and M[r][col] != 0:
                    fac = M[r][col]
                    for j in range(col, n + 1): M[r][j] -= fac * M[col][j]
        return [M[i][n] for i in range(n)]

    mat_q = [[Fraction(A_int_cols[c][i]) for c in piv_cols] for i in piv_rows]
    g9_q = [Fraction(G_num[0][0], G_den), Fraction(G_num[1][1], G_den), Fraction(G_num[2][2], G_den),
            Fraction(G_num[0][1], G_den), Fraction(0), Fraction(G_num[0][2], G_den), Fraction(0),
            Fraction(G_num[1][2], G_den), Fraction(0)]
    piv_set = set(piv_cols)

    for scale in (1000, 10000, 100000, 1000000, 10000000):
        x_q = [Fraction(int(round(x_f[j] * scale)), scale) if j not in piv_set else Fraction(0) for j in range(4 * n_p)]
        # Residual rhs for pivot rows
        rem = [g9_q[i] - sum(Fraction(A_int_cols[j][i]) * x_q[j] for j in range(4 * n_p) if j not in piv_set) for i in piv_rows]
        sol_piv = solve_q_linear(mat_q, rem)
        for c_idx, val in zip(piv_cols, sol_piv):
            x_q[c_idx] = val
        # Verify ALL 9 rows exact!
        ok_eq = all(sum(Fraction(A_int_cols[j][i]) * x_q[j] for j in range(4 * n_p)) == g9_q[i] for i in range(9))
        if not ok_eq:
            continue
        # Verify ALL n_p 2x2 blocks exact PSD!
        ok_psd = True
        for k in range(n_p):
            a, b, cr, ci = x_q[4*k: 4*k+4]
            if a < 0 or b < 0 or a * b < cr * cr + ci * ci:
                ok_psd = False; break
        if ok_psd:
            # Clear common denominator!
            cd = 1
            for qv in x_q:
                cd = cd * qv.denominator // math.gcd(cd, qv.denominator)
            blocks = []
            for k, ri in enumerate(rset_ridxs):
                a, b, cr, ci = [int(qv * cd) for qv in x_q[4*k: 4*k+4]]
                if a == 0 and b == 0 and cr == 0 and ci == 0:
                    continue
                assert a >= 0 and b >= 0 and a * b >= cr * cr + ci * ci
                blocks.append([ri, a, b, cr, ci])
            return cd, blocks
    raise RuntimeError(f"Failed exact Q plane decomp (t_val={t_val})")


def cert_gauss2_nonmax_config(rays_z, bases_z, idx, label, G_num, G_den):
    """Build complete exact Z[i] certificate for a gauss2 W_nonempty_missing_I3 config:
      (a) Exact single-word Z[i] cut H_I with Tr(H_I) < 0 proving I_3/3 not in W_C(A)
      (b) Exact rational diagonal G_rat in W_C(A) proved on ALL minimal raysets!
      (c) Exact all-state 5-clique over Z[i] proving min(A, G) >= 5 > 4!
    """
    t0 = time.time()
    sgr = [bases_z[b] for b in idx]
    used = sorted({x for s in sgr for x in s})
    g2l = {x: i for i, x in enumerate(used)}
    lrays = [rays_z[x] for x in used]
    sr = [tuple(g2l[x] for x in s) for s in sgr]
    nr = len(lrays); m = len(idx)

    # Exact plane basis (u, v) for every local ray ri: other two rays of a basis containing ri!
    plane_uv = [None] * nr
    planes_q = [None] * nr
    for s in sr:
        for o in range(3):
            ri = s[o]
            if plane_uv[ri] is None:
                u, v = lrays[s[(o + 1) % 3]], lrays[s[(o + 2) % 3]]
                assert vi_dot(lrays[ri], u) == ZERO and vi_dot(lrays[ri], v) == ZERO and vi_dot(u, v) == ZERO
                plane_uv[ri] = (u, v)
                qr, qi = bilin_vecs9_zi(u, v)
                planes_q[ri] = (quad_vec9_zi(u), quad_vec9_zi(v), qr, qi)

    # Exact special lines
    lines_z = []; lines_q = []; lines_inc = []
    for i in range(nr):
        for j in range(i + 1, nr):
            u = vi_gcd_red(vi_conj(vi_cross(lrays[i], lrays[j])))
            if not any(vi_par(u, p) for p in lines_z):
                lines_z.append(u); lines_q.append(quad_vec9_zi(u))
                bm = 0
                for k in range(nr):
                    if vi_dot(lrays[k], u) == ZERO: bm |= 1 << k
                lines_inc.append(bm)
    nl = len(lines_z)

    def z2np(v):
        a = np.array([complex(x[0], x[1]) for x in v], dtype=complex)
        return a / np.linalg.norm(a)
    r_np = [z2np(r) for r in lrays]
    l_np = [z2np(u) for u in lines_z]
    masks, tot = E.compute_minimal_rayset_masks(sr, max_total=10000)
    assert masks is not None
    MC = E.MinConfig(r_np, sr, rset_masks=masks, is_complete=True, tol=1e-9)
    assert MC.nl == nl and MC.nr == nr

    # (a) Exact H_I proving I_3/3 not in W_C(A)
    co_I = E.FastCone(MC, G=np.eye(3, dtype=complex), tol=1e-9, force_complex=True)
    h_I_cert = None
    for wi in range(MC.nw):
        if not co_I.in_K(MC.rset_masks[wi]):
            okf, Hf = co_I.dual_separator(MC.rset_masks[wi] << nl)
            if not okf and Hf is not None:
                mx = float(np.max(np.abs(Hf)))
                ridxs = [r for r in range(nr) if (MC.rset_masks[wi] >> r) & 1]
                for sc in (4, 16, 64, 256, 1024):
                    hv = repair_h9_planes_zi(np_to_h9_zi(Hf / mx, sc), ridxs, planes_q)
                    if hv is not None:
                        hv = gcd_h9(hv)
                        if hv[0] + hv[1] + hv[2] < 0:
                            h_I_cert = {"word": list(MC.rep_word(wi)), "ridxs": ridxs, "h9": hv}
                            break
            if h_I_cert is not None:
                break
    assert h_I_cert is not None, f"{label}: failed to certify I_3/3 not in W"
    print(f"  [{label}] (a) Exact I_3/3 not in W OK: Tr(H_I)={sum(h_I_cert['h9'][:3])} < 0, word={h_I_cert['word']}", flush=True)

    # (b) Exact rational G_rat in W_C(A) on ALL minimal raysets!
    G_f = np.array(G_num, dtype=float) / float(G_den)
    assert E.check_in_W(MC, G_f, tol=1e-9)[0], f"{label}: G_rat not in W!"
    decomps = []
    for wi in range(MC.nw):
        ridxs = [r for r in range(nr) if (MC.rset_masks[wi] >> r) & 1]
        cd, blks = build_exact_plane_decomp_zi(G_num, G_den, lrays, plane_uv, ridxs)
        decomps.append([ridxs, cd, blks])
    print(f"  [{label}] (b) Exact G_rat={G_num}/{G_den} in W_C OK on ALL {len(decomps)}/{MC.nw} minimal raysets!", flush=True)

    # (c) Exact all-state 5-clique over Z[i] proving min(A, G) >= 5 > 4!
    # Harvest exact Z[i] word cuts separating outside W
    cuts = []
    seen_cut = set()
    rng = np.random.default_rng(2026 + m)
    dirs = []
    for i in range(3):
        D = np.zeros((3, 3), complex); D[i, i] = 1.0; D -= np.eye(3) / 3.0
        dirs.extend([D, -D])
    for i, j in ((0, 1), (0, 2), (1, 2)):
        for ph in (1.0, 1j, 1.0 + 1j, 1.0 - 1j):
            D = np.zeros((3, 3), complex); D[i, j] = ph; D[j, i] = ph.conjugate()
            dirs.extend([D, -D])
    for _ in range(40):
        A = rng.normal(size=(3, 3)) + 1j * rng.normal(size=(3, 3))
        D = 0.5 * (A + A.conj().T); D -= np.trace(D).real * np.eye(3) / 3.0
        dirs.append(D / np.linalg.norm(D, "fro"))
    act = None
    for D in dirs:
        wr = E.solve_W_active(MC, objective_D=D, init_words=act, max_rounds=35, batch_add=16, tol=1e-9, force_complex=True)
        if wr["feasible"] is not True: continue
        act = wr["active"]
        Gv = 0.5 * (wr["G"] + wr["G"].conj().T); Gv /= np.trace(Gv).real
        for eps in (0.01, 0.04, 0.12):
            Go = 0.5 * (Gv + eps * D + (Gv + eps * D).conj().T)
            if np.linalg.eigvalsh(Go)[0] <= 1e-4: continue
            Go /= np.trace(Go).real
            co_o = E.FastCone(MC, G=Go, tol=1e-9, force_complex=True)
            gv = E.hvec9(Go)
            for wi in act:
                if not co_o.in_K(MC.rset_masks[wi]):
                    okf, Hf = co_o.dual_separator(MC.rset_masks[wi] << nl)
                    if not okf and Hf is not None:
                        mx = float(np.max(np.abs(Hf)))
                        if mx < 1e-9: continue
                        ridxs = [r for r in range(nr) if (MC.rset_masks[wi] >> r) & 1]
                        for sc in (4, 16, 64, 256):
                            hv = repair_h9_planes_zi(np_to_h9_zi(Hf / mx, sc), ridxs, planes_q)
                            if hv is not None:
                                hv = gcd_h9(hv)
                                nh = max(abs(x) for x in hv)
                                if tuple(hv) not in seen_cut and float(np.sum(DW9 * np.array(hv, float) * gv)) < -1e-5 * nh:
                                    seen_cut.add(tuple(hv)); cuts.append((list(MC.rep_word(wi)), ridxs, hv))
                                    break
            if len(cuts) >= 500: break
        if len(cuts) >= 500: break
    # Also include h_I_cert as cut #0!
    if tuple(h_I_cert["h9"]) not in seen_cut:
        cuts.insert(0, (h_I_cert["word"], h_I_cert["ridxs"], h_I_cert["h9"]))

    # Find an all-state 5-clique in W_poly (searching up to 140 smallest-elig words)!
    Lvec = [E.hvec9(np.outer(u, u.conj())) for u in l_np]
    Pmat = [E.block_matrix9(E.plane_basis_c(r)) for r in r_np]
    cut_h9 = [c[2] for c in cuts]
    cut_norms = [max(float(np.max(np.abs(h))), 1.0) for h in cut_h9]
    cut_r9_norm = np.array([np.array(h, float) / nrm for h, nrm in zip(cut_h9, cut_norms)], dtype=float)

    def cone_meets_poly(glist):
        d = 9; sd = 4
        ls = [g for g in glist if g < nl]; ps = [g - nl for g in glist if g >= nl]
        nL = len(ls); nP = len(ps); nc = len(cut_r9_norm)
        nvar = d + nL + sd * nP
        rows, cols, vals, b = [], [], [], []
        rows.extend([0, 0, 0]); cols.extend([0, 1, 2]); vals.extend([1.0, 1.0, 1.0]); b.append(1.0)
        r = 1; off_L = d; off_P = d + nL
        for qi, li in enumerate(ls):
            lv = Lvec[li]
            for i in range(d):
                if lv[i] != 0.0: rows.append(r + i); cols.append(off_L + qi); vals.append(lv[i])
        for qi, pi in enumerate(ps):
            Bm = Pmat[pi]; c0 = off_P + sd * qi
            for i in range(d):
                for j in range(sd):
                    if Bm[i, j] != 0.0: rows.append(r + i); cols.append(c0 + j); vals.append(Bm[i, j])
        for i in range(d): rows.append(r + i); cols.append(i); vals.append(-1.0); b.append(0.0)
        r += d; cones = [clarabel.ZeroConeT(r)]; row_c = r
        Wmat = -(cut_r9_norm * DW9[None, :])
        rr, cc = np.nonzero(Wmat)
        rows.extend((r + rr).tolist()); cols.extend(cc.tolist()); vals.extend(Wmat[rr, cc].tolist())
        b.extend([0.0] * nc); r += nc; cones.append(clarabel.NonnegativeConeT(nc))
        if nL:
            rows.extend(range(r, r + nL)); cols.extend(range(off_L, off_L + nL)); vals.extend([-1.0] * nL)
            b.extend([0.0] * nL); r += nL; cones.append(clarabel.NonnegativeConeT(nL))
        for qi in range(nP):
            c0 = off_P + sd * qi
            for j in range(sd): rows.append(r + j); cols.append(c0 + j); vals.append(-1.0); b.append(0.0)
            r += sd; cones.append(clarabel.SecondOrderConeT(sd))
        st = clarabel.DefaultSettings(); st.verbose = False; st.max_iter = 160
        st.tol_gap_abs = 1e-9; st.tol_gap_rel = 1e-9; st.tol_feas = 1e-9
        sol = clarabel.DefaultSolver(sp.csc_matrix((nvar, nvar)), np.zeros(nvar),
                                     sp.csc_matrix((vals, (rows, cols)), shape=(r, nvar)), np.array(b), cones, st).solve()
        status = str(sol.status).split(".")[-1]
        if "PrimalInfeasible" in status:
            z = np.array(sol.z, dtype=float)
            hr = z[1: 1 + d] / DW9
            lam = np.maximum(z[row_c: row_c + nc], 0.0)
            if z[0] > 0: hr = -hr
            return False, None, (hr, lam)
        if status in SOLVED:
            return True, E.hmat9(np.array(sol.x[:d])), None
        return True, None, None

    def tighten_cut_at(Gf):
        nonlocal cut_r9_norm
        if Gf is None or len(cuts) >= 1200:
            return 0
        Gf = 0.5 * (Gf + Gf.conj().T)
        tr = float(np.trace(Gf).real)
        if tr <= 1e-6 or float(np.linalg.eigvalsh(Gf)[0]) < -1e-6:
            return 0
        Gf = Gf / tr
        co_t = E.FastCone(MC, G=Gf, tol=1e-9, force_complex=True)
        gv = E.hvec9(Gf)
        added = 0
        for wi in range(MC.nw):
            if not co_t.in_K(MC.rset_masks[wi]):
                okf, Hf = co_t.dual_separator(MC.rset_masks[wi] << nl)
                if not okf and Hf is not None:
                    mx = float(np.max(np.abs(Hf)))
                    if mx < 1e-9: continue
                    ridxs = [r for r in range(nr) if (MC.rset_masks[wi] >> r) & 1]
                    for sc in (8, 32, 128, 512, 2048, 8192):
                        hv = repair_h9_planes_zi(np_to_h9_zi(Hf / mx, sc), ridxs, planes_q)
                        if hv is not None:
                            hv = gcd_h9(hv)
                            nh = max(abs(x) for x in hv)
                            if tuple(hv) not in seen_cut and float(np.sum(DW9 * np.array(hv, float) * gv)) < -1e-6 * nh:
                                seen_cut.add(tuple(hv)); cuts.append((list(MC.rep_word(wi)), ridxs, hv))
                                cut_h9.append(hv)
                                nrm = max(float(np.max(np.abs(hv))), 1.0)
                                cut_norms.append(nrm)
                                cut_r9_norm = np.vstack([cut_r9_norm, np.array(hv, float) / nrm])
                                added += 1; break
                if added >= 4: break
        return added

    def round_sub_dual(sub_ws, gl, dual):
        hr, lam = dual
        H_f = E.hmat9(hr)
        nz = [(ci, float(lam[ci]) / cut_norms[ci]) for ci in range(len(lam)) if lam[ci] > 1e-11]
        Mf = -H_f
        for ci, lv in nz: Mf = Mf - lv * h9_to_np_zi(cut_h9[ci])
        lmin = float(np.linalg.eigvalsh(0.5 * (Mf + Mf.conj().T))[0])
        assert lmin > 1e-9
        Hn = H_f / lmin; nzn = [(ci, lv / lmin) for ci, lv in nz]
        for sc in (64, 256, 1024, 4096, 16384, 65536, 262144, 1048576, 4194304, 16777216, 67108864):
            hi = repair_h9_gens_zi(np_to_h9_zi(Hn, sc), gl, lines_q, planes_q, nl)
            if hi is None: continue
            M = [-x for x in hi]; comb = []
            for ci, lv in nzn:
                wt = int(round(lv * sc))
                if wt > 0:
                    comb.append([ci, wt])
                    for k in range(9): M[k] -= wt * cut_h9[ci][k]
            if is_pd_h9_zi(M):
                g = 0
                for x in hi: g = math.gcd(g, abs(x))
                for _, wt in comb: g = math.gcd(g, wt)
                if g > 1:
                    hi = [x // g for x in hi]; comb = [[ci, wt // g] for ci, wt in comb]
                return (list(sub_ws), hi, comb)
        raise RuntimeError(f"{label}: failed to round subset dual {sub_ws}")

    # Build word generator masks (in local exact nl+nr indexing!)
    gen_inc_loc = list(lines_inc) + [1 << r for r in range(nr)]
    w_gmask = []
    for wi in range(MC.nw):
        rm = MC.rset_masks[wi]; gm = 0
        for g, inc in enumerate(gen_inc_loc):
            if inc & rm: gm |= 1 << g
        w_gmask.append(gm)
    cand_w = sorted(range(MC.nw), key=lambda wi: w_gmask[wi].bit_count())[:min(140, MC.nw)]
    infeas_cache = {}
    def subset_dual(ws, tighten=False):
        key = tuple(sorted(ws))
        if key in infeas_cache and (infeas_cache[key][0] or not tighten):
            return infeas_cache[key]
        em = (1 << (nl + nr)) - 1
        for w in key: em &= w_gmask[w]
        gl = [g for g in range(nl + nr) if (em >> g) & 1]
        for _ in range(10 if tighten else 1):
            feas, gw, dual = cone_meets_poly(gl)
            if not feas:
                infeas_cache[key] = (True, gl, dual)
                return infeas_cache[key]
            if not tighten or tighten_cut_at(gw) == 0:
                break
        infeas_cache[key] = (False, gl, None)
        return infeas_cache[key]

    # Try 5-clique first (fast!), else build exact minimal hypergraph 4-coloring UNSAT on <= 16 words!
    clique = None
    def dfs_cl(cur, pool):
        nonlocal clique
        if clique is not None: return
        if len(cur) == 5:
            clique = list(cur); return
        need = 5 - len(cur)
        for idx_p, w in enumerate(pool):
            if len(pool) - idx_p < need: break
            if all(subset_dual((c, w))[0] for c in cur):
                nxt = [u for u in pool[idx_p + 1:] if subset_dual((w, u))[0]]
                dfs_cl(cur + [w], nxt)
                if clique is not None: return
    dfs_cl([], cand_w[:80])

    if clique is not None:
        S_ws = clique
        incompat_raw = [(a, b) for a in range(5) for b in range(a + 1, 5)]
        proof_mode = "5-clique"
    else:
        # Use RK.refute_kpart at G_rat to grab a tight 4-partition core S_ws, then tighten W_poly actively!
        import run_e57_kpart as RK
        co_gr = E.FastCone(MC, G=G_f * 3.0, tol=1e-9, force_complex=True)
        oe_gr = sorted(range(MC.nw), key=lambda i: MC.elig_word(i).bit_count())
        hp_gr = list(dict.fromkeys(oe_gr[:60] + oe_gr[60:min(MC.nw, 730):max(1, min(MC.nw, 730)//60)]))[:110]
        ok_rk, S_ws, _ = RK.refute_kpart(MC, co_gr, K=4, seed_wis=hp_gr[:7], max_steps=60, node_cap=40000, time_cap=15.0)
        assert ok_rk
        S_ws = list(S_ws)

        def check_4part(sws):
            n = len(sws)
            incomp = set()
            for i in range(n):
                for j in range(i + 1, n):
                    if subset_dual((sws[i], sws[j]), tighten=True)[0]:
                        incomp.add((i, j))
            parts = [[] for _ in range(4)]
            def bt(idx):
                if idx == n:
                    return True
                for b in range(4):
                    if any(parts[b] == parts[pb] for pb in range(b)):
                        continue
                    if any((min(idx, x), max(idx, x)) in incomp for x in parts[b]):
                        continue
                    cand_part = parts[b] + [idx]
                    if len(cand_part) >= 2:
                        if subset_dual([sws[x] for x in cand_part], tighten=True)[0]:
                            incomp.add(tuple(sorted(cand_part)))
                            continue
                    parts[b].append(idx)
                    if bt(idx + 1):
                        return True
                    parts[b].pop()
                return False
            feas_4 = bt(0)
            return (not feas_4), sorted(incomp)

        ok4, incompat_raw = check_4part(S_ws)
        if not ok4:
            for w in hp_gr:
                if ok4: break
                if w in S_ws: continue
                S_ws.append(w)
                ok4, incompat_raw = check_4part(S_ws)
                if len(S_ws) >= 16: break
        if not ok4:
            # Exact 1-hyperplane split of W_C into two complementary halfspaces:
            #   Left: Tr(h_split G) >= 0, Right: Tr(-h_split G) >= 0 (every G in W_C lies in at least one!)
            # Try splitting G_00 at 1/4 (h = [-3, 1, 1, 0..]) or G_11 at 3/8 (h = [3, -5, 3, 0..])!
            split_done = None
            for sp_name, h_sp in [
                ("G00_1_4", [-3, 1, 1, 0, 0, 0, 0, 0, 0]),
                ("G11_3_8", [3, -5, 3, 0, 0, 0, 0, 0, 0]),
                ("G22_7_20", [7, 7, -13, 0, 0, 0, 0, 0, 0]),
            ]:
                branches = []
                both_ok = True
                for side, hs in (("L", h_sp), ("R", [-x for x in h_sp])):
                    # Append hs as temporary extra cut (index = -1 in comb, emitted explicitly in branch!)
                    nrm_s = max(float(np.max(np.abs(hs))), 1.0)
                    c_r9_s = np.vstack([cut_r9_norm, np.array(hs, float) / nrm_s])
                    c_h9_s = cut_h9 + [hs]
                    c_nrm_s = cut_norms + [nrm_s]
                    def solve_side(gl):
                        d = 9; sd = 4
                        ls = [g for g in gl if g < nl]; ps = [g - nl for g in gl if g >= nl]
                        nL = len(ls); nP = len(ps); nc = len(c_r9_s)
                        nvar = d + nL + sd * nP
                        rows, cols, vals, b = [], [], [], []
                        rows.extend([0, 0, 0]); cols.extend([0, 1, 2]); vals.extend([1.0, 1.0, 1.0]); b.append(1.0)
                        r = 1; off_L = d; off_P = d + nL
                        for qi, li in enumerate(ls):
                            lv = Lvec[li]
                            for i in range(d):
                                if lv[i] != 0.0: rows.append(r + i); cols.append(off_L + qi); vals.append(lv[i])
                        for qi, pi in enumerate(ps):
                            Bm = Pmat[pi]; c0 = off_P + sd * qi
                            for i in range(d):
                                for j in range(sd):
                                    if Bm[i, j] != 0.0: rows.append(r + i); cols.append(c0 + j); vals.append(Bm[i, j])
                        for i in range(d): rows.append(r + i); cols.append(i); vals.append(-1.0); b.append(0.0)
                        r += d; cones = [clarabel.ZeroConeT(r)]; row_c = r
                        Wmat = -(c_r9_s * DW9[None, :])
                        rr, cc = np.nonzero(Wmat)
                        rows.extend((r + rr).tolist()); cols.extend(cc.tolist()); vals.extend(Wmat[rr, cc].tolist())
                        b.extend([0.0] * nc); r += nc; cones.append(clarabel.NonnegativeConeT(nc))
                        if nL:
                            rows.extend(range(r, r + nL)); cols.extend(range(off_L, off_L + nL)); vals.extend([-1.0] * nL)
                            b.extend([0.0] * nL); r += nL; cones.append(clarabel.NonnegativeConeT(nL))
                        for qi in range(nP):
                            c0 = off_P + sd * qi
                            for j in range(sd): rows.append(r + j); cols.append(c0 + j); vals.append(-1.0); b.append(0.0)
                            r += sd; cones.append(clarabel.SecondOrderConeT(sd))
                        st = clarabel.DefaultSettings(); st.verbose = False; st.max_iter = 160
                        st.tol_gap_abs = 1e-9; st.tol_gap_rel = 1e-9; st.tol_feas = 1e-9
                        sol = clarabel.DefaultSolver(sp.csc_matrix((nvar, nvar)), np.zeros(nvar),
                                                     sp.csc_matrix((vals, (rows, cols)), shape=(r, nvar)), np.array(b), cones, st).solve()
                        if "PrimalInfeasible" in str(sol.status):
                            z = np.array(sol.z, dtype=float)
                            hr = z[1: 1 + d] / DW9; lam = np.maximum(z[row_c: row_c + nc], 0.0)
                            if z[0] > 0: hr = -hr
                            return False, (hr, lam)
                        return True, None
                    sc_cache = {}
                    def s_infeas(ws):
                        k = tuple(sorted(ws))
                        if k not in sc_cache:
                            em = (1 << (nl + nr)) - 1
                            for w in k: em &= w_gmask[w]
                            gl = [g for g in range(nl + nr) if (em >> g) & 1]
                            f, dl = solve_side(gl)
                            sc_cache[k] = (not f, gl, dl)
                        return sc_cache[k]
                    cl_s = None
                    def dfs_s(cur, pool):
                        nonlocal cl_s
                        if cl_s is not None: return
                        if len(cur) == 5: cl_s = list(cur); return
                        need = 5 - len(cur)
                        for ip, w in enumerate(pool):
                            if len(pool) - ip < need: break
                            if all(s_infeas((c, w))[0] for c in cur):
                                dfs_s(cur + [w], [u for u in pool[ip + 1:] if s_infeas((w, u))[0]])
                                if cl_s is not None: return
                    dfs_s([], cand_w[:100])
                    if cl_s is None:
                        both_ok = False; break
                    # Round 10 pairs!
                    p_out = []
                    for a in range(5):
                        for b in range(a + 1, 5):
                            _, gl, dual = s_infeas((cl_s[a], cl_s[b]))
                            hr, lam = dual; H_f = E.hmat9(hr)
                            nz = [(ci, float(lam[ci]) / c_nrm_s[ci]) for ci in range(len(lam)) if lam[ci] > 1e-11]
                            Mf = -H_f
                            for ci, lv in nz: Mf = Mf - lv * h9_to_np_zi(c_h9_s[ci])
                            lmin = float(np.linalg.eigvalsh(0.5 * (Mf + Mf.conj().T))[0])
                            assert lmin > 1e-9
                            Hn = H_f / lmin; nzn = [(ci, lv / lmin) for ci, lv in nz]
                            hit_p = None
                            for sc in (64, 256, 1024, 4096, 16384, 65536, 262144, 1048576, 4194304, 16777216):
                                hi = repair_h9_gens_zi(np_to_h9_zi(Hn, sc), gl, lines_q, planes_q, nl)
                                if hi is None: continue
                                M = [-x for x in hi]; cb = []; sp_wt = 0
                                for ci, lv in nzn:
                                    wt = int(round(lv * sc))
                                    if wt > 0:
                                        if ci == len(cut_h9): sp_wt = wt
                                        else: cb.append([ci, wt])
                                        for kk in range(9): M[kk] -= wt * c_h9_s[ci][kk]
                                if is_pd_h9_zi(M):
                                    g = sp_wt
                                    for x in hi: g = math.gcd(g, abs(x))
                                    for _, wt in cb: g = math.gcd(g, wt)
                                    if g > 1:
                                        hi = [x // g for x in hi]; cb = [[ci, wt // g] for ci, wt in cb]; sp_wt //= g
                                    hit_p = ([a, b], hi, cb, sp_wt); break
                            assert hit_p is not None
                            p_out.append(hit_p)
                    branches.append((side, hs, cl_s, p_out))
                if both_ok:
                    split_done = (sp_name, h_sp, branches)
                    break
            assert split_done is not None, f"{label}: failed both global 4-part and 1-hyperplane split!"
            sp_name, h_sp, branches = split_done
            used_c = sorted({ci for _, _, _, po in branches for _, _, cb, _ in po for ci, _ in cb})
            cmap = {old: new for new, old in enumerate(used_c)}
            cuts_out = [[cuts[ci][0], cuts[ci][2]] for ci in used_c]
            br_out = []
            for side, hs, cl_s, p_out in branches:
                br_out.append({
                    "side": side, "halfspace_h9": hs,
                    "words": [list(MC.rep_word(w)) for w in cl_s],
                    "infeasible_subsets": [[sub, hi, [[cmap[ci], wt] for ci, wt in cb], sp_wt] for sub, hi, cb, sp_wt in p_out],
                })
            print(f"  [{label}] (c) Exact Z[i] all-state 1-split ({sp_name}) 5-clique OK: 2x10 pairs, {len(cuts_out)} cuts ({time.time()-t0:.2f}s)", flush=True)
            return {
                "label": label, "gauss2_bases": list(idx), "m": m, "k_excluded": 44 // m,
                "nr": nr, "nl": nl, "nw_min_raysets": MC.nw,
                "not_in_W_at_I3": {"word": h_I_cert["word"], "h9": h_I_cert["h9"]},
                "witness_G_in_W": {"G_num": G_num, "G_den": G_den, "min_rayset_decomps": decomps},
                "allstate_refutation": {
                    "mode": f"split_5-clique({sp_name})",
                    "split_h9": h_sp, "cuts": cuts_out, "branches": br_out,
                },
            }
        # Minimize incompat_raw to inclusion-minimal infeasible subsets!
        min_inc = []
        for st in sorted(incompat_raw, key=len):
            ss = set(st)
            if not any(set(prev).issubset(ss) for prev in min_inc):
                min_inc.append(st)
        incompat_raw = min_inc
        proof_mode = f"4-partition_hypergraph({len(S_ws)}w)"

    # Round every infeasible subset dual over exact Z[i] / Z^9!
    duals_out = []
    used_cuts = set()
    for sub in incompat_raw:
        ok, gl, dual = subset_dual([S_ws[i] for i in sub])
        assert ok and dual is not None
        item = round_sub_dual(sub, gl, dual)
        for ci, _ in item[2]: used_cuts.add(ci)
        duals_out.append(item)

    uc_list = sorted(used_cuts)
    cmap = {old: new for new, old in enumerate(uc_list)}
    cuts_out = [[cuts[ci][0], cuts[ci][2]] for ci in uc_list]
    duals_fin = [[sub, hi, [[cmap[ci], wt] for ci, wt in cb]] for sub, hi, cb in duals_out]
    print(f"  [{label}] (c) Exact Z[i] all-state {proof_mode} OK: {len(duals_fin)} infeasible subsets, {len(cuts_out)} cuts ({time.time()-t0:.2f}s)", flush=True)
    return {
        "label": label, "gauss2_bases": list(idx), "m": m, "k_excluded": 44 // m,
        "nr": nr, "nl": nl, "nw_min_raysets": MC.nw,
        "not_in_W_at_I3": {"word": h_I_cert["word"], "h9": h_I_cert["h9"]},
        "witness_G_in_W": {"G_num": G_num, "G_den": G_den, "min_rayset_decomps": decomps},
        "allstate_refutation": {
            "mode": proof_mode,
            "words": [list(MC.rep_word(w)) for w in S_ws],
            "cuts": cuts_out, "infeasible_subsets": duals_fin,
        },
    }


def cert_gauss2_empty_W(rays_z, bases_z, idx, label):
    """Build exact Z[i] / Z^9 proof of W_C(A) = empty: sum_k c_k C_k < 0 (-sum c_k C_k > 0)."""
    t0 = time.time()
    sgr = [bases_z[b] for b in idx]
    used = sorted({x for s in sgr for x in s})
    g2l = {x: i for i, x in enumerate(used)}
    lrays = [rays_z[x] for x in used]
    sr = [tuple(g2l[x] for x in s) for s in sgr]
    nr = len(lrays); m = len(idx)

    planes_q = [None] * nr
    for s in sr:
        for o in range(3):
            ri = s[o]
            if planes_q[ri] is None:
                u, v = lrays[s[(o + 1) % 3]], lrays[s[(o + 2) % 3]]
                qr, qi = bilin_vecs9_zi(u, v)
                planes_q[ri] = (quad_vec9_zi(u), quad_vec9_zi(v), qr, qi)
    def z2np(v):
        a = np.array([complex(x[0], x[1]) for x in v], dtype=complex)
        return a / np.linalg.norm(a)
    r_np = [z2np(r) for r in lrays]
    masks, _ = E.compute_minimal_rayset_masks(sr, max_total=10000)
    assert masks is not None
    MC = E.MinConfig(r_np, sr, rset_masks=masks, is_complete=True, tol=1e-9)
    wres = E.solve_W_active(MC, max_rounds=60, batch_add=20, tol=1e-9, force_complex=True)
    assert wres["feasible"] is False
    act = wres["active"]
    # Solve exact Clarabel feasibility on act to extract exact dual cuts!
    d = 9; sd = 4
    nP_tot = sum(bin(MC.rset_masks[wi]).count("1") for wi in act)
    Pmat = [E.block_matrix9(E.plane_basis_c(r)) for r in r_np]
    nvar = d + sd * nP_tot
    rows, cols, vals, b = [], [], [], []
    rows.extend([0, 0, 0]); cols.extend([0, 1, 2]); vals.extend([1.0, 1.0, 1.0]); b.append(1.0)
    r = 1; off = d; w_r0 = []
    for wi in act:
        w_r0.append(r)
        ridxs = [ri for ri in range(nr) if (MC.rset_masks[wi] >> ri) & 1]
        for ri in ridxs:
            Bm = Pmat[ri]
            for i in range(d):
                for j in range(sd):
                    if Bm[i, j] != 0.0: rows.append(r + i); cols.append(off + j); vals.append(Bm[i, j])
            off += sd
        for i in range(d): rows.append(r + i); cols.append(i); vals.append(-1.0); b.append(0.0)
        r += d
    cones = [clarabel.ZeroConeT(r)]
    for k in range(nP_tot):
        c0 = d + sd * k
        for j in range(sd): rows.append(r + j); cols.append(c0 + j); vals.append(-1.0); b.append(0.0)
        r += sd; cones.append(clarabel.SecondOrderConeT(sd))
    st = clarabel.DefaultSettings(); st.verbose = False; st.max_iter = 200
    st.tol_gap_abs = 1e-10; st.tol_gap_rel = 1e-10; st.tol_feas = 1e-10
    sol = clarabel.DefaultSolver(sp.csc_matrix((nvar, nvar)), np.zeros(nvar),
                                 sp.csc_matrix((vals, (rows, cols)), shape=(r, nvar)), np.array(b), cones, st).solve()
    assert "PrimalInfeasible" in str(sol.status)
    z = np.array(sol.z, dtype=float)
    sgn = -1.0 if z[0] > 0 else 1.0
    # Dual matrices H_k for each word wi in act satisfy H_k in K(w_k)^* and -sum H_k = I_3 (or PD!)
    h_list = []
    S_f = np.zeros((3, 3), complex)
    for idx_w, wi in enumerate(act):
        r0 = w_r0[idx_w]
        hr = sgn * z[r0: r0 + d] / DW9
        Hf = E.hmat9(hr)
        if np.max(np.abs(Hf)) > 1e-9:
            h_list.append((wi, Hf)); S_f += Hf
    lmin = float(np.linalg.eigvalsh(-0.5 * (S_f + S_f.conj().T))[0])
    assert lmin > 1e-9
    cuts_out = None
    for sc in (32, 128, 512, 2048, 8192, 32768, 131072):
        M_tot = [0] * 9
        cur = []
        ok = True
        for wi, Hf in h_list:
            ridxs = [ri for ri in range(nr) if (MC.rset_masks[wi] >> ri) & 1]
            hv = repair_h9_planes_zi(np_to_h9_zi(Hf / lmin, sc), ridxs, planes_q)
            if hv is None: ok = False; break
            if any(x != 0 for x in hv):
                cur.append([list(MC.rep_word(wi)), hv])
                for k in range(9): M_tot[k] -= hv[k]
        if ok and is_pd_h9_zi(M_tot):
            g = 0
            for _, hv in cur:
                for x in hv: g = math.gcd(g, abs(x))
            if g > 1:
                cur = [[w, [x // g for x in hv]] for w, hv in cur]
            cuts_out = cur
            break
    assert cuts_out is not None, f"{label}: failed to round empty_W cuts"
    print(f"  [{label}] Exact Z[i] W_C = empty OK: {len(cuts_out)} cuts ({time.time()-t0:.2f}s)", flush=True)
    return {"label": label, "gauss2_bases": list(idx), "m": m, "nr": nr, "cuts": cuts_out}


def main():
    t0 = time.time()
    print("=== [1] Building exact Z/Q twisted-coordinate & 90/243 cert ===", flush=True)
    build_cert_twisted_controls()

    print("=== [2] Building exact Z[i] gauss2 non-maximal & empty_W cert ===", flush=True)
    rays_z, bases_z = build_exact_gauss2_lib()
    c_m10 = cert_gauss2_nonmax_config(
        rays_z, bases_z, [0, 1, 2, 7, 13, 18, 23, 24, 25, 26],
        "g2_near5_ext_m10", [[5, 0, 0], [0, 8, 0], [0, 0, 7]], 20,
    )
    c_m11 = cert_gauss2_nonmax_config(
        rays_z, bases_z, [0, 1, 2, 3, 7, 13, 18, 23, 24, 25, 26],
        "g2_near5_ext_m11", [[5, 0, 0], [0, 8, 0], [0, 0, 7]], 20,
    )
    e_m5 = cert_gauss2_empty_W(rays_z, bases_z, [0, 1, 2, 3, 7], "g2_empty_m5")
    e_m8 = cert_gauss2_empty_W(rays_z, bases_z, [3, 4, 9, 10, 11, 23, 24, 25], "g2_axis_m8_empty")

    bundle = {
        "kind": "gauss2_nonmax_and_empty_z_i_r9",
        "nonmax_missing_I3": [c_m10, c_m11],
        "empty_W": [e_m5, e_m8],
    }
    op = HERE / "certs" / "cert_gauss2_nonmax_r9.json.gz"
    buf = gzip.compress(json.dumps(bundle, separators=(",", ":")).encode("utf-8"), compresslevel=9)
    op.write_bytes(buf)
    print(f"WROTE {op.name}: {len(buf):,} B in {time.time()-t0:.2f}s", flush=True)


if __name__ == "__main__":
    main()
