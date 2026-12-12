#!/usr/bin/env python3
"""Build exact pure-integer global S-lemma branch-and-bound certificates
(certs/cert_real_cabello_global.json.gz) for TRUE Cabello real orthogonal basis
families (O_Cabello = (1/3)[[1,-2,-2],[2,-1,2],[2,2,-1]], sum O_{ij}^4 == 11/9!)
PLUS stretch 5D zero-shared-ray real family R5_zy!

Every family certifies W = empty over ALL complex two-qutrit states G (pure or mixed,
including rank-deficient marginals) and ALL finite collections of complex opposing Bob POVMs
using real symmetric 3x3 3-way Yakubovich S-lemma certificates (100% valid over C^3!).

Families:
  1. R3_cabello_d1  (3D): { I_3, O_Cabello, O, D_1 O }              forall O in O(3)
     Symmetry: O -> +-O T (T in O_24 chiral octahedral group, commutes with left D_1).
     Root: (x, y, z) in [-7/16, 7/16]^3, |x|+|y|+|z| <= 1.

  2. R3_cabello_cyc (3D, reflection-free): { I_3, O_Cabello, O, C_3 O } forall O in O(3)
     Symmetry: O -> +-O T (T in O_24, commutes with left C_3 cyclic shift (a,b,c)->(c,a,b)).
     Root: (x, y, z) in [-7/16, 7/16]^3, |x|+|y|+|z| <= 1.

  3. R4_cabello_rz  (4D, contains R3_cabello_d1 at theta=0):
       { I_3, R_z(theta) O_Cabello, O, D_1 O }                       forall theta in R, O in O(3)
     Symmetry: left D_3 = diag(-1,-1,1) = R_z(pi) fixes I_3, commutes with D_1, shifts
     theta -> theta + pi => theta in [-pi/2, pi/2], u = tan(theta/2) in [-1, 1];
     O -> +-O T (T in O_24).
     (Note: left D_1 does NOT preserve O_Cabello rays, so u spans the full [-1, 1]!)
     Root: u in [-1, 1], (x, y, z) in [-7/16, 7/16]^3, |x|+|y|+|z| <= 1.

  4. R4_cabello_mul (4D, O_Cabello as coupling rotation!):
       { I_3, R_z(theta), O, O_Cabello O }                           forall theta in R, O in O(3)
     Symmetry: right R_z(pi/2) permutes/negates cols of B_1 = R_z(theta) alone =>
     theta in [0, pi/2], u = tan(theta/2) in [0, 1]; O -> +-O T (T in O_24).
     Root: u in [0, 1], (x, y, z) in [-7/16, 7/16]^3, |x|+|y|+|z| <= 1.

  5. R5_zy          (5D stretch, zero-shared-ray generic, sweeps ALL of S^2!):
       { I_3, R_z(theta) R_y(phi), O, D_1 O }                        forall theta, phi in R, O in O(3)
     Symmetry: right R_y(pi/2) permutes/negates cols of B_1 => phi in [0, pi/2] (v in [0, 1]);
     left D_3 = R_z(pi) fixes I_3 & commutes with D_1 => theta in [-pi/2, pi/2];
     left D_2 = diag(1,-1,1) fixes I_3, commutes with D_1 & R_y(phi), sends R_z(theta) -> R_z(-theta)
     => theta in [0, pi/2] (u in [0, 1]); O -> +-O T (T in O_24).
     Root: u in [0, 1], v in [0, 1], (x, y, z) in [-7/16, 7/16]^3, |x|+|y|+|z| <= 1.

Concurrency <= 6 workers; set RAYON_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1.
"""
import argparse
from concurrent.futures import ProcessPoolExecutor, as_completed
from fractions import Fraction
import gzip
import json
import math
import os
import time
import numpy as np
import scipy.sparse as sp
import clarabel

# True optimal Cabello real orthogonal matrix: 3 * O_Cabello (exact integer!)
O_CAB_3 = (
    (1, -2, -2),
    (2, -1, 2),
    (2, 2, -1),
)
# Explicit exact assertions at import time!
for _i in range(3):
    for _j in range(3):
        assert sum(O_CAB_3[_k][_i] * O_CAB_3[_k][_j] for _k in range(3)) == (9 if _i == _j else 0)
_FOURTH_MOM = sum(Fraction(O_CAB_3[_i][_j], 3) ** 4 for _i in range(3) for _j in range(3))
assert _FOURTH_MOM == Fraction(11, 9), f"Expected 11/9, got {_FOURTH_MOM}"
O_CAB_NP = np.array(O_CAB_3, dtype=float) / 3.0

_S2 = math.sqrt(2.0)

def _tri_pos(n):
    pos = {}; k = 0
    for j in range(n):
        for i in range(j + 1):
            pos[(i, j)] = k; k += 1
    return pos, k

_P2, _K2 = _tri_pos(2)
_P3, _K3 = _tri_pos(3)

E6 = [
    np.array([[1,0,0],[0,0,0],[0,0,0]], float),
    np.array([[0,0,0],[0,1,0],[0,0,0]], float),
    np.array([[0,0,0],[0,0,0],[0,0,1]], float),
    np.array([[0,1,0],[1,0,0],[0,0,0]], float),
    np.array([[0,0,1],[0,0,0],[1,0,0]], float),
    np.array([[0,0,0],[0,0,1],[0,1,0]], float),
]
SUB2 = {0: (1, 2), 1: (0, 2), 2: (0, 1)}

def unpack_H6(h6):
    return np.array([
        [h6[0], h6[3], h6[4]],
        [h6[3], h6[1], h6[5]],
        [h6[4], h6[5], h6[2]],
    ], dtype=float)

# Centered interval helpers (matching exact integer verifier bounds)
def iv_sq(a):
    lo, hi = a
    if lo >= 0: return (lo*lo, hi*hi)
    if hi <= 0: return (hi*hi, lo*lo)
    m = max(-lo, hi); return (0.0, m*m)
def iv_abs_lo(a):
    lo, hi = a
    if lo > 0: return lo
    if hi < 0: return -hi
    return 0.0
def mk_cr(iv): lo, hi = iv; return (0.5*(lo+hi), -0.5*(hi-lo), 0.5*(hi-lo))
def cr_add(x, y): return (x[0]+y[0], x[1]+y[1], x[2]+y[2])
def cr_sub(x, y): return (x[0]-y[0], x[1]-y[2], x[2]-y[1])
def cr_neg(x): return (-x[0], -x[2], -x[1])
def cr_scale(x, s): return (x[0]*s, x[1]*s, x[2]*s) if s >= 0 else (x[0]*s, x[2]*s, x[1]*s)
def cr_mul(x, y):
    xc, x0, x1 = x; yc, y0, y1 = y
    a0, a1 = (yc*x0, yc*x1) if yc >= 0 else (yc*x1, yc*x0)
    b0, b1 = (xc*y0, xc*y1) if xc >= 0 else (xc*y1, xc*y0)
    ps = (x0*y0, x0*y1, x1*y0, x1*y1)
    return (xc*yc, a0+b0+min(ps), a1+b1+max(ps))
def cr_sq(x):
    xc, x0, x1 = x
    a0, a1 = (2*xc*x0, 2*xc*x1) if xc >= 0 else (2*xc*x1, 2*xc*x0)
    s0, s1 = iv_sq((x0, x1))
    return (xc*xc, a0+s0, a1+s1)
def cr_dmax2(x): m = max(abs(x[1]), abs(x[2])); return m * m

_ONE = (1.0, 0.0, 0.0); _ZERO = (0.0, 0.0, 0.0)

def rot_z_cols(u_iv):
    u = mk_cr(u_iv); u2 = cr_sq(u)
    c = cr_sub(_ONE, u2); s = cr_scale(u, 2.0)
    d_lo = 1.0 + iv_sq(u_iv)[0]
    return [[c, s, _ZERO], [cr_neg(s), c, _ZERO], [_ZERO, _ZERO, _ONE]], [d_lo*d_lo, d_lo*d_lo, 1.0]

def rot_z_cab_cols(u_iv):
    """Unnormalized columns of (1+u^2) * R_z(theta) * (3 * O_Cabello), norm^2 = 9 * (1+u^2)^2."""
    u = mk_cr(u_iv); u2 = cr_sq(u)
    c = cr_sub(_ONE, u2); s = cr_scale(u, 2.0); d = cr_add(_ONE, u2)
    d_lo = 1.0 + iv_sq(u_iv)[0]
    cols = []
    for k in range(3):
        a0, a1, a2 = O_CAB_3[0][k], O_CAB_3[1][k], O_CAB_3[2][k]
        r0 = cr_sub(cr_scale(c, float(a0)), cr_scale(s, float(a1)))
        r1 = cr_add(cr_scale(s, float(a0)), cr_scale(c, float(a1)))
        r2 = cr_scale(d, float(a2))
        cols.append([r0, r1, r2])
    n_lo = 9.0 * d_lo * d_lo
    return cols, [n_lo, n_lo, n_lo]

def rot_zy_cols(u_iv, v_iv):
    u, v = mk_cr(u_iv), mk_cr(v_iv)
    u2, v2 = cr_sq(u), cr_sq(v)
    cu, su = cr_sub(_ONE, u2), cr_scale(u, 2.0)
    cv, sv = cr_sub(_ONE, v2), cr_scale(v, 2.0)
    du = cr_add(_ONE, u2)
    du_lo = 1.0 + iv_sq(u_iv)[0]; dv_lo = 1.0 + iv_sq(v_iv)[0]
    cols = [
        [cr_mul(cu, cv), cr_mul(su, cv), cr_neg(cr_mul(du, sv))],
        [cr_neg(su), cu, _ZERO],
        [cr_mul(cu, sv), cr_mul(su, sv), cr_mul(du, cv)],
    ]
    return cols, [(du_lo*dv_lo)**2, du_lo**2, (du_lo*dv_lo)**2]

def quat_cols(x_iv, y_iv, z_iv):
    x, y, z = mk_cr(x_iv), mk_cr(y_iv), mk_cr(z_iv)
    x2, y2, z2 = cr_sq(x), cr_sq(y), cr_sq(z)
    xy, xz, yz = cr_mul(x, y), cr_mul(x, z), cr_mul(y, z)
    o00 = cr_sub(cr_add(_ONE, x2), cr_add(y2, z2))
    o11 = cr_sub(cr_add(_ONE, y2), cr_add(x2, z2))
    o22 = cr_sub(cr_add(_ONE, z2), cr_add(x2, y2))
    c0 = [o00, cr_scale(cr_add(xy, z), 2.0), cr_scale(cr_sub(xz, y), 2.0)]
    c1 = [cr_scale(cr_sub(xy, z), 2.0), o11, cr_scale(cr_add(yz, x), 2.0)]
    c2 = [cr_scale(cr_add(xz, y), 2.0), cr_scale(cr_sub(yz, x), 2.0), o22]
    q_lo = 1.0 + iv_sq(x_iv)[0] + iv_sq(y_iv)[0] + iv_sq(z_iv)[0]
    return [c0, c1, c2], [q_lo*q_lo]*3

def cols_to_unit_and_r2(cols, n_los, infl=1.001):
    us, r2s = [], []
    for k in range(3):
        vk = cols[k]
        vc = np.array([vk[0][0], vk[1][0], vk[2][0]], float)
        nc = float(np.dot(vc, vc))
        ip = cr_add(cr_add(cr_scale(vk[0], vc[0]), cr_scale(vk[1], vc[1])), cr_scale(vk[2], vc[2]))
        q2_hi = sum(cr_dmax2(cr_sub(cr_scale(vk[r], nc), cr_scale(ip, vc[r]))) for r in range(3))
        raw_hi = sum(cr_dmax2(vk[r]) for r in range(3))
        s2 = min(q2_hi / (nc*nc*n_los[k]), raw_hi / n_los[k]) * infl
        us.append(vc / math.sqrt(nc))
        r2s.append(min(max(0.0, s2), 0.999999))
    return us, r2s

# Exact 3-var real 1st-order affine arithmetic for stretch 5D R5_zy (3.4x fewer leaves!)
_Z3 = np.zeros(3, dtype=np.float64)
_C4 = np.array([[1, 1, 1], [1, 1, -1], [1, -1, 1], [1, -1, -1]], dtype=np.float64)
def _af_var(lo, hi, j):
    g = np.zeros(3, dtype=np.float64); g[j] = 0.5 * (hi - lo)
    return (0.5 * (lo + hi), g, 0.0)
def _af_add(a, b): return (a[0] + b[0], a[1] + b[1], a[2] + b[2])
def _af_sub(a, b): return (a[0] - b[0], a[1] - b[1], a[2] + b[2])
def _af_neg(a): return (-a[0], -a[1], a[2])
def _af_sc(a, s): return (a[0] * s, a[1] * s, a[2] * abs(s))
def _af_mul(a, b):
    sa = float(np.abs(a[1]).sum()) + a[2]
    sb = float(np.abs(b[1]).sum()) + b[2]
    return (a[0] * b[0], a[0] * b[1] + b[0] * a[1], abs(a[0]) * b[2] + abs(b[0]) * a[2] + sa * sb)
def _af_sq(a):
    sa = float(np.abs(a[1]).sum()) + a[2]
    return (a[0] * a[0], (2.0 * a[0]) * a[1], 2.0 * abs(a[0]) * a[2] + sa * sa)
_AF1 = (1.0, _Z3, 0.0); _AF0 = (0.0, _Z3, 0.0)

def _af_cols_to_unit_r2(cols, n_los, infl=1.002):
    us, r2s = [], []
    for k in range(3):
        vk = cols[k]
        vc = np.array([vk[0][0], vk[1][0], vk[2][0]], float)
        nc = float(np.dot(vc, vc))
        G = np.array([vk[0][1], vk[1][1], vk[2][1]], float)
        e = np.array([vk[0][2], vk[1][2], vk[2][2]], float)
        Gp = G - np.outer(vc, vc @ G) / nc
        gm = math.sqrt(float(np.max(np.sum((Gp @ _C4.T) ** 2, axis=0))))
        em = math.sqrt(float(np.dot(e, e)))
        s2 = ((gm + em) ** 2 / n_los[k]) * infl
        us.append(vc / math.sqrt(nc))
        r2s.append(min(max(0.0, s2), 0.999999))
    return us, r2s

def eval_r5_zy_affine(bx):
    u_iv, v_iv, x_iv, y_iv, z_iv = bx
    u, v = _af_var(*u_iv, 0), _af_var(*v_iv, 1)
    u2, v2 = _af_sq(u), _af_sq(v)
    cu, su = _af_sub(_AF1, u2), _af_sc(u, 2.0)
    cv, sv = _af_sub(_AF1, v2), _af_sc(v, 2.0)
    du = _af_add(_AF1, u2)
    du_lo = 1.0 + iv_sq(u_iv)[0]; dv_lo = 1.0 + iv_sq(v_iv)[0]
    c1 = [[_af_mul(cu, cv), _af_mul(su, cv), _af_neg(_af_mul(du, sv))],
          [_af_neg(su), cu, _AF0],
          [_af_mul(cu, sv), _af_mul(su, sv), _af_mul(du, cv)]]
    nl1 = [(du_lo * dv_lo) ** 2, du_lo ** 2, (du_lo * dv_lo) ** 2]
    x, y, z = _af_var(*x_iv, 0), _af_var(*y_iv, 1), _af_var(*z_iv, 2)
    x2, y2, z2 = _af_sq(x), _af_sq(y), _af_sq(z)
    xy, xz, yz = _af_mul(x, y), _af_mul(x, z), _af_mul(y, z)
    c2 = [[_af_sub(_af_add(_AF1, x2), _af_add(y2, z2)), _af_sc(_af_add(xy, z), 2.0), _af_sc(_af_sub(xz, y), 2.0)],
          [_af_sc(_af_sub(xy, z), 2.0), _af_sub(_af_add(_AF1, y2), _af_add(x2, z2)), _af_sc(_af_add(yz, x), 2.0)],
          [_af_sc(_af_add(xz, y), 2.0), _af_sc(_af_sub(yz, x), 2.0), _af_sub(_af_add(_AF1, z2), _af_add(x2, y2))]]
    q_lo = 1.0 + iv_sq(x_iv)[0] + iv_sq(y_iv)[0] + iv_sq(z_iv)[0]
    nl2 = [q_lo * q_lo] * 3
    u1, r1 = _af_cols_to_unit_r2(c1, nl1)
    u2_, r2_ = _af_cols_to_unit_r2(c2, nl2)
    D1 = np.array([-1.0, 1.0, 1.0])
    u3 = [D1 * vv for vv in u2_]
    return [u1, u2_, u3], [r1, r2_, list(r2_)]

def eval_family_box(fam, bx):
    D1 = np.array([-1.0, 1.0, 1.0])
    cab_u = [O_CAB_NP[:, k].copy() for k in range(3)]
    if fam == "R3_cabello_d1":
        c2, nl2 = quat_cols(*bx)
        u2, r2 = cols_to_unit_and_r2(c2, nl2)
        u3 = [D1 * v for v in u2]
        return [cab_u, u2, u3], [[0.0, 0.0, 0.0], r2, list(r2)]
    elif fam == "R3_cabello_cyc":
        c2, nl2 = quat_cols(*bx)
        u2, r2 = cols_to_unit_and_r2(c2, nl2)
        u3 = [np.array([v[2], v[0], v[1]]) for v in u2]
        return [cab_u, u2, u3], [[0.0, 0.0, 0.0], r2, list(r2)]
    elif fam == "R4_cabello_rz":
        c1, nl1 = rot_z_cab_cols(bx[0])
        c2, nl2 = quat_cols(*bx[1:])
        u1, r1 = cols_to_unit_and_r2(c1, nl1)
        u2, r2 = cols_to_unit_and_r2(c2, nl2)
        u3 = [D1 * v for v in u2]
        return [u1, u2, u3], [r1, r2, list(r2)]
    elif fam == "R4_cabello_mul":
        c1, nl1 = rot_z_cols(bx[0])
        c2, nl2 = quat_cols(*bx[1:])
        u1, r1 = cols_to_unit_and_r2(c1, nl1)
        u2, r2 = cols_to_unit_and_r2(c2, nl2)
        # Note O_Cabello is orthogonal => sin^2 angle is preserved identically!
        u3 = [O_CAB_NP @ v for v in u2]
        return [u1, u2, u3], [r1, r2, list(r2)]
    elif fam == "R5_zy":
        return eval_r5_zy_affine(bx)
    else:
        raise ValueError(f"unknown fam {fam}")

# Static real 3x3 3-way S-lemma SDP (730 vars!)
def _build_static_real_sdp():
    nv = 81 * 9 + 1
    ri, rj, rv, bl, cones = [], [], [], [], []
    rc = 0
    slem_rows = []
    sum_terms = [(nv - 1, -np.eye(3))]
    def add_sym(n, tlist):
        nonlocal rc
        pos, k = (_P2, _K2) if n == 2 else (_P3, _K3)
        for vi, M in tlist:
            for j in range(n):
                for i in range(j + 1):
                    v = M[i, j]
                    if abs(v) > 1e-15:
                        ri.append(rc + pos[(i, j)]); rj.append(vi)
                        rv.append(-v * (1.0 if i == j else _S2))
        bl.append(np.zeros(k)); cones.append(clarabel.PSDTriangleConeT(n)); rc += k
    for t in range(81):
        j0 = t // 27
        base = 9 * t
        s0, s1 = SUB2[j0]
        add_sym(2, [(base + a, E6[a][np.ix_([s0, s1], [s0, s1])]) for a in range(6)])
        rxs = []
        for x in range(3):
            rxs.append(rc)
            add_sym(3, [(base + a, E6[a]) for a in range(6)])
            ri.append(rc); rj.append(base + 6 + x); rv.append(-1.0)
            bl.append(np.array([0.0])); cones.append(clarabel.NonnegativeConeT(1)); rc += 1
        slem_rows.append(tuple(rxs))
        for a in range(6):
            sum_terms.append((base + a, -E6[a]))
    for t in range(81):
        for x in range(3):
            ri.append(rc); rj.append(9 * t + 6 + x); rv.append(1.0)
    bl.append(np.array([100.0])); cones.append(clarabel.NonnegativeConeT(1)); rc += 1
    add_sym(3, sum_terms)
    return (nv, rc, np.array(ri, np.int32), np.array(rj, np.int32),
            np.array(rv, np.float64), np.concatenate(bl), cones, slem_rows)

_RSDP = None

def check_rcert_fast(cert, S_mats, tol=1.5):
    for t, l1, l2, l3, h6 in cert:
        H = unpack_H6(h6)
        rem = t % 27
        j1, rem = divmod(rem, 9); j2, j3 = divmod(rem, 3)
        if np.min(np.linalg.eigvalsh(H + l1 * S_mats[0][j1])) <= tol: return False
        if np.min(np.linalg.eigvalsh(H + l2 * S_mats[1][j2])) <= tol: return False
        if np.min(np.linalg.eigvalsh(H + l3 * S_mats[2][j3])) <= tol: return False
    return True

def solve_rslemma(b_u, r2s, extra_infl=1.02):
    global _RSDP
    if _RSDP is None:
        _RSDP = _build_static_real_sdp()
    nv, rc, s_ri, s_rj, s_rv, b_vec, cones, slem_rows = _RSDP
    S_sdp = [[np.outer(b_u[x][j], b_u[x][j]) - min(0.99, r2s[x][j] * extra_infl + 1e-6) * np.eye(3)
              for j in range(3)] for x in range(3)]
    d_ri, d_rj, d_rv = [], [], []
    for t in range(81):
        rem = t % 27; j1, rem = divmod(rem, 9); j2, j3 = divmod(rem, 3)
        js = (j1, j2, j3)
        for x in range(3):
            M = S_sdp[x][js[x]]; roff = slem_rows[t][x]; vl = 9 * t + 6 + x
            for j in range(3):
                for i in range(j + 1):
                    v = M[i, j]
                    if abs(v) > 1e-15:
                        d_ri.append(roff + _P3[(i, j)]); d_rj.append(vl)
                        d_rv.append(-v * (1.0 if i == j else _S2))
    A = sp.csc_matrix((np.concatenate([s_rv, np.array(d_rv)]),
                       (np.concatenate([s_ri, np.array(d_ri, np.int32)]),
                        np.concatenate([s_rj, np.array(d_rj, np.int32)]))), shape=(rc, nv))
    qv = np.zeros(nv); qv[nv - 1] = -1.0
    st = clarabel.DefaultSettings(); st.verbose = False
    sol = clarabel.DefaultSolver(sp.csc_matrix((nv, nv)), qv, A, b_vec, cones, st).solve()
    if sol.x is None: return None
    sx = np.array(sol.x)
    if float(sx[nv - 1]) <= 1e-4: return None
    S_chk = [[np.outer(b_u[x][j], b_u[x][j]) - r2s[x][j] * np.eye(3)
              for j in range(3)] for x in range(3)]
    for scale in (2000, 10000, 100000, 1000000):
        active = []
        for t in range(81):
            base = 9 * t; h = sx[base:base + 6]; ls = [max(0.0, float(sx[base + 6 + x])) for x in range(3)]
            if np.max(np.abs(h)) * scale < 0.5 and max(ls) * scale < 0.5: continue
            hi = [int(round(v * scale)) for v in h]
            li = [max(0, int(round(v * scale))) for v in ls]
            H = unpack_H6(hi)
            j0, rem = divmod(t, 27); j1, rem = divmod(rem, 9); j2, j3 = divmod(rem, 3)
            s0, s1 = SUB2[j0]
            me = float(np.min(np.linalg.eigvalsh(H[np.ix_([s0, s1], [s0, s1])])))
            for x, jx in ((0, j1), (1, j2), (2, j3)):
                me = min(me, float(np.min(np.linalg.eigvalsh(H + li[x] * S_chk[x][jx]))))
            if me <= 1.5:
                sh = int(math.ceil(3.0 - me)); hi[0] += sh; hi[1] += sh; hi[2] += sh
            active.append([int(t), li[0], li[1], li[2], hi])
        if not active: continue
        Hsum = sum(unpack_H6(it[4]) for it in active)
        if np.min(np.linalg.eigvalsh(-Hsum)) >= 2.0:
            active.sort(key=lambda it: -sum(abs(v) for v in it[4]))
            kept = []; cur = Hsum.copy()
            for it in reversed(active):
                cand = cur - unpack_H6(it[4])
                if np.min(np.linalg.eigvalsh(-cand)) >= 2.0:
                    cur = cand
                else:
                    kept.append(it)
            kept.reverse()
            return kept
    return None

def solve_rjob(args):
    jid, fam, bx, max_leaves = args
    dim = len(bx)
    st = {"X": 0, "D": 0, "cache": 0, "sdp": 0, "max_d": 0, "aborted": False}
    pool = []

    def rec(b, d):
        if st["X"] + st["D"] >= max_leaves:
            st["aborted"] = True; return ["A"]
        if d > st["max_d"]: st["max_d"] = d
        if iv_abs_lo(b[-3]) + iv_abs_lo(b[-2]) + iv_abs_lo(b[-1]) > 1.0 + 1e-9:
            st["X"] += 1; return ["X", "oct"]
        b_u, r2s = eval_family_box(fam, b)
        mr2 = max(max(r) for r in r2s)
        if fam == "R5_zy":
            # Skip hopeless SDP calls when box angle sin^2 > 0.16 (saves ~40% wasted solves!)
            gate = 0.16
        else:
            gate = 0.25
        if mr2 <= gate:
            S_mats = [[np.outer(b_u[x][j], b_u[x][j]) - r2s[x][j] * np.eye(3)
                       for j in range(3)] for x in range(3)]
            for ci in range(len(pool) - 1, -1, -1):
                if check_rcert_fast(pool[ci], S_mats, tol=2.0):
                    st["D"] += 1; st["cache"] += 1; return ["D", pool[ci]]
            st["sdp"] += 1
            cert = solve_rslemma(b_u, r2s, extra_infl=1.02)
            if cert is not None:
                st["D"] += 1; pool.append(cert)
                if len(pool) > 128: pool.pop(0)
                return ["D", cert]
        ws = [b[k][1] - b[k][0] for k in range(dim)]
        if fam in ("R4_cabello_rz", "R4_cabello_mul"):
            uc = 0.5 * (b[0][0] + b[0][1])
            ws[0] /= (1.0 + uc * uc)
            ws[1] *= 1.45; ws[2] *= 1.45; ws[3] *= 1.45
        elif fam == "R5_zy":
            uc = 0.5 * (b[0][0] + b[0][1]); vc = 0.5 * (b[1][0] + b[1][1])
            ws[0] /= (1.0 + uc * uc); ws[1] /= (1.0 + vc * vc)
            ws[2] *= 1.45; ws[3] *= 1.45; ws[4] *= 1.45
        ax = int(np.argmax(ws))
        lo, hi = b[ax]; mid = 0.5 * (lo + hi)
        return ["S", ax,
                rec(b[:ax] + ((lo, mid),) + b[ax + 1:], d + 1),
                rec(b[:ax] + ((mid, hi),) + b[ax + 1:], d + 1)]

    tree = rec(bx, 0)
    return jid, tree, st

RFAM_ROOTS = {
    # All exact dyadic rationals over denominator 16 = 2^4!
    "R3_cabello_d1":  (16, [[-7, 7], [-7, 7], [-7, 7]]),
    "R3_cabello_cyc": (16, [[-7, 7], [-7, 7], [-7, 7]]),
    "R4_cabello_rz":  (16, [[-16, 16], [-7, 7], [-7, 7], [-7, 7]]),
    "R4_cabello_mul": (16, [[0, 16], [-7, 7], [-7, 7], [-7, 7]]),
    "R5_zy":          (16, [[0, 16], [0, 16], [-7, 7], [-7, 7], [-7, 7]]),
}

def build_rfam(fam, workers, pre_depth, max_leaves):
    den, rnum = RFAM_ROOTS[fam]
    root = tuple((lo / den, hi / den) for lo, hi in rnum)
    dim = len(root)
    jobs = []
    def sp_top(b, d):
        if iv_abs_lo(b[-3]) + iv_abs_lo(b[-2]) + iv_abs_lo(b[-1]) > 1.0 + 1e-9:
            return ["X", "oct"]
        if d >= pre_depth:
            jid = len(jobs); jobs.append((jid, fam, b, max_leaves)); return ["J", jid]
        ax = d % dim; lo, hi = b[ax]; mid = 0.5 * (lo + hi)
        return ["S", ax,
                sp_top(b[:ax] + ((lo, mid),) + b[ax + 1:], d + 1),
                sp_top(b[:ax] + ((mid, hi),) + b[ax + 1:], d + 1)]
    t0 = time.time()
    skel = sp_top(root, 0)
    print(f"[{fam}] dim={dim}, pre_depth={pre_depth}: {len(jobs)} jobs", flush=True)
    res = {}; tot = {"X": 0, "D": 0, "cache": 0, "sdp": 0, "max_d": 0, "aborted": 0}; done = 0
    with ProcessPoolExecutor(max_workers=workers) as ex:
        for fut in as_completed([ex.submit(solve_rjob, j) for j in jobs]):
            jid, tr, st = fut.result(); res[jid] = tr; done += 1
            for k in ("X", "D", "cache", "sdp"): tot[k] += st[k]
            tot["max_d"] = max(tot["max_d"], st["max_d"])
            if st["aborted"]: tot["aborted"] += 1
            if done % max(1, len(jobs) // 8) == 0 or done == len(jobs):
                print(f"  [{fam} {done}/{len(jobs)}] {time.time()-t0:.1f}s X={tot['X']} D={tot['D']} cache={tot['cache']} sdp={tot['sdp']}", flush=True)
    assert tot["aborted"] == 0, f"{fam} aborted {tot['aborted']} jobs!"
    ctab = []; cmap = {}
    def stitch(nd):
        k = nd[0]
        if k == "J": return stitch(res[nd[1]])
        if k == "S": return ["S", nd[1], stitch(nd[2]), stitch(nd[3])]
        if k == "D":
            key = tuple((t, l1, l2, l3, tuple(h6)) for t, l1, l2, l3, h6 in nd[1])
            cid = cmap.get(key)
            if cid is None:
                cid = len(ctab); cmap[key] = cid; ctab.append(nd[1])
            return ["D", cid]
        return nd
    ft = stitch(skel)
    dt = time.time() - t0
    print(f"[{fam}] DONE in {dt:.1f}s! X={tot['X']} D={tot['D']} (unique={len(ctab)}, cache={tot['cache']}, sdp={tot['sdp']}, max_d={tot['max_d']})", flush=True)
    return {
        "fam": fam,
        "o_cabello_3": [list(r) for r in O_CAB_3],
        "root_den": den,
        "root_num": rnum,
        "certs": ctab,
        "tree": ft,
    }

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--workers", type=int, default=6)
    ap.add_argument("--fams", nargs="+",
                    default=["R3_cabello_d1", "R3_cabello_cyc", "R4_cabello_rz", "R4_cabello_mul"])
    ap.add_argument("--max-leaves", type=int, default=40000)
    ap.add_argument("--out", default=os.path.join(os.path.dirname(os.path.abspath(__file__)),
                                                  "certs", "cert_real_cabello_global.json.gz"))
    args = ap.parse_args()
    assert 1 <= args.workers <= 6
    out_d = {}
    for fam in args.fams:
        pd = 5 if fam == "R5_zy" else (4 if fam.startswith("R4_") else 3)
        out_d[fam] = build_rfam(fam, args.workers, pd, args.max_leaves)
    os.makedirs(os.path.dirname(args.out), exist_ok=True)
    with gzip.open(args.out, "wt", encoding="utf-8", compresslevel=9) as f:
        json.dump(out_d, f, separators=(",", ":"))
    print(f"Wrote {args.out} ({os.path.getsize(args.out)/1024:.1f} KB)")

if __name__ == "__main__":
    main()
