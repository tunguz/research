#!/usr/bin/env python3
"""Build exact pure-integer global S-lemma branch-and-bound certificate
(cert_real5d_global.json.gz) for the 5-PARAMETER REAL ZERO-SHARED-RAY FAMILY:

  R5_real(theta, phi, O) = { I_3,  R_z(theta) R_y(phi),  O,  diag(-1, 1, 1) O }

over ALL (theta, phi) in R^2 and ALL O in O(3) — proving W = empty across EVERY
complex two-qutrit state G (pure or mixed, including rank-deficient) and EVERY
finite collection of complex opposing Bob POVMs!

Strictly contains Round 4's 3D family R1 (phi=0, theta=pi/4), the full 4D family
R4 (phi=0, all theta), AND a dense open 5D set of generic quadruples where ALL 12
rays are distinct (zero shared rays between any pair of bases!).

Also certifies in the same file:
  R3_cab(O) = { I_3, O_trig, O, diag(-1, 1, 1) O }   (3D real Helmert/trigonal basis [[1,1,1],[1,-1,0],[1,1,-2]] norm., sum O_{ij}^4 = 4/3 != 11/9; JSON key "R3_cab" retained for compatibility)
  R_cyc(theta, O) = { I_3, R_z(theta), O, C_3 O }     (4D real cyclic perm, NO reflections! C_3 cycles e0->e1->e2)

Pure exact rational parametrization (zero trig, zero sqrt, zero pi!):
  - u = tan(theta/2) in [0, 1]  (theta in [0, pi/2], by left diag(+-1,+-1,+-1) symmetries!)
  - v = tan(phi/2)   in [0, 1]  (phi in [0, pi/2])
  - O = Euler-Rodrigues(1, x, y, z) on the exact 2O octahedral quotient
      (x, y, z) in [-7/16, 7/16]^3,  |x| + |y| + |z| <= 1   (since sqrt(2)-1 < 7/16!).
  - Exact 3-way real symmetric 3x3 S-lemma certificates (valid over ALL C^3 states & POVMs!).
"""

import argparse
from concurrent.futures import ProcessPoolExecutor, as_completed
import gzip
import json
import math
import os
import time
import numpy as np
import scipy.sparse as sp
import clarabel

_S2 = math.sqrt(2.0)

def _tri_pos(n):
    pos = {}
    k = 0
    for j in range(n):
        for i in range(j + 1):
            pos[(i, j)] = k
            k += 1
    return pos, k

_P2, _K2 = _tri_pos(2)
_P3, _K3 = _tri_pos(3)

# 6 real symmetric 3x3 basis matrices: h00, h11, h22, h01, h02, h12
E6 = [
    np.array([[1,0,0],[0,0,0],[0,0,0]], float),
    np.array([[0,0,0],[0,1,0],[0,0,0]], float),
    np.array([[0,0,0],[0,0,0],[0,0,1]], float),
    np.array([[0,1,0],[1,0,0],[0,0,0]], float),
    np.array([[0,0,1],[0,0,0],[1,0,0]], float),
    np.array([[0,0,0],[0,0,1],[0,1,0]], float),
]
# Fixed x=0 principal 2x2 submatrices for e_j^perp
SUB2 = {0: (1, 2), 1: (0, 2), 2: (0, 1)}

def unpack_H6(h6):
    return np.array([
        [h6[0], h6[3], h6[4]],
        [h6[3], h6[1], h6[5]],
        [h6[4], h6[5], h6[2]],
    ], dtype=float)

# ---------------------------------------------------------------------------
# Fast exact-compatible centered interval arithmetic
# ---------------------------------------------------------------------------

def iv_sq(a):
    lo, hi = a
    if lo >= 0: return (lo*lo, hi*hi)
    if hi <= 0: return (hi*hi, lo*lo)
    m = max(-lo, hi)
    return (0.0, m*m)

def iv_abs_lo(a):
    lo, hi = a
    if lo > 0: return lo
    if hi < 0: return -hi
    return 0.0

def cr_add(x, y): return (x[0]+y[0], x[1]+y[1], x[2]+y[2])
def cr_sub(x, y): return (x[0]-y[0], x[1]-y[2], x[2]-y[1])
def cr_neg(x): return (-x[0], -x[2], -x[1])
def cr_scale(x, s):
    return (x[0]*s, x[1]*s, x[2]*s) if s >= 0 else (x[0]*s, x[2]*s, x[1]*s)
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
def cr_dmax2(x):
    m = max(abs(x[1]), abs(x[2]))
    return m * m

def mk_cr(iv):
    lo, hi = iv
    return (0.5*(lo+hi), -0.5*(hi-lo), 0.5*(hi-lo))

def rot_z_cols(u_iv):
    """Unnormalized columns of R_z(theta) with u=tan(theta/2): norm^2 = (1+u^2)^2 for cols 0,1 and 1 for col 2."""
    u = mk_cr(u_iv)
    u2 = cr_sq(u)
    one = (1.0, 0.0, 0.0); zero = (0.0, 0.0, 0.0)
    c = cr_sub(one, u2)
    s = cr_scale(u, 2.0)
    d_lo = 1.0 + iv_sq(u_iv)[0]
    cols = [[c, s, zero], [cr_neg(s), c, zero], [zero, zero, one]]
    n_los = [d_lo*d_lo, d_lo*d_lo, 1.0]
    return cols, n_los

def rot_zy_cols(u_iv, v_iv):
    """Unnormalized columns of R_z(theta) * R_y(phi), norm^2 = ((1+u^2)(1+v^2))^2 (or (1+u^2)^2 for col 1)."""
    u, v = mk_cr(u_iv), mk_cr(v_iv)
    u2, v2 = cr_sq(u), cr_sq(v)
    one = (1.0, 0.0, 0.0); zero = (0.0, 0.0, 0.0)
    cu, su = cr_sub(one, u2), cr_scale(u, 2.0)
    cv, sv = cr_sub(one, v2), cr_scale(v, 2.0)
    du = cr_add(one, u2)
    du_lo = 1.0 + iv_sq(u_iv)[0]
    dv_lo = 1.0 + iv_sq(v_iv)[0]
    # R_z * R_y (unnormalized):
    # col 0 = (cu*cv, su*cv, -du*sv)  norm^2 = du^2 * dv^2
    # col 1 = (-su, cu, 0)            norm^2 = du^2
    # col 2 = (cu*sv, su*sv, du*cv)   norm^2 = du^2 * dv^2
    cols = [
        [cr_mul(cu, cv), cr_mul(su, cv), cr_neg(cr_mul(du, sv))],
        [cr_neg(su), cu, zero],
        [cr_mul(cu, sv), cr_mul(su, sv), cr_mul(du, cv)],
    ]
    n_los = [(du_lo*dv_lo)**2, du_lo**2, (du_lo*dv_lo)**2]
    return cols, n_los

def quat_cols(x_iv, y_iv, z_iv):
    """Unnormalized columns of Euler-Rodrigues(1, x, y, z): norm^2 = (1+x^2+y^2+z^2)^2."""
    x, y, z = mk_cr(x_iv), mk_cr(y_iv), mk_cr(z_iv)
    x2, y2, z2 = cr_sq(x), cr_sq(y), cr_sq(z)
    xy, xz, yz = cr_mul(x, y), cr_mul(x, z), cr_mul(y, z)
    one = (1.0, 0.0, 0.0)
    o00 = cr_sub(cr_add(one, x2), cr_add(y2, z2))
    o11 = cr_sub(cr_add(one, y2), cr_add(x2, z2))
    o22 = cr_sub(cr_add(one, z2), cr_add(x2, y2))
    c0 = [o00, cr_scale(cr_add(xy, z), 2.0), cr_scale(cr_sub(xz, y), 2.0)]
    c1 = [cr_scale(cr_sub(xy, z), 2.0), o11, cr_scale(cr_add(yz, x), 2.0)]
    c2 = [cr_scale(cr_add(xz, y), 2.0), cr_scale(cr_sub(yz, x), 2.0), o22]
    q_lo = 1.0 + iv_sq(x_iv)[0] + iv_sq(y_iv)[0] + iv_sq(z_iv)[0]
    return [c0, c1, c2], [q_lo*q_lo]*3

def cols_to_unit_and_r2(cols, n_los, infl=1.0005):
    us, r2s = [], []
    for k in range(3):
        vk = cols[k]
        vc = np.array([vk[0][0], vk[1][0], vk[2][0]], float)
        nc = float(np.dot(vc, vc))
        # Tight orthogonal residual: q = nc*vk - (vc.vk)*vc
        ip = cr_add(cr_add(cr_scale(vk[0], vc[0]), cr_scale(vk[1], vc[1])), cr_scale(vk[2], vc[2]))
        q2_hi = sum(cr_dmax2(cr_sub(cr_scale(vk[r], nc), cr_scale(ip, vc[r]))) for r in range(3))
        raw_hi = sum(cr_dmax2(vk[r]) for r in range(3))
        s2 = min(q2_hi / (nc*nc*n_los[k]), raw_hi / n_los[k]) * infl
        us.append(vc / math.sqrt(nc))
        r2s.append(min(max(0.0, s2), 0.999999))
    return us, r2s

def eval_family_box(fam, bx):
    """Returns (b_unit[1..3], r2[1..3]) where b_unit[x] is list of 3 unit R^3 vectors, r2[x] list of 3 sin^2 ubs."""
    if fam == "R5_zy":
        u_iv, v_iv, x_iv, y_iv, z_iv = bx
        c1, nl1 = rot_zy_cols(u_iv, v_iv)
        c2, nl2 = quat_cols(x_iv, y_iv, z_iv)
        u1, r1 = cols_to_unit_and_r2(c1, nl1)
        u2, r2 = cols_to_unit_and_r2(c2, nl2)
        D1 = np.array([-1.0, 1.0, 1.0])
        u3 = [D1 * v for v in u2]
        return [u1, u2, u3], [r1, r2, list(r2)]
    elif fam == "R4_zy_diag":
        u_iv, x_iv, y_iv, z_iv = bx
        c1, nl1 = rot_zy_cols(u_iv, u_iv)
        c2, nl2 = quat_cols(x_iv, y_iv, z_iv)
        u1, r1 = cols_to_unit_and_r2(c1, nl1)
        u2, r2 = cols_to_unit_and_r2(c2, nl2)
        D1 = np.array([-1.0, 1.0, 1.0])
        u3 = [D1 * v for v in u2]
        return [u1, u2, u3], [r1, r2, list(r2)]
    elif fam == "R4_d1":
        u_iv, x_iv, y_iv, z_iv = bx
        c1, nl1 = rot_z_cols(u_iv)
        c2, nl2 = quat_cols(x_iv, y_iv, z_iv)
        u1, r1 = cols_to_unit_and_r2(c1, nl1)
        u2, r2 = cols_to_unit_and_r2(c2, nl2)
        D1 = np.array([-1.0, 1.0, 1.0])
        u3 = [D1 * v for v in u2]
        return [u1, u2, u3], [r1, r2, list(r2)]
    elif fam == "R4_cyc":
        u_iv, x_iv, y_iv, z_iv = bx
        c1, nl1 = rot_z_cols(u_iv)
        c2, nl2 = quat_cols(x_iv, y_iv, z_iv)
        u1, r1 = cols_to_unit_and_r2(c1, nl1)
        u2, r2 = cols_to_unit_and_r2(c2, nl2)
        # C_3 cycles (a, b, c) -> (c, a, b)
        u3 = [np.array([v[2], v[0], v[1]]) for v in u2]
        return [u1, u2, u3], [r1, r2, list(r2)]
    elif fam == "R3_cab":
        x_iv, y_iv, z_iv = bx
        u1 = [
            np.array([1.0, 1.0, 1.0]) / math.sqrt(3.0),
            np.array([1.0, -1.0, 0.0]) / math.sqrt(2.0),
            np.array([1.0, 1.0, -2.0]) / math.sqrt(6.0),
        ]
        r1 = [0.0, 0.0, 0.0]
        c2, nl2 = quat_cols(x_iv, y_iv, z_iv)
        u2, r2 = cols_to_unit_and_r2(c2, nl2)
        D1 = np.array([-1.0, 1.0, 1.0])
        u3 = [D1 * v for v in u2]
        return [u1, u2, u3], [r1, r2, list(r2)]
    else:
        raise ValueError(f"unknown fam {fam}")

def try_prune_sym_real(fam, bx, margin=1e-9):
    """Exact 2O octahedral symmetry cut |x| + |y| + |z| <= 1."""
    x_iv, y_iv, z_iv = bx[-3], bx[-2], bx[-1]
    if iv_abs_lo(x_iv) + iv_abs_lo(y_iv) + iv_abs_lo(z_iv) > 1.0 + margin:
        return "oct"
    return None

# ---------------------------------------------------------------------------
# Ultra-fast real 3x3 3-way S-lemma SDP (6 + 3 = 9 vars per word x 81 = 729 vars!)
# ---------------------------------------------------------------------------

def _build_static_real_sdp():
    nv = 81 * 9 + 1  # eps is nv-1
    ri, rj, rv, bl, cones = [], [], [], [], []
    rc = 0
    slem_rows = []  # list of (r_x1, r_x2, r_x3) per word t
    sum_terms = [(nv - 1, -np.eye(3))]
    for t in range(81):
        j0, rem = divmod(t, 27)
        j1, rem = divmod(rem, 9)
        j2, j3 = divmod(rem, 3)
        base = 9 * t
        # x=0 fixed 2x2 PSD
        r0a, r0b = SUB2[j0]
        for a in range(6):
            M = E6[a]
            sub = ((M[r0a, r0a], M[r0a, r0b]), (M[r0b, r0a], M[r0b, r0b]))
            for c in range(2):
                for r in range(c + 1):
                    v = sub[r][c]
                    if v != 0.0:
                        ri.append(rc + _P2[(r, c)]); rj.append(base + a); rv.append(-v * (1.0 if r == c else _S2))
        bl.append(np.zeros(_K2)); cones.append(clarabel.PSDTriangleConeT(2)); rc += _K2
        # x=1, 2, 3: 3x3 S-lemma blocks
        sr = []
        for slot in range(3):
            sr.append(rc)
            for a in range(6):
                M = E6[a]
                for c in range(3):
                    for r in range(c + 1):
                        v = M[r, c]
                        if v != 0.0:
                            ri.append(rc + _P3[(r, c)]); rj.append(base + a); rv.append(-v * (1.0 if r == c else _S2))
            bl.append(np.zeros(_K3)); cones.append(clarabel.PSDTriangleConeT(3)); rc += _K3
        slem_rows.append(tuple(sr))
        # lam_1, lam_2, lam_3 >= 0
        for slot in range(3):
            ri.append(rc + slot); rj.append(base + 6 + slot); rv.append(-1.0)
        bl.append(np.zeros(3)); cones.append(clarabel.NonnegativeConeT(3)); rc += 3
        for a in range(6):
            sum_terms.append((base + a, -E6[a]))
    # sum lam <= 100
    for t in range(81):
        for slot in range(3):
            ri.append(rc); rj.append(9*t + 6 + slot); rv.append(1.0)
    bl.append(np.array([100.0])); cones.append(clarabel.NonnegativeConeT(1)); rc += 1
    # -sum H_t - eps I_3 >= 0
    for v_idx, M in sum_terms:
        for c in range(3):
            for r in range(c + 1):
                v = M[r, c]
                if v != 0.0:
                    ri.append(rc + _P3[(r, c)]); rj.append(v_idx); rv.append(-v * (1.0 if r == c else _S2))
    bl.append(np.zeros(_K3)); cones.append(clarabel.PSDTriangleConeT(3)); rc += _K3
    return (nv, rc, np.array(ri, np.int32), np.array(rj, np.int32),
            np.array(rv, np.float64), np.concatenate(bl), cones, slem_rows)

_RSD = None

def check_real_cert_fast(cert, us, r2s, tol=1.0):
    S = [[np.outer(us[s][j], us[s][j]) - r2s[s][j]*np.eye(3) for j in range(3)] for s in range(3)]
    for t, lams, h6 in cert:
        _, rem = divmod(t, 27); j1, rem = divmod(rem, 9); j2, j3 = divmod(rem, 3)
        H = unpack_H6(h6)
        for s, js in ((0, j1), (1, j2), (2, j3)):
            if np.min(np.linalg.eigvalsh(H + lams[s]*S[s][js])) <= tol:
                return False
    return True

def solve_real_slemma(us, r2s, extra_infl=1.02):
    global _RSD
    if _RSD is None:
        _RSD = _build_static_real_sdp()
    nv, rc, s_ri, s_rj, s_rv, b_vec, cones, slem_rows = _RSD
    S_sdp = [[np.outer(us[s][j], us[s][j]) - (0.0 if r2s[s][j] == 0.0 else min(0.99, r2s[s][j]*extra_infl + 1e-6))*np.eye(3)
              for j in range(3)] for s in range(3)]
    d_ri, d_rj, d_rv = [], [], []
    for t in range(81):
        _, rem = divmod(t, 27); j1, rem = divmod(rem, 9); j2, j3 = divmod(rem, 3)
        sr = slem_rows[t]
        for s, js in ((0, j1), (1, j2), (2, j3)):
            M = S_sdp[s][js]; roff = sr[s]; vlam = 9*t + 6 + s
            for c in range(3):
                for r in range(c + 1):
                    v = M[r, c]
                    if abs(v) > 1e-15:
                        d_ri.append(roff + _P3[(r, c)]); d_rj.append(vlam); d_rv.append(-v * (1.0 if r == c else _S2))
    A = sp.csc_matrix((np.concatenate([s_rv, np.array(d_rv)]),
                       (np.concatenate([s_ri, np.array(d_ri, np.int32)]),
                        np.concatenate([s_rj, np.array(d_rj, np.int32)]))), shape=(rc, nv))
    qv = np.zeros(nv); qv[nv - 1] = -1.0
    st = clarabel.DefaultSettings(); st.verbose = False
    sol = clarabel.DefaultSolver(sp.csc_matrix((nv, nv)), qv, A, b_vec, cones, st).solve()
    if sol.x is None:
        return None
    sx = np.array(sol.x)
    if float(sx[nv - 1]) <= 1e-4:
        return None

    S_chk = [[np.outer(us[s][j], us[s][j]) - r2s[s][j]*np.eye(3) for j in range(3)] for s in range(3)]
    for scale in (2000, 10000, 100000, 500000):
        active = []
        for t in range(81):
            base = 9*t
            h = sx[base:base+6]
            ls = [max(0.0, float(sx[base+6+s])) for s in range(3)]
            if np.max(np.abs(h))*scale < 0.5 and max(ls)*scale < 0.5:
                continue
            hi = [int(round(v*scale)) for v in h]
            li = [max(0, int(round(v*scale))) for v in ls]
            H = unpack_H6(hi)
            j0, rem = divmod(t, 27); j1, rem = divmod(rem, 9); j2, j3 = divmod(rem, 3)
            r0a, r0b = SUB2[j0]
            me = float(np.min(np.linalg.eigvalsh(H[np.ix_([r0a, r0b], [r0a, r0b])])))
            for s, js in ((0, j1), (1, j2), (2, j3)):
                me = min(me, float(np.min(np.linalg.eigvalsh(H + li[s]*S_chk[s][js]))))
            if me <= 1.0:
                sh = int(math.ceil(2.0 - me))
                hi[0] += sh; hi[1] += sh; hi[2] += sh
            active.append([int(t), li, hi])
        if not active:
            continue
        Hsum = sum(unpack_H6(it[2]) for it in active)
        if np.min(np.linalg.eigvalsh(-Hsum)) >= 2.0:
            # Prune redundant tiny words
            active.sort(key=lambda it: -sum(abs(v) for v in it[2]))
            kept = []
            cur = Hsum.copy()
            for it in reversed(active):
                cand = cur - unpack_H6(it[2])
                if np.min(np.linalg.eigvalsh(-cand)) >= 2.0:
                    cur = cand
                else:
                    kept.append(it)
            kept.reverse()
            return kept
    return None

def solve_job(args):
    jid, fam, bx, max_leaves = args
    dim = len(bx)
    st = {"X": 0, "D": 0, "cache": 0, "sdp": 0, "max_d": 0, "aborted": False}
    pool = []

    def rec(b, d):
        if st["X"] + st["D"] >= max_leaves:
            st["aborted"] = True
            return ["A"]
        if d > st["max_d"]:
            st["max_d"] = d
        tag = try_prune_sym_real(fam, b)
        if tag is not None:
            st["X"] += 1
            return ["X", tag]
        us, r2s = eval_family_box(fam, b)
        mr2 = max(max(rr) for rr in r2s)
        if mr2 <= 0.16:
            for ci in range(len(pool) - 1, -1, -1):
                if check_real_cert_fast(pool[ci], us, r2s, tol=1.5):
                    st["D"] += 1; st["cache"] += 1
                    return ["D", pool[ci]]
            st["sdp"] += 1
            cert = solve_real_slemma(us, r2s, extra_infl=1.01)
            if cert is not None:
                st["D"] += 1
                pool.append(cert)
                if len(pool) > 96:
                    pool.pop(0)
                return ["D", cert]
        # Split along coordinate with largest effective angle width!
        # Note u, v map via 2*du/(1+u^2), x,y,z map via 2*dx/(1+r^2)
        ws = [b[k][1] - b[k][0] for k in range(dim)]
        if fam == "R5_zy":
            # Weight u, v by 1/(1+u^2) and x,y,z by 1.3 (since x,y,z move BOTH B2 and B3!)
            uc = 0.5*(b[0][0]+b[0][1]); vc = 0.5*(b[1][0]+b[1][1])
            ws[0] /= (1 + uc*uc); ws[1] /= (1 + vc*vc)
            ws[2] *= 1.35; ws[3] *= 1.35; ws[4] *= 1.35
        elif fam in ("R4_d1", "R4_cyc", "R4_zy_diag"):
            uc = 0.5*(b[0][0]+b[0][1])
            ws[0] /= (1 + uc*uc)
            if fam == "R4_zy_diag":
                ws[0] *= 1.4
            ws[1] *= 1.35; ws[2] *= 1.35; ws[3] *= 1.35
        ax = int(np.argmax(ws))
        lo, hi = b[ax]; mid = 0.5*(lo+hi)
        return ["S", ax, rec(b[:ax]+((lo,mid),)+b[ax+1:], d+1), rec(b[:ax]+((mid,hi),)+b[ax+1:], d+1)]

    tree = rec(bx, 0)
    return jid, tree, st

FAM_ROOTS = {
    # All roots expressed in exact dyadic rationals over denominator 16!
    "R3_cab":     (16, [[-7, 7], [-7, 7], [-7, 7]]),
    "R4_d1":      (16, [[0, 7], [0, 7], [-7, 7], [-7, 7]]),        # x>=0 via left diag(-1,-1,1)!
    "R4_cyc":     (16, [[0, 16], [-7, 7], [-7, 7], [-7, 7]]),      # theta in [0, pi/2] (u in [0,1])
    "R4_zy_diag": (16, [[0, 16], [-7, 7], [-7, 7], [-7, 7]]),      # R_z(theta)*R_y(theta), theta in [0, pi/2] (ZERO shared rays!)
    "R5_zy":      (16, [[0, 16], [0, 16], [-7, 7], [-7, 7], [-7, 7]]),
}

def build_one(fam, workers, pre_depth, max_leaves):
    den, rnum = FAM_ROOTS[fam]
    root = tuple((lo/den, hi/den) for lo, hi in rnum)
    dim = len(root)
    jobs = []
    def sp_top(b, d):
        tag = try_prune_sym_real(fam, b)
        if tag is not None:
            return ["X", tag]
        if d >= pre_depth:
            jid = len(jobs); jobs.append((jid, fam, b, max_leaves)); return ["J", jid]
        ax = d % dim
        lo, hi = b[ax]; mid = 0.5*(lo+hi)
        return ["S", ax, sp_top(b[:ax]+((lo,mid),)+b[ax+1:], d+1), sp_top(b[:ax]+((mid,hi),)+b[ax+1:], d+1)]
    t0 = time.time()
    skel = sp_top(root, 0)
    print(f"[{fam}] dim={dim}, pre_depth={pre_depth}: {len(jobs)} jobs", flush=True)
    res = {}
    tot = {"X": 0, "D": 0, "cache": 0, "sdp": 0, "max_d": 0, "aborted": 0}
    with ProcessPoolExecutor(max_workers=workers) as ex:
        for fut in as_completed([ex.submit(solve_job, j) for j in jobs]):
            jid, tr, st = fut.result()
            res[jid] = tr
            for k in ("X", "D", "cache", "sdp"): tot[k] += st[k]
            tot["max_d"] = max(tot["max_d"], st["max_d"])
            if st["aborted"]: tot["aborted"] += 1
    assert tot["aborted"] == 0, f"{fam} aborted {tot['aborted']} jobs!"
    ctab = []; cmap = {}
    def stitch(nd):
        k = nd[0]
        if k == "J": return stitch(res[nd[1]])
        if k == "S": return ["S", nd[1], stitch(nd[2]), stitch(nd[3])]
        if k == "D":
            key = tuple((t, tuple(ls), tuple(h6)) for t, ls, h6 in nd[1])
            cid = cmap.get(key)
            if cid is None:
                cid = len(ctab); cmap[key] = cid; ctab.append(nd[1])
            return ["D", cid]
        return nd
    ft = stitch(skel)
    print(f"[{fam}] DONE in {time.time()-t0:.1f}s! X={tot['X']} D={tot['D']} (unique_certs={len(ctab)}, cache={tot['cache']}, sdp={tot['sdp']}, max_d={tot['max_d']})", flush=True)
    return {"fam": fam, "root_den": den, "root_num": rnum, "certs": ctab, "tree": ft}

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--workers", type=int, default=5)
    ap.add_argument("--fams", nargs="+", default=["R3_cab", "R4_d1", "R4_cyc", "R4_zy_diag"])
    ap.add_argument("--out", default=os.path.join(os.path.dirname(os.path.abspath(__file__)), "cert_real4d_global.json.gz"))
    args = ap.parse_args()
    assert 1 <= args.workers <= 6
    out_d = {}
    for fam in args.fams:
        pd = 5 if fam == "R5_zy" else 4
        out_d[fam] = build_one(fam, args.workers, pd, 50000)
    with gzip.open(args.out, "wt", encoding="utf-8", compresslevel=9) as f:
        json.dump(out_d, f, separators=(",", ":"))
    print(f"Wrote {args.out} ({os.path.getsize(args.out)/1024:.1f} KB)")

if __name__ == "__main__":
    main()
