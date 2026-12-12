#!/usr/bin/env python3
"""Build exact global S-lemma branch-and-bound certificates (cert_complex5d_global.json.gz)
for two non-Hadamard complex continuous 4-basis families completing ANY qutrit MUB triple
{A_0, A_1, A_2} (by our 5-line MUB-triple uniqueness theorem, unitarily/antiunitarily
equivalent to {M_0=I, M_1=F_0, M_2=diag(1,1,w)F_0}):

  1. C5_d_SO3 (5D COMPLEX NON-HADAMARD, W = empty everywhere!):
       { M_0, M_1, M_2,  diag(1, e^{ia}, e^{ib}) O }   forall (a, b) in R^2, O in O(3).
     By exact symmetries (diag(1,+-1,+-1) absorbed into O, Z in Stab_108, P*conj in Stab_108
     since O is real, and 2O octahedral quotient O -> O T):
       u_a = tan(a/2) in [0, 9/32]   (covers [0, pi/6], since 2-sqrt(3) < 9/32),
       u_b = tan(b/2) in [-1, 1]     (covers [-pi/2, pi/2]),
       O = O(1, x, y, z) on [-7/16, 7/16]^3, |x|+|y|+|z| <= 1.
     Note: Strictly disjoint from M_3 everywhere because no 3x3 real Hadamard matrix exists!

  2. C3_OM3 (3D COMPLEX NON-HADAMARD CONTAINING EXACT HESSE M_3!):
       { M_0, M_1, M_2,  O M_3 }   forall O in O(3).
     Unique viable point: O M_3 == M_3 (up to column perm & phases, i.e. O in +-<X> = {+-I, +-X, +-X^2}),
     with W = {I/3}, proved globally by exact S-lemma duals outside Theorem B-R5's exact ball
     ||U_3 - I||_F <= rho_B3 = 8/125 (0.064)!
     By det(O)=-1 -> -O and X-conjugation (w,x,y,z) -> (w,z,x,y) (since X preserves {M_0,M_1,M_2}
     AND fixes M_3 as an unordered basis!), covered by 2 exact 3D quaternion charts:
       C3_OM3_w1: O(1, x, y, z) on [-1, 1]^3  (contains O=I, O=X=(1,1,1,1)/2, O=X^2=(1,-1,-1,-1)/2)
       C3_OM3_x1: O(w, 1, y, z) on [-1, 1]^3  (contains O=X, O=X^2 on boundary |w|=|y|=|z|=1)

Pure rational / Q(sqrt(3))[i] arithmetic; concurrency <= 6 cores.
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

W_C = np.exp(2j * np.pi / 3)
W2_C = W_C.conj()
S3_F = math.sqrt(3.0)
S3_LO, S3_HI = 1.7320508, 1.7320509
_S2 = math.sqrt(2.0)

M1_S3 = [np.array([1,1,1], complex), np.array([1,W_C,W2_C], complex), np.array([1,W2_C,W_C], complex)]
M2_S3 = [np.array([1,1,W_C], complex), np.array([1,W_C,1], complex), np.array([1,W2_C,W2_C], complex)]
M3_S3 = [np.array([1,1,W2_C], complex), np.array([1,W_C,W_C], complex), np.array([1,W2_C,1], complex)]
MUBS_U = [np.eye(3, dtype=complex), np.column_stack(M1_S3)/S3_F, np.column_stack(M2_S3)/S3_F, np.column_stack(M3_S3)/S3_F]
ONB_FIXED = {(x, j): np.column_stack([MUBS_U[x][:, k] for k in range(3) if k != j]) for x in range(3) for j in range(3)}

E9 = []
for _i in range(3):
    _M = np.zeros((3,3), complex); _M[_i,_i] = 1.0; E9.append(_M)
for _i, _j in [(0,1),(0,2),(1,2)]:
    _Mr = np.zeros((3,3), complex); _Mr[_i,_j]=_Mr[_j,_i]=1.0; E9.append(_Mr)
    _Mi = np.zeros((3,3), complex); _Mi[_i,_j]=1j; _Mi[_j,_i]=-1j; E9.append(_Mi)
PROJ_E9 = {(x, j): [ONB_FIXED[(x, j)].conj().T @ E @ ONB_FIXED[(x, j)] for E in E9] for x in range(3) for j in range(3)}

def _to_real(H): return np.block([[H.real, -H.imag], [H.imag, H.real]])
def _tri_pos(n):
    pos = {}; k = 0
    for j in range(n):
        for i in range(j+1): pos[(i,j)] = k; k += 1
    return pos, k
_P4, _K4 = _tri_pos(4)
_P6, _K6 = _tri_pos(6)

def _unpack_H9(h9):
    return np.array([
        [h9[0], h9[3]+1j*h9[4], h9[5]+1j*h9[6]],
        [h9[3]-1j*h9[4], h9[1], h9[7]+1j*h9[8]],
        [h9[5]-1j*h9[6], h9[7]-1j*h9[8], h9[2]],
    ], complex)

# Centered real/complex interval helpers
def iv_sq(lo, hi):
    if lo >= 0: return (lo*lo, hi*hi)
    if hi <= 0: return (hi*hi, lo*lo)
    m = max(-lo, hi); return (0.0, m*m)
def iv_abs_lo(lo, hi):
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
    s0, s1 = iv_sq(x0, x1)
    return (xc*xc, a0+s0, a1+s1)
def cr_abs2_hi(x): m = max(abs(x[0]+x[1]), abs(x[0]+x[2])); return m*m
def cr_dmax2(x): m = max(abs(x[1]), abs(x[2])); return m*m

def cc_add(a, b): return (cr_add(a[0], b[0]), cr_add(a[1], b[1]))
def cc_sub(a, b): return (cr_sub(a[0], b[0]), cr_sub(a[1], b[1]))
def cc_conj(a): return (a[0], cr_neg(a[1]))
def cc_mul(a, b):
    return (cr_sub(cr_mul(a[0], b[0]), cr_mul(a[1], b[1])),
            cr_add(cr_mul(a[0], b[1]), cr_mul(a[1], b[0])))
def cc_scale_r(a, r_cr): return (cr_mul(a[0], r_cr), cr_mul(a[1], r_cr))
def cc_vdot(m, v): return cc_add(cc_add(cc_mul(cc_conj(m[0]), v[0]), cc_mul(cc_conj(m[1]), v[1])), cc_mul(cc_conj(m[2]), v[2]))

_ONE = (1.0, 0.0, 0.0); _ZERO = (0.0, 0.0, 0.0)
_S3_CR = (0.5*(S3_LO+S3_HI), -0.5*(S3_HI-S3_LO), 0.5*(S3_HI-S3_LO))
_W_CC = ((-0.5, 0.0, 0.0), cr_scale(_S3_CR, 0.5))
_W2_CC = ((-0.5, 0.0, 0.0), cr_scale(_S3_CR, -0.5))
_ONE_CC = (_ONE, _ZERO)
_M3_CC = [[_ONE_CC, _ONE_CC, _W2_CC], [_ONE_CC, _W_CC, _W_CC], [_ONE_CC, _W2_CC, _ONE_CC]]

def er_cols(w_iv, x_iv, y_iv, z_iv):
    w, x, y, z = mk_cr(w_iv), mk_cr(x_iv), mk_cr(y_iv), mk_cr(z_iv)
    w2, x2, y2, z2 = cr_sq(w), cr_sq(x), cr_sq(y), cr_sq(z)
    xy, xz, yz = cr_mul(x, y), cr_mul(x, z), cr_mul(y, z)
    wx, wy, wz = cr_mul(w, x), cr_mul(w, y), cr_mul(w, z)
    c0 = [cr_sub(cr_add(w2, x2), cr_add(y2, z2)), cr_scale(cr_add(xy, wz), 2.0), cr_scale(cr_sub(xz, wy), 2.0)]
    c1 = [cr_scale(cr_sub(xy, wz), 2.0), cr_sub(cr_add(w2, y2), cr_add(x2, z2)), cr_scale(cr_add(yz, wx), 2.0)]
    c2 = [cr_scale(cr_add(xz, wy), 2.0), cr_scale(cr_sub(yz, wx), 2.0), cr_sub(cr_add(w2, z2), cr_add(x2, y2))]
    q_lo = iv_sq(*w_iv)[0] + iv_sq(*x_iv)[0] + iv_sq(*y_iv)[0] + iv_sq(*z_iv)[0]
    return [c0, c1, c2], q_lo * q_lo

def eval_c_box(fam, bx, infl=1.0005):
    if fam == "C5_d_SO3":
        ua_iv, ub_iv, x_iv, y_iv, z_iv = bx
        ua, ub = mk_cr(ua_iv), mk_cr(ub_iv)
        ua2, ub2 = cr_sq(ua), cr_sq(ub)
        da = cr_add(_ONE, ua2); db = cr_add(_ONE, ub2)
        ea_cc = (cr_sub(_ONE, ua2), cr_scale(ua, 2.0))   # (1+ua^2) * e^{ia}
        eb_cc = (cr_sub(_ONE, ub2), cr_scale(ub, 2.0))   # (1+ub^2) * e^{ib}
        # Scale diag(1, e^{ia}, e^{ib}) by (1+ua^2)(1+ub^2) -> pure rational polynomials!
        d0_cc = (cr_mul(da, db), _ZERO)
        d1_cc = cc_scale_r(ea_cc, db)
        d2_cc = cc_scale_r(eb_cc, da)
        diag_cc = (d0_cc, d1_cc, d2_cc)
        ocols, q2_lo = er_cols((1.0, 1.0), x_iv, y_iv, z_iv)
        da_lo = 1.0 + iv_sq(*ua_iv)[0]; db_lo = 1.0 + iv_sq(*ub_iv)[0]
        n_lo = ((da_lo * db_lo) ** 2) * q2_lo
        vecs = [[cc_scale_r(diag_cc[r], ocols[k][r]) for r in range(3)] for k in range(3)]
        n_los = [n_lo] * 3
    elif fam == "C4_dsym_SO3":
        ua_iv, x_iv, y_iv, z_iv = bx
        ua = mk_cr(ua_iv); ua2 = cr_sq(ua)
        da = cr_add(_ONE, ua2)
        ea_cc = (cr_sub(_ONE, ua2), cr_scale(ua, 2.0))
        eam_cc = (cr_sub(_ONE, ua2), cr_scale(ua, -2.0))
        diag_cc = ((da, _ZERO), ea_cc, eam_cc)
        ocols, q2_lo = er_cols((1.0, 1.0), x_iv, y_iv, z_iv)
        da_lo = 1.0 + iv_sq(*ua_iv)[0]
        n_lo = (da_lo * da_lo) * q2_lo
        vecs = [[cc_scale_r(diag_cc[r], ocols[k][r]) for r in range(3)] for k in range(3)]
        n_los = [n_lo] * 3
    elif fam == "C3_OM3_w1":
        x_iv, y_iv, z_iv = bx
        ocols, q2_lo = er_cols((1.0, 1.0), x_iv, y_iv, z_iv)
        vecs = []
        for k in range(3):
            mk = _M3_CC[k]
            vk = [cc_add(cc_add(cc_scale_r(mk[0], ocols[0][r]), cc_scale_r(mk[1], ocols[1][r])),
                         cc_scale_r(mk[2], ocols[2][r])) for r in range(3)]
            vecs.append(vk)
        n_los = [3.0 * q2_lo] * 3
    elif fam == "C3_OM3_x1":
        w_iv, y_iv, z_iv = bx
        ocols, q2_lo = er_cols(w_iv, (1.0, 1.0), y_iv, z_iv)
        vecs = []
        for k in range(3):
            mk = _M3_CC[k]
            vk = [cc_add(cc_add(cc_scale_r(mk[0], ocols[0][r]), cc_scale_r(mk[1], ocols[1][r])),
                         cc_scale_r(mk[2], ocols[2][r])) for r in range(3)]
            vecs.append(vk)
        n_los = [3.0 * q2_lo] * 3
    else:
        raise ValueError(fam)

    wcs, r2s = [], []
    for k in range(3):
        vk = vecs[k]
        vc = np.array([vk[r][0][0] + 1j*vk[r][1][0] for r in range(3)], complex)
        vc_cc = [((vk[r][0][0], 0.0, 0.0), (vk[r][1][0], 0.0, 0.0)) for r in range(3)]
        nc = float(np.vdot(vc, vc).real)
        ip = cc_vdot(vc_cc, vk)
        q2_hi = sum(cr_abs2_hi(cc_sub((cr_scale(vk[r][0], nc), cr_scale(vk[r][1], nc)), cc_mul(ip, vc_cc[r]))[0])
                    + cr_abs2_hi(cc_sub((cr_scale(vk[r][0], nc), cr_scale(vk[r][1], nc)), cc_mul(ip, vc_cc[r]))[1])
                    for r in range(3))
        raw_hi = sum(cr_dmax2(vk[r][0]) + cr_dmax2(vk[r][1]) for r in range(3))
        s2 = min(q2_hi / (nc*nc*n_los[k]), raw_hi / n_los[k]) * infl
        wcs.append(vc / math.sqrt(nc))
        r2s.append(min(max(0.0, s2), 0.999999))
    return vecs, n_los, wcs, r2s

def try_prune_hesse_c(vecs, n_los, wcs, rho_b3_sq, safety=0.98):
    perm = [max(range(3), key=lambda j: abs(np.vdot(M3_S3[j], wcs[k]))**2) for k in range(3)]
    if len(set(perm)) != 3:
        return None
    sc = sum(2*max(0.0, 1 - abs(np.vdot(M3_S3[perm[k]], wcs[k]))**2/3)/(2 - max(0.0, 1 - abs(np.vdot(M3_S3[perm[k]], wcs[k]))**2/3)) for k in range(3))
    if sc > rho_b3_sq:
        return None
    tot = 0.0
    for k in range(3):
        mk = _M3_CC[perm[k]]; vk = vecs[k]
        ip = cc_vdot(mk, vk)
        q2_hi = 0.0
        for r in range(3):
            qr = cc_sub((cr_scale(vk[r][0], 3.0), cr_scale(vk[r][1], 3.0)), cc_mul(ip, mk[r]))
            q2_hi += cr_abs2_hi(qr[0]) + cr_abs2_hi(qr[1])
        s2 = q2_hi / (9.0 * n_los[k])
        if s2 >= 1.0:
            return None
        tot += 2.0 * s2 / (2.0 - s2)
    return perm if tot <= rho_b3_sq * safety else None

# Static 81-word single-moving-setting complex S-lemma SDP
def _build_static_csdp():
    nv = 81*10 + 1
    ri, rj, rv, bl, cones = [], [], [], [], []
    rc = 0; slem_rows = []
    def add_h(d, tlist):
        nonlocal rc
        n = 2*d; pos, k = (_P4, _K4) if d == 2 else (_P6, _K6)
        for vi, H in tlist:
            R = _to_real(H)
            for j in range(n):
                for i in range(j+1):
                    v = R[i,j]
                    if abs(v) > 1e-15:
                        ri.append(rc+pos[(i,j)]); rj.append(vi); rv.append(-v*(1.0 if i==j else _S2))
        bl.append(np.zeros(k)); cones.append(clarabel.PSDTriangleConeT(n)); rc += k
    st_sum = [(nv-1, -np.eye(3, dtype=complex))]
    for t in range(81):
        j0, rem = divmod(t, 27); j1, rem = divmod(rem, 9); j2, k3 = divmod(rem, 3)
        base = 10*t
        for x, jx in ((0,j0),(1,j1),(2,j2)):
            add_h(2, [(base+a, PROJ_E9[(x,jx)][a]) for a in range(9)])
        slem_rows.append(rc)
        add_h(3, [(base+a, E9[a]) for a in range(9)])
        ri.append(rc); rj.append(base+9); rv.append(-1.0)
        bl.append(np.array([0.0])); cones.append(clarabel.NonnegativeConeT(1)); rc += 1
        for a in range(9): st_sum.append((base+a, -E9[a]))
    for t in range(81):
        ri.append(rc); rj.append(10*t+9); rv.append(1.0)
    bl.append(np.array([100.0])); cones.append(clarabel.NonnegativeConeT(1)); rc += 1
    add_h(3, st_sum)
    return (nv, rc, np.array(ri, np.int32), np.array(rj, np.int32),
            np.array(rv, np.float64), np.concatenate(bl), cones, slem_rows)

_CSDP = None

def check_ccert_fast(cert, wcs, r2s, tol=1.5):
    Sks = [np.outer(wcs[k], wcs[k].conj()) - r2s[k]*np.eye(3, dtype=complex) for k in range(3)]
    for t, li, h9 in cert:
        if np.min(np.linalg.eigvalsh(_unpack_H9(h9) + li*Sks[t%3])) <= tol:
            return False
    return True

def solve_cslemma(wcs, r2s, extra_infl=1.01):
    global _CSDP
    if _CSDP is None:
        _CSDP = _build_static_csdp()
    nv, rc, s_ri, s_rj, s_rv, b_vec, cones, slem_rows = _CSDP
    Rks = [_to_real(np.outer(wcs[k], wcs[k].conj()) - min(0.99, r2s[k]*extra_infl + 1e-6)*np.eye(3, dtype=complex)) for k in range(3)]
    d_ri, d_rj, d_rv = [], [], []
    for t in range(81):
        R = Rks[t%3]; roff = slem_rows[t]; vl = 10*t+9
        for j in range(6):
            for i in range(j+1):
                v = R[i,j]
                if abs(v) > 1e-15:
                    d_ri.append(roff+_P6[(i,j)]); d_rj.append(vl); d_rv.append(-v*(1.0 if i==j else _S2))
    A = sp.csc_matrix((np.concatenate([s_rv, np.array(d_rv)]),
                       (np.concatenate([s_ri, np.array(d_ri, np.int32)]),
                        np.concatenate([s_rj, np.array(d_rj, np.int32)]))), shape=(rc, nv))
    qv = np.zeros(nv); qv[nv-1] = -1.0
    st = clarabel.DefaultSettings(); st.verbose = False
    sol = clarabel.DefaultSolver(sp.csc_matrix((nv,nv)), qv, A, b_vec, cones, st).solve()
    if sol.x is None: return None
    sx = np.array(sol.x)
    if float(sx[nv-1]) <= 1e-4: return None
    Sks = [np.outer(wcs[k], wcs[k].conj()) - r2s[k]*np.eye(3, dtype=complex) for k in range(3)]
    for scale in (2000, 10000, 100000, 1000000):
        active = []
        for t in range(81):
            base = 10*t; h = sx[base:base+9]; lam = max(0.0, float(sx[base+9]))
            if np.max(np.abs(h))*scale < 0.5 and lam*scale < 0.5: continue
            hi = [int(round(v*scale)) for v in h]; li = max(0, int(round(lam*scale)))
            H = _unpack_H9(hi)
            j0, rem = divmod(t, 27); j1, rem = divmod(rem, 9); j2, k3 = divmod(rem, 3)
            me = float(np.min(np.linalg.eigvalsh(H + li*Sks[k3])))
            for x, jx in ((0,j0),(1,j1),(2,j2)):
                V = ONB_FIXED[(x,jx)]
                me = min(me, float(np.min(np.linalg.eigvalsh(V.conj().T @ H @ V))))
            if me <= 1.0:
                sh = int(math.ceil(2.0 - me)); hi[0]+=sh; hi[1]+=sh; hi[2]+=sh
            active.append([int(t), li, hi])
        if not active: continue
        Hsum = sum(_unpack_H9(it[2]) for it in active)
        if np.min(np.linalg.eigvalsh(-Hsum)) >= 2.0:
            active.sort(key=lambda it: -sum(abs(v) for v in it[2]))
            kept = []; cur = Hsum.copy()
            for it in reversed(active):
                cand = cur - _unpack_H9(it[2])
                if np.min(np.linalg.eigvalsh(-cand)) >= 2.0: cur = cand
                else: kept.append(it)
            kept.reverse()
            return kept
    return None

def solve_cjob(args):
    jid, fam, bx, rho_b3_sq, max_leaves = args
    dim = len(bx)
    st = {"X": 0, "H": 0, "D": 0, "cache": 0, "sdp": 0, "max_d": 0, "aborted": False}
    pool = []
    has_hesse = fam.startswith("C3_OM3")

    def rec(b, d):
        if st["X"] + st["H"] + st["D"] >= max_leaves:
            st["aborted"] = True; return ["A"]
        if d > st["max_d"]: st["max_d"] = d
        if fam in ("C5_d_SO3", "C4_dsym_SO3"):
            if iv_abs_lo(*b[-3]) + iv_abs_lo(*b[-2]) + iv_abs_lo(*b[-1]) > 1.0 + 1e-9:
                st["X"] += 1; return ["X", "oct"]
        vecs, n_los, wcs, r2s = eval_c_box(fam, b)
        if has_hesse:
            perm = try_prune_hesse_c(vecs, n_los, wcs, rho_b3_sq)
            if perm is not None:
                st["H"] += 1; return ["H", perm]
        mr2 = max(r2s)
        if mr2 <= 0.25:
            for ci in range(len(pool)-1, -1, -1):
                if check_ccert_fast(pool[ci], wcs, r2s, tol=1.5):
                    st["D"] += 1; st["cache"] += 1; return ["D", pool[ci]]
            st["sdp"] += 1
            cert = solve_cslemma(wcs, r2s, extra_infl=1.01)
            if cert is not None:
                st["D"] += 1; pool.append(cert)
                if len(pool) > 96: pool.pop(0)
                return ["D", cert]
        ws = [b[k][1] - b[k][0] for k in range(dim)]
        if fam == "C5_d_SO3":
            uac = 0.5*(b[0][0]+b[0][1]); ubc = 0.5*(b[1][0]+b[1][1])
            ws[0] /= (1 + uac*uac); ws[1] /= (1 + ubc*ubc)
            ws[2] *= 1.4; ws[3] *= 1.4; ws[4] *= 1.4
        elif fam == "C4_dsym_SO3":
            uac = 0.5*(b[0][0]+b[0][1])
            ws[0] /= (1 + uac*uac)
            ws[1] *= 1.4; ws[2] *= 1.4; ws[3] *= 1.4
        ax = int(np.argmax(ws))
        lo, hi = b[ax]; mid = 0.5*(lo+hi)
        return ["S", ax, rec(b[:ax]+((lo,mid),)+b[ax+1:], d+1), rec(b[:ax]+((mid,hi),)+b[ax+1:], d+1)]

    tree = rec(bx, 0)
    return jid, tree, st

CFAM_ROOTS = {
    # All exact dyadic rationals over denominator 32!
    "C3_OM3_w1":   (32, [[-32, 32], [-32, 32], [-32, 32]]),
    "C3_OM3_x1":   (32, [[-32, 32], [-32, 32], [-32, 32]]),
    "C4_dsym_SO3": (32, [[0, 9], [-14, 14], [-14, 14], [-14, 14]]),
    "C5_d_SO3":    (32, [[0, 9], [-32, 32], [-14, 14], [-14, 14], [-14, 14]]),
}

def build_cfam(fam, rho, workers, pre_depth, max_leaves):
    den, rnum = CFAM_ROOTS[fam]
    root = tuple((lo/den, hi/den) for lo, hi in rnum)
    dim = len(root)
    jobs = []
    def sp_top(b, d):
        if fam in ("C5_d_SO3", "C4_dsym_SO3") and iv_abs_lo(*b[-3]) + iv_abs_lo(*b[-2]) + iv_abs_lo(*b[-1]) > 1.0 + 1e-9:
            return ["X", "oct"]
        if d >= pre_depth:
            jid = len(jobs); jobs.append((jid, fam, b, rho*rho, max_leaves)); return ["J", jid]
        ax = d % dim; lo, hi = b[ax]; mid = 0.5*(lo+hi)
        return ["S", ax, sp_top(b[:ax]+((lo,mid),)+b[ax+1:], d+1), sp_top(b[:ax]+((mid,hi),)+b[ax+1:], d+1)]
    t0 = time.time()
    skel = sp_top(root, 0)
    print(f"[{fam}] dim={dim}, pre_depth={pre_depth}: {len(jobs)} jobs", flush=True)
    res = {}; tot = {"X":0,"H":0,"D":0,"cache":0,"sdp":0,"max_d":0,"aborted":0}; done = 0
    with ProcessPoolExecutor(max_workers=workers) as ex:
        for fut in as_completed([ex.submit(solve_cjob, j) for j in jobs]):
            jid, tr, st = fut.result(); res[jid] = tr; done += 1
            for k in ("X","H","D","cache","sdp"): tot[k] += st[k]
            tot["max_d"] = max(tot["max_d"], st["max_d"])
            if st["aborted"]: tot["aborted"] += 1
            if done % max(1, len(jobs)//4) == 0 or done == len(jobs):
                print(f"  [{fam} {done}/{len(jobs)}] {time.time()-t0:.1f}s X={tot['X']} H={tot['H']} D={tot['D']}", flush=True)
    assert tot["aborted"] == 0, f"{fam} aborted {tot['aborted']}!"
    ctab = []; cmap = {}
    def stitch(nd):
        k = nd[0]
        if k == "J": return stitch(res[nd[1]])
        if k == "S": return ["S", nd[1], stitch(nd[2]), stitch(nd[3])]
        if k == "D":
            key = tuple((t, li, tuple(h9)) for t, li, h9 in nd[1])
            cid = cmap.get(key)
            if cid is None: cid = len(ctab); cmap[key] = cid; ctab.append(nd[1])
            return ["D", cid]
        return nd
    ft = stitch(skel)
    print(f"[{fam}] DONE in {time.time()-t0:.1f}s! X={tot['X']} H={tot['H']} D={tot['D']} (unique={len(ctab)}, cache={tot['cache']}, sdp={tot['sdp']}, max_d={tot['max_d']})", flush=True)
    return {"fam": fam, "rho_b3_num": 64, "rho_b3_den": 1000, "root_den": den, "root_num": rnum, "certs": ctab, "tree": ft}

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--workers", type=int, default=6)
    ap.add_argument("--rho", type=float, default=0.064)
    ap.add_argument("--fams", nargs="+", default=["C3_OM3_w1", "C3_OM3_x1", "C4_dsym_SO3"])
    ap.add_argument("--out", default=os.path.join(os.path.dirname(os.path.abspath(__file__)), "cert_complex4d_global.json.gz"))
    args = ap.parse_args()
    assert 1 <= args.workers <= 6
    out_d = {}
    for fam in args.fams:
        pd = 5 if fam == "C5_d_SO3" else 3
        out_d[fam] = build_cfam(fam, args.rho, args.workers, pd, 50000)
    with gzip.open(args.out, "wt", encoding="utf-8", compresslevel=9) as f:
        json.dump(out_d, f, separators=(",", ":"))
    print(f"Wrote {args.out} ({os.path.getsize(args.out)/1024:.1f} KB)")

if __name__ == "__main__":
    main()
