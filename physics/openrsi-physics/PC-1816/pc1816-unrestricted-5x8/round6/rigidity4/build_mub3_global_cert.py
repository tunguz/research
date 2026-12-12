#!/usr/bin/env python3
"""Build exact global S-lemma branch-and-bound certificates for qutrit MUB-triple
completions {M_0, M_1, M_2, B_3} (connected to Theorem B-R6's exact widened 6D
Hesse radius rho_B3 = 13/100 = 0.1300!):

  1. C5_d_SO3 (5D COMPLEX NON-HADAMARD, W = empty everywhere!):
       { M_0, M_1, M_2,  diag(1, e^{ia}, e^{ib}) O }   forall (a, b) in R^2, O in O(3).
     Exact root (den = 32): u_a in [0, 9/32], u_b in [-1, 1],
                            (x, y, z) in [-7/16, 7/16]^3, |x|+|y|+|z| <= 1.

  2. C6_U3 (FULL 6D COMPLEX GLOBAL UNIQUENESS OVER ALL B_3 in U(3)!):
       { M_0, M_1, M_2,  B_3 }                         forall B_3 in U(3).
     Unique viable point: B_3 ~ M_3 (up to column perm & phases) at G = I_3 / 3!
     Exact 108-element stabilizer fundamental domain (Stab_108 x S_3 x U(1)^3, single
     nonsingular rational chart, ZERO trig, ZERO pi, contains ONLY 2 isolated M_3 pts!):
       v_0 = (1, z_1, z_2),  u_a = (-z_1^*, 1, 0),  u_b = (-z_2^*, -z_1 z_2^*, 1 + r_1),
       v_1 = u_a + zeta * u_b,  v_2 = -zeta^* * N * u_a + u_b,
       Root (den = 32): a_1 in [0, 1], b_1 in [0, 7/8], a_2, b_2, c, d in [-1, 1].
       Exact cuts: b_1^2 <= 3 a_1^2, r_1 <= 1, r_2 <= r_1, (c^2+d^2) N <= 1,
                   and all 27 overlaps |<r | v_k>|^2 / (||r||^2 ||v_k||^2) <= 1 / N.

  3. C5_d_OM3_{w1,x1} (optional 5D twin {M_0, M_1, M_2, diag(1,e^{ia},e^{ib}) O M_3}).

Uses optional untrusted generation-only C library slem_cache.so for fast dual-pool
scanning plus precomputed per-word sparse COO triples for top-24 active-subset Clarabel
SDPs (with automatic full-81 fallback). NEVER trusted by verify_mub3_global.py!
Supports deterministic per-job checkpointing (--ckpt-dir) and pilot mode (--pilot).
Concurrency <= 6 CPU cores; set RAYON_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1.
"""
import argparse
from concurrent.futures import ProcessPoolExecutor, as_completed
import ctypes
import gzip
import itertools
import json
import math
import os
import time
import numpy as np
import scipy.sparse as sp
import clarabel

HERE = os.path.dirname(os.path.abspath(__file__))
W_C = np.exp(2j * np.pi / 3)
W2_C = W_C.conj()
S3_F = math.sqrt(3.0)
S2_F = math.sqrt(2.0)
S3_LO, S3_HI = 1.7320508, 1.7320509

RAYS_9 = [
    (np.array([1,0,0], complex), 1.0),
    (np.array([0,1,0], complex), 1.0),
    (np.array([0,0,1], complex), 1.0),
    (np.array([1,1,1], complex), 3.0),
    (np.array([1,W_C,W2_C], complex), 3.0),
    (np.array([1,W2_C,W_C], complex), 3.0),
    (np.array([1,1,W_C], complex), 3.0),
    (np.array([1,W_C,1], complex), 3.0),
    (np.array([1,W2_C,W2_C], complex), 3.0),
]
M3_S3 = [np.array([1,1,W2_C], complex), np.array([1,W_C,W_C], complex), np.array([1,W2_C,1], complex)]
MUBS_U = [
    np.eye(3, dtype=complex),
    np.column_stack([r[0] for r in RAYS_9[3:6]]) / S3_F,
    np.column_stack([r[0] for r in RAYS_9[6:9]]) / S3_F,
]
ONB_FIXED = {(x, j): np.column_stack([MUBS_U[x][:, k] for k in range(3) if k != j])
             for x in range(3) for j in range(3)}

E9 = []
for _i in range(3):
    _M = np.zeros((3,3), complex); _M[_i,_i] = 1.0; E9.append(_M)
for _i, _j in [(0,1),(0,2),(1,2)]:
    _Mr = np.zeros((3,3), complex); _Mr[_i,_j] = _Mr[_j,_i] = 1.0; E9.append(_Mr)
    _Mi = np.zeros((3,3), complex); _Mi[_i,_j] = 1j; _Mi[_j,_i] = -1j; E9.append(_Mi)
PROJ_E9 = {(x, j): [ONB_FIXED[(x, j)].conj().T @ E @ ONB_FIXED[(x, j)] for E in E9]
           for x in range(3) for j in range(3)}

def _to_real(H): return np.block([[H.real, -H.imag], [H.imag, H.real]])
def _tri_pos(n):
    pos = {}; k = 0
    for j in range(n):
        for i in range(j + 1): pos[(i, j)] = k; k += 1
    return pos, k

_P4, _K4 = _tri_pos(4)  # 10
_P6, _K6 = _tri_pos(6)  # 21

# Precompute sparse COO templates for each fixed (x, j) 2x2 Hermitian block (10 rows, 9 cols)
# and for the 3x3 Hermitian E9 block (21 rows, 9 cols)!
def _mat_coo(d, mats):
    n = 2 * d; pos = _P4 if d == 2 else _P6
    ri, rj, rv = [], [], []
    for vi, H in enumerate(mats):
        R = _to_real(H)
        for j in range(n):
            for i in range(j + 1):
                v = R[i, j]
                if abs(v) > 1e-15:
                    ri.append(pos[(i, j)]); rj.append(vi); rv.append(-v * (1.0 if i == j else S2_F))
    return np.array(ri, np.int32), np.array(rj, np.int32), np.array(rv, np.float64)

_FIX_COO = {(x, j): _mat_coo(2, PROJ_E9[(x, j)]) for x in range(3) for j in range(3)}
_E9_COO = _mat_coo(3, E9)
_NE9_COO = (_E9_COO[0], _E9_COO[1], -_E9_COO[2])
_NI3_COO = _mat_coo(3, [-np.eye(3, dtype=complex)])
# Precompute 2x2 Hermitian projection coefficients for fast rounding check (zero eigvalsh!)
_FIX_P2 = {}
for x in range(3):
    for j in range(3):
        V = ONB_FIXED[(x, j)]
        # (a00, a11, r01, i01) linear combo of h9
        C = np.zeros((4, 9), float)
        for a in range(9):
            M = V.conj().T @ E9[a] @ V
            C[0, a] = M[0, 0].real; C[1, a] = M[1, 1].real
            C[2, a] = M[0, 1].real; C[3, a] = M[0, 1].imag
        _FIX_P2[(x, j)] = C

# Fast C dual pool loader
class DualPool:
    def __init__(self, max_certs=4096):
        self.max_certs = max_certs
        self.certs = []  # list of raw cert lists [[t, li, h9], ...]
        self._offsets = [0]
        self._k3 = []
        self._data = []
        self._lib = None
        so_path = os.path.join(HERE, "slem_cache.so")
        if os.path.exists(so_path):
            try:
                lib = ctypes.CDLL(so_path)
                lib.scan_pool_hpd3.argtypes = [
                    ctypes.c_int,
                    ctypes.POINTER(ctypes.c_int32),
                    ctypes.POINTER(ctypes.c_int32),
                    ctypes.POINTER(ctypes.c_double),
                    ctypes.POINTER(ctypes.c_double),
                    ctypes.c_double,
                ]
                lib.scan_pool_hpd3.restype = ctypes.c_int
                self._lib = lib
            except OSError:
                self._lib = None
        self._dirty = True
        self._off_arr = None
        self._k3_arr = None
        self._dat_arr = None

    def add(self, cert):
        if len(self.certs) >= self.max_certs:
            # Drop oldest half to amortize rebuild cost
            keep = self.certs[self.max_certs // 2:]
            self.certs = []
            self._offsets = [0]; self._k3 = []; self._data = []
            for c in keep:
                self._append_raw(c)
        self._append_raw(cert)
        self._dirty = True

    def _append_raw(self, cert):
        self.certs.append(cert)
        for t, li, h9 in cert:
            self._k3.append(t % 3)
            self._data.extend((float(li), float(h9[0]), float(h9[1]), float(h9[2]),
                               float(h9[3]), float(h9[4]), float(h9[5]),
                               float(h9[6]), float(h9[7]), float(h9[8])))
        self._offsets.append(len(self._k3))

    def find(self, wcs, r2s, tol=2.0):
        n = len(self.certs)
        if n == 0:
            return None
        S27 = np.empty(27, dtype=np.float64)
        for k in range(3):
            w = wcs[k]; r2 = r2s[k]; off = 9 * k
            S27[off]   = (w[0].real*w[0].real + w[0].imag*w[0].imag) - r2
            S27[off+1] = (w[1].real*w[1].real + w[1].imag*w[1].imag) - r2
            S27[off+2] = (w[2].real*w[2].real + w[2].imag*w[2].imag) - r2
            p01 = w[0]*w[1].conj(); p02 = w[0]*w[2].conj(); p12 = w[1]*w[2].conj()
            S27[off+3] = p01.real; S27[off+4] = p01.imag
            S27[off+5] = p02.real; S27[off+6] = p02.imag
            S27[off+7] = p12.real; S27[off+8] = p12.imag
        if self._lib is not None:
            if self._dirty:
                self._off_arr = np.array(self._offsets, dtype=np.int32)
                self._k3_arr = np.array(self._k3, dtype=np.int32)
                self._dat_arr = np.array(self._data, dtype=np.float64)
                self._dirty = False
            idx = self._lib.scan_pool_hpd3(
                n,
                self._off_arr.ctypes.data_as(ctypes.POINTER(ctypes.c_int32)),
                self._k3_arr.ctypes.data_as(ctypes.POINTER(ctypes.c_int32)),
                self._dat_arr.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
                S27.ctypes.data_as(ctypes.POINTER(ctypes.c_double)),
                float(tol),
            )
            return self.certs[idx] if idx >= 0 else None
        # Pure-Python fallback
        for c in range(n - 1, -1, -1):
            ok = True
            for t, li, h in self.certs[c]:
                off = 9 * (t % 3)
                b0 = h[0] + li*S27[off] - tol
                if b0 <= 0.0: ok = False; break
                b1 = h[1] + li*S27[off+1] - tol
                r01 = h[3] + li*S27[off+3]; i01 = h[4] + li*S27[off+4]
                n01 = r01*r01 + i01*i01
                if b0*b1 - n01 <= 0.0: ok = False; break
                b2 = h[2] + li*S27[off+2] - tol
                if b2 <= 0.0: ok = False; break
                r02 = h[5] + li*S27[off+5]; i02 = h[6] + li*S27[off+6]
                r12 = h[7] + li*S27[off+7]; i12 = h[8] + li*S27[off+8]
                rt = (r01*r12 - i01*i12)*r02 + (r01*i12 + i01*r12)*i02
                if b0*b1*b2 + 2.0*rt - b0*(r12*r12+i12*i12) - b1*(r02*r02+i02*i02) - b2*n01 <= 0.0:
                    ok = False; break
            if ok: return self.certs[c]
        return None

def _min_eig_2x2(a, d, r, i):
    tr = a + d
    diff = a - d
    return 0.5 * (tr - math.sqrt(diff*diff + 4.0*(r*r + i*i)))

def _unpack_H9(h):
    return np.array([
        [h[0], h[3]+1j*h[4], h[5]+1j*h[6]],
        [h[3]-1j*h[4], h[1], h[7]+1j*h[8]],
        [h[5]-1j*h[6], h[7]-1j*h[8], h[2]],
    ], complex)

def solve_cslemma_words(wcs, r2s, words, extra_infl=1.025):
    """Fast vectorized-COO Clarabel complex S-lemma solver over given word subset."""
    m = len(words)
    nv = 10 * m + 1
    ri_l, rj_l, rv_l = [], [], []
    cones = []
    rc = 0
    # Precompute Rks COO (21 rows, 1 col) for k3 = 0,1,2
    rk_coo = []
    for k in range(3):
        M = np.outer(wcs[k], wcs[k].conj()) - min(0.99, r2s[k]*extra_infl + 1e-6) * np.eye(3, dtype=complex)
        rk_coo.append(_mat_coo(3, [M]))
    row_sum_off = 52 * m + 1  # each word adds 3*10 + 21 + 1 = 52 rows, plus 1 lam-sum row!
    for idx, t in enumerate(words):
        j0, rem = divmod(t, 27); j1, rem = divmod(rem, 9); j2, k3 = divmod(rem, 3)
        base = 10 * idx
        for x, jx in ((0, j0), (1, j1), (2, j2)):
            ci, cj, cv = _FIX_COO[(x, jx)]
            ri_l.append(ci + rc); rj_l.append(cj + base); rv_l.append(cv)
            cones.append(clarabel.PSDTriangleConeT(4)); rc += 10
        # S-lemma 3x3 Hermitian (6x6 real)
        ri_l.append(_E9_COO[0] + rc); rj_l.append(_E9_COO[1] + base); rv_l.append(_E9_COO[2])
        rki, _, rkv = rk_coo[k3]
        ri_l.append(rki + rc); rj_l.append(np.full(len(rki), base + 9, np.int32)); rv_l.append(rkv)
        cones.append(clarabel.PSDTriangleConeT(6)); rc += 21
        # lam >= 0
        ri_l.append(np.array([rc], np.int32)); rj_l.append(np.array([base + 9], np.int32)); rv_l.append(np.array([-1.0]))
        cones.append(clarabel.NonnegativeConeT(1)); rc += 1
        # Accumulate -H_t into final sum block
        ri_l.append(_NE9_COO[0] + row_sum_off); rj_l.append(_NE9_COO[1] + base); rv_l.append(_NE9_COO[2])
    # sum lam_t <= 100
    ri_l.append(np.full(m, rc, np.int32))
    rj_l.append(np.arange(9, 10 * m, 10, dtype=np.int32))
    rv_l.append(np.ones(m, np.float64))
    cones.append(clarabel.NonnegativeConeT(1)); rc += 1
    assert rc == row_sum_off
    # -eps * I_3 in sum block
    ri_l.append(_NI3_COO[0] + rc); rj_l.append(np.full(len(_NI3_COO[0]), nv - 1, np.int32)); rv_l.append(_NI3_COO[2])
    cones.append(clarabel.PSDTriangleConeT(6)); rc += 21

    b_vec = np.zeros(rc, dtype=np.float64)
    b_vec[row_sum_off - 1] = 100.0
    A = sp.csc_matrix((np.concatenate(rv_l), (np.concatenate(ri_l), np.concatenate(rj_l))), shape=(rc, nv))
    qv = np.zeros(nv, dtype=np.float64); qv[nv - 1] = -1.0
    st = clarabel.DefaultSettings(); st.verbose = False
    sol = clarabel.DefaultSolver(sp.csc_matrix((nv, nv)), qv, A, b_vec, cones, st).solve()
    if sol.x is None: return None, -1.0
    eps = float(sol.x[nv - 1])
    if eps <= 1.2e-4: return None, eps
    sx = np.array(sol.x)
    Sks = [np.outer(wcs[k], wcs[k].conj()) - r2s[k] * np.eye(3, dtype=complex) for k in range(3)]
    for scale in (2000, 10000, 100000, 1000000):
        active = []
        for idx, t in enumerate(words):
            base = 10 * idx; h = sx[base:base + 9]; lam = max(0.0, float(sx[base + 9]))
            if np.max(np.abs(h)) * scale < 0.5 and lam * scale < 0.5: continue
            hi = [int(round(v * scale)) for v in h]; li = max(0, int(round(lam * scale)))
            hf = np.array(hi, dtype=float)
            j0, rem = divmod(t, 27); j1, rem = divmod(rem, 9); j2, k3 = divmod(rem, 3)
            me = float(np.min(np.linalg.eigvalsh(_unpack_H9(hi) + li * Sks[k3])))
            for x, jx in ((0, j0), (1, j1), (2, j2)):
                p2 = _FIX_P2[(x, jx)] @ hf
                e2 = _min_eig_2x2(p2[0], p2[1], p2[2], p2[3])
                if e2 < me: me = e2
            if me <= 2.0:
                sh = int(math.ceil(4.0 - me)); hi[0] += sh; hi[1] += sh; hi[2] += sh
            active.append([int(t), li, hi])
        if not active: continue
        Hsum = sum(_unpack_H9(it[2]) for it in active)
        if np.min(np.linalg.eigvalsh(-Hsum)) >= 2.5:
            active.sort(key=lambda it: -sum(abs(v) for v in it[2]))
            kept = []; cur = Hsum.copy()
            for it in reversed(active):
                cand = cur - _unpack_H9(it[2])
                if np.min(np.linalg.eigvalsh(-cand)) >= 2.5: cur = cand
                else: kept.append(it)
            kept.reverse()
            return kept, eps
    return None, eps

_ALL_81 = list(range(81))
def top_k_words(wcs, k=24):
    Wmat = np.column_stack(wcs)  # 3x3
    ov0 = np.abs(MUBS_U[0].conj().T @ Wmat) ** 2
    ov1 = np.abs(MUBS_U[1].conj().T @ Wmat) ** 2
    ov2 = np.abs(MUBS_U[2].conj().T @ Wmat) ** 2
    # scores[j0, j1, j2, k3] = ov0[j0, k3] + ov1[j1, k3] + ov2[j2, k3]
    sc = (ov0[:, None, None, :] + ov1[None, :, None, :] + ov2[None, None, :, :]).ravel()
    idx = np.argpartition(sc, -k)[-k:]
    return idx.tolist()

def solve_cslemma_smart(wcs, r2s, mr2, allow_full=True, extra_infl=1.025):
    w24 = top_k_words(wcs, 24)
    cert, eps = solve_cslemma_words(wcs, r2s, w24, extra_infl=extra_infl)
    if cert is not None:
        return cert, 1
    # Only fall back to full 81 words if top-24 came very close (eps > -0.02) and mr2 is small!
    if allow_full and mr2 <= 0.06 and eps > -0.005:
        cert, _ = solve_cslemma_words(wcs, r2s, _ALL_81, extra_infl=1.015)
        return cert, 2
    return None, 1

# ---------------------------------------------------------------------------
# Centered real/complex interval arithmetic (matches exact integer verifier!)
# ---------------------------------------------------------------------------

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
def cr_abs2_iv(x): return iv_sq(x[0]+x[1], x[0]+x[2])
def cr_dmax2(x): m = max(abs(x[1]), abs(x[2])); return m*m
def cc_add(a, b): return (cr_add(a[0], b[0]), cr_add(a[1], b[1]))
def cc_sub(a, b): return (cr_sub(a[0], b[0]), cr_sub(a[1], b[1]))
def cc_neg(a): return (cr_neg(a[0]), cr_neg(a[1]))
def cc_conj(a): return (a[0], cr_neg(a[1]))
def cc_mul(a, b):
    return (cr_sub(cr_mul(a[0], b[0]), cr_mul(a[1], b[1])),
            cr_add(cr_mul(a[0], b[1]), cr_mul(a[1], b[0])))
def cc_scale_r(a, r): return (cr_mul(a[0], r), cr_mul(a[1], r))
def cc_norm2_iv(z):
    a0, a1 = cr_abs2_iv(z[0]); b0, b1 = cr_abs2_iv(z[1])
    return (a0+b0, a1+b1)
def cc_vdot(m, v):
    return cc_add(cc_add(cc_mul(cc_conj(m[0]), v[0]), cc_mul(cc_conj(m[1]), v[1])), cc_mul(cc_conj(m[2]), v[2]))

_ONE = (1.0, 0.0, 0.0); _ZERO = (0.0, 0.0, 0.0)
_S3_CR = (0.5*(S3_LO+S3_HI), -0.5*(S3_HI-S3_LO), 0.5*(S3_HI-S3_LO))
_W_CC = ((-0.5, 0.0, 0.0), cr_scale(_S3_CR, 0.5))
_W2_CC = ((-0.5, 0.0, 0.0), cr_scale(_S3_CR, -0.5))
_ONE_CC = (_ONE, _ZERO); _ZERO_CC = (_ZERO, _ZERO)
RAYS_9_CC = [
    ((_ONE_CC, _ZERO_CC, _ZERO_CC), 1.0),
    ((_ZERO_CC, _ONE_CC, _ZERO_CC), 1.0),
    ((_ZERO_CC, _ZERO_CC, _ONE_CC), 1.0),
    ((_ONE_CC, _ONE_CC, _ONE_CC), 3.0),
    ((_ONE_CC, _W_CC, _W2_CC), 3.0),
    ((_ONE_CC, _W2_CC, _W_CC), 3.0),
    ((_ONE_CC, _ONE_CC, _W_CC), 3.0),
    ((_ONE_CC, _W_CC, _ONE_CC), 3.0),
    ((_ONE_CC, _W2_CC, _W2_CC), 3.0),
]
M3_CC = [(_ONE_CC, _ONE_CC, _W2_CC), (_ONE_CC, _W_CC, _W_CC), (_ONE_CC, _W2_CC, _ONE_CC)]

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

def vecs_to_wcs_r2s(vecs, n_los, infl=1.002):
    wcs, r2s = [], []
    for k in range(3):
        vk = vecs[k]
        vc = np.array([vk[r][0][0] + 1j*vk[r][1][0] for r in range(3)], complex)
        vc_cc = [((vk[r][0][0], 0.0, 0.0), (vk[r][1][0], 0.0, 0.0)) for r in range(3)]
        nc = float(np.vdot(vc, vc).real)
        ip = cc_vdot(vc_cc, vk)
        q2_hi = 0.0
        for r in range(3):
            qr = cc_sub((cr_scale(vk[r][0], nc), cr_scale(vk[r][1], nc)), cc_mul(ip, vc_cc[r]))
            q2_hi += cr_abs2_iv(qr[0])[1] + cr_abs2_iv(qr[1])[1]
        raw_hi = sum(cr_dmax2(vk[r][0]) + cr_dmax2(vk[r][1]) for r in range(3))
        s2 = min(q2_hi / (nc*nc*n_los[k]), raw_hi / n_los[k]) * infl
        wcs.append(vc / math.sqrt(nc))
        r2s.append(min(max(0.0, s2), 0.999999))
    return wcs, r2s

_CORNERS32 = np.array([[1] + list(b) for b in itertools.product((-1, 1), repeat=5)], dtype=np.float64)  # 32 x 6
_CORNERS64 = np.array([list(b) for b in itertools.product((-1, 1), repeat=6)], dtype=np.float64)        # 64 x 6

# Exact 1st-order affine arithmetic for C6_U3: (c, g[6], err) for delta in [-1, 1]^6
_Z6 = np.zeros(6, dtype=np.float64)
def af_var(lo, hi, j):
    g = np.zeros(6, dtype=np.float64); g[j] = 0.5 * (hi - lo)
    return (0.5 * (lo + hi), g, 0.0)
def af_const(c, err=0.0): return (float(c), _Z6, float(err))
def af_add(a, b): return (a[0] + b[0], a[1] + b[1], a[2] + b[2])
def af_sub(a, b): return (a[0] - b[0], a[1] - b[1], a[2] + b[2])
def af_neg(a): return (-a[0], -a[1], a[2])
def af_scale(a, s): return (a[0] * s, a[1] * s, a[2] * abs(s))
def af_mul(a, b):
    sa = float(np.abs(a[1]).sum()) + a[2]
    sb = float(np.abs(b[1]).sum()) + b[2]
    return (a[0] * b[0], a[0] * b[1] + b[0] * a[1], abs(a[0]) * b[2] + abs(b[0]) * a[2] + sa * sb)
def af_sq(a):
    sa = float(np.abs(a[1]).sum()) + a[2]
    return (a[0] * a[0], (2.0 * a[0]) * a[1], 2.0 * abs(a[0]) * a[2] + sa * sa)
def af_iv(a):
    r = float(np.abs(a[1]).sum()) + a[2]
    return (a[0] - r, a[0] + r)
def af_abs2_lo(a):
    lo, hi = af_iv(a)
    return iv_sq(lo, hi)[0]
def ac_add(a, b): return (af_add(a[0], b[0]), af_add(a[1], b[1]))
def ac_sub(a, b): return (af_sub(a[0], b[0]), af_sub(a[1], b[1]))
def ac_neg(a): return (af_neg(a[0]), af_neg(a[1]))
def ac_conj(a): return (a[0], af_neg(a[1]))
def ac_mul(a, b):
    return (af_sub(af_mul(a[0], b[0]), af_mul(a[1], b[1])),
            af_add(af_mul(a[0], b[1]), af_mul(a[1], b[0])))
def ac_sr(a, r): return (af_mul(a[0], r), af_mul(a[1], r))
def ac_norm2_lo(z): return af_abs2_lo(z[0]) + af_abs2_lo(z[1])
def ac_vdot(m, v):
    return ac_add(ac_add(ac_mul(ac_conj(m[0]), v[0]), ac_mul(ac_conj(m[1]), v[1])), ac_mul(ac_conj(m[2]), v[2]))

_AF_ONE = af_const(1.0); _AF_ZERO = af_const(0.0)
_AF_OCC = (_AF_ONE, _AF_ZERO); _AF_ZCC = (_AF_ZERO, _AF_ZERO)
_AF_HS3 = af_const(0.25 * (S3_LO + S3_HI), 0.25 * (S3_HI - S3_LO))
_AF_W = (af_const(-0.5), _AF_HS3)
_AF_W2 = (af_const(-0.5), af_neg(_AF_HS3))
RAYS_9_AF = (
    ((_AF_OCC, _AF_ZCC, _AF_ZCC), 1.0),
    ((_AF_ZCC, _AF_OCC, _AF_ZCC), 1.0),
    ((_AF_ZCC, _AF_ZCC, _AF_OCC), 1.0),
    ((_AF_OCC, _AF_OCC, _AF_OCC), 3.0),
    ((_AF_OCC, _AF_W, _AF_W2), 3.0),
    ((_AF_OCC, _AF_W2, _AF_W), 3.0),
    ((_AF_OCC, _AF_OCC, _AF_W), 3.0),
    ((_AF_OCC, _AF_W, _AF_OCC), 3.0),
    ((_AF_OCC, _AF_W2, _AF_W2), 3.0),
)
M3_AF = (
    (_AF_OCC, _AF_OCC, _AF_W2),
    (_AF_OCC, _AF_W, _AF_W),
    (_AF_OCC, _AF_W2, _AF_OCC),
)

def eval_c6_affine(bx, eps_cut=1e-7, infl=1.002):
    a1_iv, b1_iv, a2_iv, b2_iv, c_iv, d_iv = bx
    a1s_lo, a1s_hi = iv_sq(*a1_iv); b1s_lo, b1s_hi = iv_sq(*b1_iv)
    a2s_lo, a2s_hi = iv_sq(*a2_iv); b2s_lo, b2s_hi = iv_sq(*b2_iv)
    r1_lo, r1_hi = a1s_lo + b1s_lo, a1s_hi + b1s_hi
    r2_lo, r2_hi = a2s_lo + b2s_lo, a2s_hi + b2s_hi
    if b1s_lo > 3.0 * a1s_hi + eps_cut: return "arg"
    if r1_lo > 1.0 + eps_cut: return "r1"
    if r2_lo > r1_hi + eps_cut: return "r2"
    N_lo, N_hi = 1.0 + r1_lo + r2_lo, 1.0 + r1_hi + r2_hi
    cs_lo, cs_hi = iv_sq(*c_iv); ds_lo, ds_hi = iv_sq(*d_iv)
    rcd_lo, rcd_hi = cs_lo + ds_lo, cs_hi + ds_hi
    if rcd_lo * N_lo > 1.0 + eps_cut: return "zeta"

    va1, vb1, va2, vb2, vc_, vd_ = (af_var(lo, hi, j) for j, (lo, hi) in enumerate(bx))
    z1 = (va1, vb1); z2 = (va2, vb2); zt = (vc_, vd_)
    v0 = (_AF_OCC, z1, z2)
    for ri in range(3, 9):
        raf, rn2 = RAYS_9_AF[ri]
        if ac_norm2_lo(ac_vdot(raf, v0)) > rn2 + eps_cut:
            return f"v0_{ri}"
    r1_af = af_add(af_sq(va1), af_sq(vb1))
    r2_af = af_add(af_sq(va2), af_sq(vb2))
    op_af = af_add(_AF_ONE, r1_af)
    N_af = af_add(op_af, r2_af)
    z2c = ac_conj(z2)
    ua = (ac_neg(ac_conj(z1)), _AF_OCC, _AF_ZCC)
    ub = (ac_neg(z2c), ac_neg(ac_mul(z1, z2c)), (op_af, _AF_ZERO))
    v1 = tuple(ac_add(ua[r], ac_mul(zt, ub[r])) for r in range(3))
    op_lo, op_hi = 1.0 + r1_lo, 1.0 + r1_hi
    f_lo, f_hi = 1.0 + rcd_lo * N_lo, 1.0 + rcd_hi * N_hi
    n1_lo, n1_hi = op_lo * f_lo, op_hi * f_hi
    for ri in range(9):
        raf, rn2 = RAYS_9_AF[ri]
        if ac_norm2_lo(ac_vdot(raf, v1)) * N_lo > rn2 * n1_hi + eps_cut:
            return f"v1_{ri}"
    mzn = ac_sr(ac_neg(ac_conj(zt)), N_af)
    v2 = tuple(ac_add(ac_mul(mzn, ua[r]), ub[r]) for r in range(3))
    n2_lo = n1_lo * N_lo
    for ri in range(9):
        raf, rn2 = RAYS_9_AF[ri]
        if ac_norm2_lo(ac_vdot(raf, v2)) > rn2 * n1_hi + eps_cut:
            return f"v2_{ri}"

    vecs = (v0, v1, v2)
    n_los = (N_lo, n1_lo, n2_lo)
    wcs, r2s = [], []
    ax_vel = np.zeros(6, dtype=np.float64)
    for k in range(3):
        vk = vecs[k]; nlo = n_los[k]
        vc = np.array([vk[r][0][0] + 1j * vk[r][1][0] for r in range(3)], complex)
        nc = float(np.vdot(vc, vc).real)
        G = np.array([vk[r][0][1] + 1j * vk[r][1][1] for r in range(3)], complex)  # 3x6
        er = np.array([vk[r][0][2] for r in range(3)], float)
        ei = np.array([vk[r][1][2] for r in range(3)], float)
        Gp = G - np.outer(vc, vc.conj() @ G) / nc
        vals = np.sum(np.abs(Gp @ _CORNERS32.T) ** 2, axis=0)
        gmax = math.sqrt(float(np.max(vals)))
        emax = math.sqrt(float(np.sum(er * er + ei * ei)))
        s2 = ((gmax + emax) ** 2 / nlo) * infl
        wcs.append(vc / math.sqrt(nc))
        r2s.append(min(max(0.0, s2), 0.999999))
        # Track Jacobian orthogonal ray velocity per axis (divided by sqrt(nlo))
        col_n = np.sqrt(np.sum(np.abs(Gp) ** 2, axis=0) / nlo)
        ax_vel = np.maximum(ax_vel, col_n)
    return (vecs, n_los, wcs, r2s, int(np.argmax(ax_vel)))

def try_prune_hesse_af(vecs, n_los, wcs, rho_sq, safety=0.985):
    perm = [max(range(3), key=lambda j: abs(np.vdot(M3_S3[j], wcs[k])) ** 2) for k in range(3)]
    if len(set(perm)) != 3:
        return None
    sc = 0.0
    for k in range(3):
        s = 1.0 - min(1.0, abs(np.vdot(M3_S3[perm[k]], wcs[k])) ** 2 / 3.0)
        sc += 2.0 * s / (2.0 - s)
    if sc > rho_sq:
        return None
    tot = 0.0
    for k in range(3):
        mj = M3_S3[perm[k]]  # ||mj||^2 = 3
        vk = vecs[k]
        # Exact affine projection q = 3*v - <m|v>*m (using affine bracket on m_j!)
        mk_af = M3_AF[perm[k]]
        ip = ac_vdot(mk_af, vk)
        q0 = np.empty(3, complex); Gq = np.empty((3, 6), complex); eq2 = 0.0
        for r in range(3):
            qr = ac_sub((af_scale(vk[r][0], 3.0), af_scale(vk[r][1], 3.0)), ac_mul(ip, mk_af[r]))
            q0[r] = qr[0][0] + 1j * qr[1][0]
            Gq[r, :] = qr[0][1] + 1j * qr[1][1]
            eq2 += qr[0][2] ** 2 + qr[1][2] ** 2
        # Exact max_{delta in [-1,1]^6} ||q0 + Gq delta||_2^2 via 64 corners!
        pts = q0[:, None] + Gq @ _CORNERS64.T
        gmax = math.sqrt(float(np.max(np.sum(np.abs(pts) ** 2, axis=0))))
        emax = math.sqrt(eq2)
        s2 = ((gmax + emax) ** 2) / (9.0 * n_los[k])
        if s2 >= 1.0:
            return None
        tot += 2.0 * s2 / (2.0 - s2)
    return perm if tot <= rho_sq * safety else None

def eval_box(fam, bx, eps_cut=1e-7):
    if fam == "C5_d_SO3":
        ua_iv, ub_iv, x_iv, y_iv, z_iv = bx
        if iv_abs_lo(*x_iv) + iv_abs_lo(*y_iv) + iv_abs_lo(*z_iv) > 1.0 + eps_cut:
            return "oct"
        ua, ub = mk_cr(ua_iv), mk_cr(ub_iv)
        ua2, ub2 = cr_sq(ua), cr_sq(ub)
        da = cr_add(_ONE, ua2); db = cr_add(_ONE, ub2)
        ea_cc = (cr_sub(_ONE, ua2), cr_scale(ua, 2.0))
        eb_cc = (cr_sub(_ONE, ub2), cr_scale(ub, 2.0))
        diag_cc = ((cr_mul(da, db), _ZERO), cc_scale_r(ea_cc, db), cc_scale_r(eb_cc, da))
        ocols, q2_lo = er_cols((1.0, 1.0), x_iv, y_iv, z_iv)
        da_lo = 1.0 + iv_sq(*ua_iv)[0]; db_lo = 1.0 + iv_sq(*ub_iv)[0]
        n_lo = ((da_lo * db_lo) ** 2) * q2_lo
        vecs = tuple(tuple(cc_scale_r(diag_cc[r], ocols[k][r]) for r in range(3)) for k in range(3))
        n_los = (n_lo, n_lo, n_lo)
        wcs, r2s = vecs_to_wcs_r2s(vecs, n_los)
        return (vecs, n_los, wcs, r2s, None)
    elif fam == "C6_U3":
        return eval_c6_affine(bx, eps_cut=eps_cut)
    else:
        raise ValueError(f"unknown fam {fam}")

def try_prune_hesse(vecs, n_los, wcs, rho_sq, safety=0.985):
    perm = [max(range(3), key=lambda j: abs(np.vdot(M3_S3[j], wcs[k]))**2) for k in range(3)]
    if len(set(perm)) != 3:
        return None
    sc = 0.0
    for k in range(3):
        ov = min(1.0, abs(np.vdot(M3_S3[perm[k]], wcs[k]))**2 / 3.0)
        s = 1.0 - ov
        sc += 2.0 * s / (2.0 - s)
    if sc > rho_sq:
        return None
    tot = 0.0
    for k in range(3):
        mk = M3_CC[perm[k]]; vk = vecs[k]
        ip = cc_vdot(mk, vk)
        q2_hi = 0.0
        for r in range(3):
            qr = cc_sub((cr_scale(vk[r][0], 3.0), cr_scale(vk[r][1], 3.0)), cc_mul(ip, mk[r]))
            q2_hi += cr_abs2_iv(qr[0])[1] + cr_abs2_iv(qr[1])[1]
        s2 = q2_hi / (9.0 * n_los[k])
        if s2 >= 1.0: return None
        tot += 2.0 * s2 / (2.0 - s2)
    return perm if tot <= rho_sq * safety else None

_M3_PTS_6D = (
    (1.0, 0.0, -0.5, -S3_F / 2.0,  0.5, -S3_F / 6.0),
    (1.0, 0.0, -0.5, -S3_F / 2.0, -0.5,  S3_F / 6.0),
)

def dist_m3_6d(b):
    return min(math.sqrt(sum(max(0.0, b[k][0] - p[k], p[k] - b[k][1]) ** 2 for k in range(6)))
               for p in _M3_PTS_6D)

def center_dist_m3_u(wcs):
    """Exact aligned ||U_3 - I_3||_F at midpoint wcs (over all 6 perms of M_3 cols)."""
    ov = np.array([[min(1.0, abs(np.vdot(M3_S3[j], wcs[k])) / S3_F) for j in range(3)] for k in range(3)])
    best = 0.0
    for p0, p1, p2 in ((0,1,2),(0,2,1),(1,0,2),(1,2,0),(2,0,1),(2,1,0)):
        s = ov[0, p0] + ov[1, p1] + ov[2, p2]
        if s > best: best = s
    return math.sqrt(max(0.0, 2.0 * (3.0 - best)))

def pick_axis(fam, b):
    ws = [b[k][1] - b[k][0] for k in range(len(b))]
    if fam == "C5_d_SO3":
        uac = 0.5*(b[0][0]+b[0][1]); ubc = 0.5*(b[1][0]+b[1][1])
        ws[0] /= (1.0 + uac*uac); ws[1] /= (1.0 + ubc*ubc)
        ws[2] *= 1.45; ws[3] *= 1.45; ws[4] *= 1.45
        return int(np.argmax(ws))
    elif fam == "C6_U3":
        a1c = 0.5*(b[0][0]+b[0][1]); b1c = 0.5*(b[1][0]+b[1][1])
        a2c = 0.5*(b[2][0]+b[2][1]); b2c = 0.5*(b[3][0]+b[3][1])
        r1c = a1c*a1c + b1c*b1c
        Nc = 1.0 + r1c + a2c*a2c + b2c*b2c
        zc = math.hypot(0.5*(b[4][0]+b[4][1]), 0.5*(b[5][0]+b[5][1]))
        sc_cd = math.sqrt(Nc) * 1.15
        sc_z1 = 1.0 + 0.5 * zc * math.sqrt(Nc)
        sc_z2 = 1.0 / math.sqrt(1.0 + r1c) + 0.4 * zc
        scores = (ws[0]*sc_z1, ws[1]*sc_z1, ws[2]*sc_z2, ws[3]*sc_z2, ws[4]*sc_cd, ws[5]*sc_cd)
        return int(np.argmax(scores))
    else:
        raise ValueError(fam)

def solve_job(args):
    jid, fam, bx, rho_sq, max_leaves, ckpt_file = args
    if ckpt_file and os.path.exists(ckpt_file):
        with gzip.open(ckpt_file, "rt", encoding="utf-8") as f:
            saved = json.load(f)
        return jid, saved["tree"], saved["st"], True
    t0 = time.time()
    has_hesse = (fam == "C6_U3")
    st = {"X": 0, "H": 0, "D": 0, "cache": 0, "sdp": 0, "max_d": 0, "aborted": False}
    pool = DualPool(max_certs=4096)

    def rec(b, d):
        if st["D"] + st["H"] >= max_leaves:
            st["aborted"] = True; return ["A"]
        if d > st["max_d"]: st["max_d"] = d
        ev = eval_box(fam, b)
        if isinstance(ev, str):
            st["X"] += 1; return ["X", ev]
        vecs, n_los, wcs, r2s, best_ax = ev
        if has_hesse:
            perm = try_prune_hesse_af(vecs, n_los, wcs, rho_sq)
            if perm is not None:
                st["H"] += 1; return ["H", perm]
        mr2 = max(r2s)
        # Smart gate: avoid calling Clarabel when box radius clearly exceeds local tau gap!
        r2_gate = 0.22
        if has_hesse:
            dm = center_dist_m3_u(wcs)
            r2_gate = min(0.22, 0.30 * dm * dm)
        if mr2 <= r2_gate:
            hit = pool.find(wcs, r2s, tol=2.0)
            if hit is not None:
                st["D"] += 1; st["cache"] += 1; return ["D", hit]
            cert, ncalls = solve_cslemma_smart(wcs, r2s, mr2, allow_full=True, extra_infl=1.025)
            st["sdp"] += ncalls
            if cert is not None:
                st["D"] += 1; pool.add(cert)
                return ["D", cert]
        ax = best_ax if best_ax is not None else pick_axis(fam, b)
        lo, hi = b[ax]; mid = 0.5 * (lo + hi)
        return ["S", ax,
                rec(b[:ax] + ((lo, mid),) + b[ax + 1:], d + 1),
                rec(b[:ax] + ((mid, hi),) + b[ax + 1:], d + 1)]

    tree = rec(bx, 0)
    st["dt"] = round(time.time() - t0, 2)
    if ckpt_file and not st["aborted"]:
        os.makedirs(os.path.dirname(ckpt_file), exist_ok=True)
        tmp = ckpt_file + ".tmp"
        with gzip.open(tmp, "wt", encoding="utf-8", compresslevel=1) as f:
            json.dump({"tree": tree, "st": st}, f, separators=(",", ":"))
        os.replace(tmp, ckpt_file)
    return jid, tree, st, False

CFAM_ROOTS = {
    # All exact dyadic rationals over denominator 32 = 2^5!
    "C5_d_SO3": (32, [[0, 9], [-32, 32], [-14, 14], [-14, 14], [-14, 14]]),
    "C6_U3":    (32, [[0, 32], [0, 28], [-32, 32], [-32, 32], [-32, 32], [-32, 32]]),
}

def build_fam(fam, rho_num, rho_den, workers, pre_depth, max_leaves, ckpt_dir=None, pilot_n=0, pilot_out=None):
    den, rnum = CFAM_ROOTS[fam]
    root = tuple((lo / den, hi / den) for lo, hi in rnum)
    rho = rho_num / rho_den
    rho_sq = rho * rho
    jobs = []
    x_top = [0]
    def sp_top(b, d):
        ev = eval_box(fam, b)
        if isinstance(ev, str):
            x_top[0] += 1; return ["X", ev]
        if fam == "C6_U3":
            perm = try_prune_hesse_af(ev[0], ev[1], ev[2], rho_sq)
            if perm is not None:
                return ["H", perm]
        if d >= pre_depth:
            jid = len(jobs)
            cf = os.path.join(ckpt_dir, f"{fam}_d{pre_depth}_{jid:05d}.json.gz") if ckpt_dir else None
            jobs.append((jid, fam, b, rho_sq, max_leaves, cf))
            return ["J", jid]
        ax = pick_axis(fam, b)
        lo, hi = b[ax]; mid = 0.5 * (lo + hi)
        return ["S", ax,
                sp_top(b[:ax] + ((lo, mid),) + b[ax + 1:], d + 1),
                sp_top(b[:ax] + ((mid, hi),) + b[ax + 1:], d + 1)]
    t0 = time.time()
    skel = sp_top(root, 0)
    print(f"[{fam}] dim={len(root)}, pre_depth={pre_depth}, rho={rho_num}/{rho_den}: {len(jobs)} jobs (x_top={x_top[0]})", flush=True)

    if pilot_n > 0:
        assert fam == "C6_U3"
        near_j = [j for j in jobs if dist_m3_6d(j[2]) < 0.05]
        far_j = [j for j in jobs if dist_m3_6d(j[2]) >= 0.05]
        rng = np.random.default_rng(2026)
        f_pick = [far_j[int(i)] for i in sorted(rng.choice(len(far_j), size=min(pilot_n, len(far_j)), replace=False))]
        n_pick = near_j[:min(4, len(near_j))]
        print(f"  [PILOT] total={len(jobs)} (far={len(far_j)}, near_M3={len(near_j)}); sampling {len(f_pick)} far + {len(n_pick)} near", flush=True)
        near_ids = {j[0] for j in n_pick}
        p_res = []
        with ProcessPoolExecutor(max_workers=workers) as ex:
            for fut in as_completed([ex.submit(solve_job, j) for j in f_pick + n_pick]):
                jid, _, st, _ = fut.result()
                rec = dict(st); rec["jid"] = jid; rec["near"] = (jid in near_ids)
                p_res.append(rec)
                print(f"  [{'NEAR' if rec['near'] else 'FAR '} {jid:4d}] {rec['dt']:5.1f}s X={rec['X']:4d} H={rec['H']:4d} D={rec['D']:4d} cache={rec['cache']:4d} sdp={rec['sdp']:4d} max_d={rec['max_d']:2d} abort={rec['aborted']}", flush=True)
        fr = [r for r in p_res if not r["near"]]; nr = [r for r in p_res if r["near"]]
        proj_d = len(far_j) * float(np.mean([r["D"] for r in fr])) + len(near_j) * float(np.mean([r["D"] for r in nr] or [0]))
        proj_h = len(near_j) * float(np.mean([r["H"] for r in nr] or [0]))
        proj_x = x_top[0] + len(far_j) * float(np.mean([r["X"] for r in fr])) + len(near_j) * float(np.mean([r["X"] for r in nr] or [0]))
        proj_cpu_s = len(far_j) * float(np.mean([r["dt"] for r in fr])) + len(near_j) * float(np.mean([r["dt"] for r in nr] or [0]))
        summary = {
            "fam": fam, "rho_b3_num": rho_num, "rho_b3_den": rho_den, "rho_b3": rho,
            "pre_depth": pre_depth, "x_top": x_top[0],
            "surviving_jobs": len(jobs), "n_far": len(far_j), "n_near": len(near_j),
            "max_leaves_cap": max_leaves,
            "far_aborted": sum(1 for r in fr if r["aborted"]),
            "near_aborted": sum(1 for r in nr if r["aborted"]),
            "mean_far_D": float(np.mean([r["D"] for r in fr])),
            "mean_far_X": float(np.mean([r["X"] for r in fr])),
            "mean_far_dt_s": float(np.mean([r["dt"] for r in fr])),
            "mean_near_D": float(np.mean([r["D"] for r in nr])) if nr else 0.0,
            "mean_near_H": float(np.mean([r["H"] for r in nr])) if nr else 0.0,
            "mean_near_X": float(np.mean([r["X"] for r in nr])) if nr else 0.0,
            "mean_near_dt_s": float(np.mean([r["dt"] for r in nr])) if nr else 0.0,
            "projected_D": proj_d, "projected_H": proj_h, "projected_X": proj_x,
            "projected_build_wall_6core_s": proj_cpu_s / 6.0,
            "projected_replay_stdlib_s_est": proj_d * 0.00018,
            "samples": sorted(p_res, key=lambda r: (not r["near"], r["jid"])),
        }
        print(f"  [PILOT SUMMARY] proj_D={proj_d:,.0f}, proj_H={proj_h:,.0f}, proj_X={proj_x:,.0f}, wall_6core={proj_cpu_s/360:.1f} min, replay_est={proj_d*0.00018:.1f}s", flush=True)
        if pilot_out:
            os.makedirs(os.path.dirname(pilot_out), exist_ok=True)
            with open(pilot_out, "w") as f:
                json.dump(summary, f, indent=2)
            print(f"  Wrote pilot receipt {pilot_out}", flush=True)
        return None

    res = {}
    tot = {"X": x_top[0], "H": 0, "D": 0, "cache": 0, "sdp": 0, "max_d": 0, "aborted": 0, "resumed": 0}
    done = 0
    # Submit hardest (near-M3) jobs first so no tail straggler stalls the end!
    ordered_jobs = sorted(jobs, key=lambda j: dist_m3_6d(j[2])) if fam == "C6_U3" else jobs
    with ProcessPoolExecutor(max_workers=workers) as ex:
        for fut in as_completed([ex.submit(solve_job, j) for j in ordered_jobs]):
            jid, tr, st, was_resumed = fut.result()
            res[jid] = tr; done += 1
            for k in ("X", "H", "D", "cache", "sdp"): tot[k] += st[k]
            tot["max_d"] = max(tot["max_d"], st["max_d"])
            if st["aborted"]: tot["aborted"] += 1
            if was_resumed: tot["resumed"] += 1
            if done % max(1, len(jobs) // 20) == 0 or done == len(jobs):
                print(f"  [{fam} {done}/{len(jobs)}] {time.time()-t0:.1f}s X={tot['X']} H={tot['H']} D={tot['D']} cache={tot['cache']} sdp={tot['sdp']} abort={tot['aborted']}", flush=True)
    assert tot["aborted"] == 0, f"{fam} aborted {tot['aborted']} jobs!"
    ctab = []; cmap = {}
    def stitch(nd):
        k = nd[0]
        if k == "J": return stitch(res[nd[1]])
        if k == "S": return ["S", nd[1], stitch(nd[2]), stitch(nd[3])]
        if k == "D":
            key = tuple((t, li, tuple(h9)) for t, li, h9 in nd[1])
            cid = cmap.get(key)
            if cid is None:
                cid = len(ctab); cmap[key] = cid; ctab.append(nd[1])
            return ["D", cid]
        return nd
    ft = stitch(skel)
    print(f"[{fam}] DONE in {time.time()-t0:.1f}s! X={tot['X']} H={tot['H']} D={tot['D']} (unique={len(ctab)}, cache={tot['cache']}, sdp={tot['sdp']}, max_d={tot['max_d']})", flush=True)
    return {
        "fam": fam, "rho_b3_num": rho_num, "rho_b3_den": rho_den,
        "root_den": den, "root_num": rnum, "certs": ctab, "tree": ft,
    }

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--workers", type=int, default=6)
    ap.add_argument("--rho-num", type=int, default=13)
    ap.add_argument("--rho-den", type=int, default=100)
    ap.add_argument("--fams", nargs="+", default=["C5_d_SO3"])
    ap.add_argument("--pre-depth", type=int, default=0)
    ap.add_argument("--max-leaves", type=int, default=60000)
    ap.add_argument("--ckpt-dir", default="")
    ap.add_argument("--pilot-n", type=int, default=0)
    ap.add_argument("--pilot-out", default=os.path.join(HERE, "results", "mub3_6d_pilot.json"))
    ap.add_argument("--out", default=os.path.join(HERE, "certs", "cert_mub3_c5_global.json.gz"))
    args = ap.parse_args()
    assert 1 <= args.workers <= 6
    out_d = {}
    for fam in args.fams:
        pd = args.pre_depth if args.pre_depth > 0 else (12 if fam == "C6_U3" else 5)
        rec = build_fam(fam, args.rho_num, args.rho_den, args.workers, pd, args.max_leaves,
                        ckpt_dir=(args.ckpt_dir or None), pilot_n=args.pilot_n, pilot_out=args.pilot_out)
        if rec is not None:
            out_d[fam] = rec
    if out_d:
        os.makedirs(os.path.dirname(args.out), exist_ok=True)
        with gzip.open(args.out, "wt", encoding="utf-8", compresslevel=9) as f:
            json.dump(out_d, f, separators=(",", ":"))
        print(f"Wrote {args.out} ({os.path.getsize(args.out)/1024:.1f} KB)")

if __name__ == "__main__":
    main()
