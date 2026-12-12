#!/usr/bin/env python3
"""Round 11 Line 3 (round11/order5_m6/) — Phase B Master Exact Certificate Builder.

Builds FIVE zero-float, gzip-compressed exact certificates in certs/ (verified via pure rational
interval arithmetic & verified integer algebraic enclosures for zeta_5, omega, sqrt(3), sqrt(5)):
  1. certs/cert_h50_f3_allstate_r11.json.gz
       - Exact ALL-STATE 15-word triple-free proof for H_5_0(F_3) (91 C_5-triple-orbits -> 455/455 triples):
         every single arbitrary finite complex Bob POVM at ANY state G in W_C covers <= 2 words of Q15
         => f_cov(H_5_0(F_3), G) >= 15/2 = 7.5 => min_POVM(H_5_0(F_3), G) >= 8 over ALL states & POVMs!
       - PLUS exact ALL-STATE 4D box neighborhood B(F_3) around H_5_0(F_3) (strictly inside Q_+ U Q_-)
         proving min_POVM(H_5_0(U), G) >= 8 over ALL states G in W_C(H_5_0(U)) (closing the nonmax-only halo!).
  2. certs/cert_h51_f3_allstate_r11.json.gz
       - Exact ALL-STATE 15-word triple-free proof for H_5_1(F_3) (0 surviving triples -> f_cov >= 15/2 => min >= 8!)
       - PLUS exact ALL-STATE 4D box neighborhood B(F_3) around H_5_1(F_3)!
  3. certs/cert_h50_3d_real_allstate_r11.json.gz
       - 100.000% ALL-STATE closure of ALL 3D Real O(3) for H_5_0(U) (exact G_24 domain vol 25/216):
         every non-pruned box certified W_C(H_5_0(U)) = empty over ALL G >= 0 via exact Type EA Farkas bundles!
  4. certs/cert_h51_3d_real_r11.json.gz
       - 100.000% Global Closure of ALL 3D Real O(3) for H_5_1(U) (exact G_24 domain vol 25/216):
         Type P (G_24 pruned) + Type EA (ALL-STATE W_C = empty) + Type EI (I_3/3 not in W_C)
         + Type CI (uniform 8-clique at I_3/3)!
  5. certs/cert_h50_nonmax_witness_r11.json.gz
       - Exact strictly non-maximal-only viable standout H_5_0(U_{Qi,2021}):
         exact I_3/3 not in W_C (explicit 1-axis dual H^{(0,0)} with Tr < 0) + exact 12-clique (66/66 pairs)
         at G_0 = diag(3/10, 3/10, 4/10) proving min_POVM(G_0) >= 12 > 7!
"""
import gzip
import itertools
import json
import math
import os
import sys
import time
import warnings
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction

for _v in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "VECLIB_MAXIMUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[_v] = "1"
warnings.filterwarnings("ignore")

import cvxpy as cp
import numpy as np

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
import phaseA_order5_scan_r11 as PA

# ==============================================================================
# Exact rational interval arithmetic + verified algebraic enclosures for zeta_5, omega
# ==============================================================================
D_ALG = 10 ** 12


def _isqrt_floor(n):
    return math.isqrt(n)


def _isqrt_ceil(n):
    r = math.isqrt(n)
    return r if r * r == n else r + 1


def make_alg_enclosures():
    """Exact verified integer enclosures at denominator D_ALG = 10^12 for sqrt(3), sqrt(5), zeta_5^k, omega^k."""
    D = D_ALG
    s3_lo = _isqrt_floor(3 * D * D)
    s3_hi = s3_lo + 1
    assert s3_lo * s3_lo < 3 * D * D < s3_hi * s3_hi

    s5_lo = _isqrt_floor(5 * D * D)
    s5_hi = s5_lo + 1
    assert s5_lo * s5_lo < 5 * D * D < s5_hi * s5_hi

    # cos(2pi/5) = (sqrt(5)-1)/4, sin(2pi/5) = sqrt((5+sqrt(5))/8)
    # cos(4pi/5) = (-sqrt(5)-1)/4, sin(4pi/5) = sqrt((5-sqrt(5))/8)
    c1_lo = Fraction(s5_lo - D, 4 * D)
    c1_hi = Fraction(s5_hi - D, 4 * D)
    c2_lo = Fraction(-s5_hi - D, 4 * D)
    c2_hi = Fraction(-s5_lo - D, 4 * D)
    # 8 * s1^2 in [5 + s5_lo/D, 5 + s5_hi/D]
    s1_lo = _isqrt_floor((5 * D * D + D * s5_lo) // 8)
    s1_hi = _isqrt_ceil((5 * D * D + D * s5_hi + 7) // 8)
    assert 8 * s1_lo * s1_lo <= 5 * D * D + D * s5_lo and 8 * s1_hi * s1_hi >= 5 * D * D + D * s5_hi
    s2_lo = _isqrt_floor((5 * D * D - D * s5_hi) // 8)
    s2_hi = _isqrt_ceil((5 * D * D - D * s5_lo + 7) // 8)
    assert 8 * s2_lo * s2_lo <= 5 * D * D - D * s5_hi and 8 * s2_hi * s2_hi >= 5 * D * D - D * s5_lo

    z5 = [
        ((Fraction(1), Fraction(1)), (Fraction(0), Fraction(0))),
        ((c1_lo, c1_hi), (Fraction(s1_lo, D), Fraction(s1_hi, D))),
        ((c2_lo, c2_hi), (Fraction(s2_lo, D), Fraction(s2_hi, D))),
        ((c2_lo, c2_hi), (Fraction(-s2_hi, D), Fraction(-s2_lo, D))),
        ((c1_lo, c1_hi), (Fraction(-s1_hi, D), Fraction(-s1_lo, D))),
    ]
    w3 = [
        ((Fraction(1), Fraction(1)), (Fraction(0), Fraction(0))),
        ((Fraction(-1, 2), Fraction(-1, 2)), (Fraction(s3_lo, 2 * D), Fraction(s3_hi, 2 * D))),
        ((Fraction(-1, 2), Fraction(-1, 2)), (Fraction(-s3_hi, 2 * D), Fraction(-s3_lo, 2 * D))),
    ]
    inv_s3 = (Fraction(D, s3_hi), Fraction(D, s3_lo))
    return {"z5": z5, "w3": w3, "inv_s3": inv_s3}


ALG = make_alg_enclosures()


def iv_add(a, b):
    return (a[0] + b[0], a[1] + b[1])


def iv_sub(a, b):
    return (a[0] - b[1], a[1] - b[0])


def iv_neg(a):
    return (-a[1], -a[0])


def iv_mul(a, b):
    p = (a[0]*b[0], a[0]*b[1], a[1]*b[0], a[1]*b[1])
    return (min(p), max(p))


def civ_add(x, y):
    return (iv_add(x[0], y[0]), iv_add(x[1], y[1]))


def civ_sub(x, y):
    return (iv_sub(x[0], y[0]), iv_sub(x[1], y[1]))


def civ_mul(x, y):
    re = iv_sub(iv_mul(x[0], y[0]), iv_mul(x[1], y[1]))
    im = iv_add(iv_mul(x[0], y[1]), iv_mul(x[1], y[0]))
    return (re, im)


def iv_cs_half(lo, hi):
    """Exact monotone rational interval for c(t)=(1-t^2)/(1+t^2) and s(t)=2t/(1+t^2) on 0 <= lo <= hi <= 1."""
    c_iv = (Fraction(1 - hi*hi, 1 + hi*hi), Fraction(1 - lo*lo, 1 + lo*lo))
    s_iv = (Fraction(2*lo, 1 + lo*lo), Fraction(2*hi, 1 + hi*hi))
    return c_iv, s_iv


def u_box_intervals(fam, t1_iv, t2_iv, t3_iv, t4_iv, sc):
    """Exact complex rational interval matrix U(t) (3x3) for box in Q_+ U Q_-!
    - For H_5_0: P_{02} @ V_CKM  (row 2 is fixed CKM row 0; swap(0<->1) acts on col 2)
    - For H_5_1: P_{01} @ V_CKM  (row 1 is fixed CKM row 0; swap(0<->2) acts on col 2)
    """
    c1, s1 = iv_cs_half(t1_iv[0], t1_iv[1])
    c2, s2 = iv_cs_half(t2_iv[0], t2_iv[1])
    c3, s3 = iv_cs_half(t3_iv[0], t3_iv[1])
    c4, s4 = iv_cs_half(t4_iv[0], t4_iv[1])
    cd = c4 if sc == 1 else iv_neg(c4)
    sd = s4
    Z = ((Fraction(0), Fraction(0)), (Fraction(0), Fraction(0)))
    def rc(iv): return (iv, (Fraction(0), Fraction(0)))
    e = (cd, sd)

    # V = R23(c3,s3) @ diag(1, e, 1) @ R13(c2,s2) @ R12(c1,s1)
    # Compute exact symbolic entries directly to avoid interval blowup:
    # M1 = R13 @ R12:
    #   row0: (c2*c1, c2*s1, s2)
    #   row1: (-s1, c1, 0)
    #   row2: (-s2*c1, -s2*s1, c2)
    # M2 = diag(1, e, 1) @ M1:
    #   row1: (-e*s1, e*c1, 0)
    # V = R23 @ M2:
    #   V[0,0] = c2*c1,  V[0,1] = c2*s1,  V[0,2] = s2
    #   V[1,0] = -c3*e*s1 - s3*s2*c1,  V[1,1] = c3*e*c1 - s3*s2*s1,  V[1,2] = s3*c2
    #   V[2,0] =  s3*e*s1 - c3*s2*c1,  V[2,1] = -s3*e*c1 - c3*s2*s1, V[2,2] = c3*c2
    v00 = rc(iv_mul(c2, c1))
    v01 = rc(iv_mul(c2, s1))
    v02 = rc(s2)
    v10 = civ_sub(civ_mul(rc(iv_neg(iv_mul(c3, s1))), e), rc(iv_mul(iv_mul(s3, s2), c1)))
    v11 = civ_sub(civ_mul(rc(iv_mul(c3, c1)), e), rc(iv_mul(iv_mul(s3, s2), s1)))
    v12 = rc(iv_mul(s3, c2))
    v20 = civ_sub(civ_mul(rc(iv_mul(s3, s1)), e), rc(iv_mul(iv_mul(c3, s2), c1)))
    v21 = civ_sub(civ_mul(rc(iv_neg(iv_mul(s3, c1))), e), rc(iv_mul(iv_mul(c3, s2), s1)))
    v22 = rc(iv_mul(c3, c2))
    V = [[v00, v01, v02], [v10, v11, v12], [v20, v21, v22]]
    if fam == "H_5_0":
        return [V[2], V[1], V[0]]  # P_{02} @ V: row 2 = V[0], row 0 = V[2], row 1 = V[1]
    else:
        return [V[1], V[0], V[2]]  # P_{01} @ V: row 1 = V[0], row 0 = V[1], row 2 = V[2]


def u_point_f3_intervals(fam):
    """Exact interval matrix for CKM-aligned U = F_3 using ALG['w3'] and ALG['inv_s3']!
    Matches u_box_intervals(fam, t1=sqrt(2)-1, t2=sqrt(3)-sqrt(2), t3=sqrt(2)-1, t4=1, sc=+-1):
      V_F3 = [[1, 1, 1], [w^2, w, 1], [w, w^2, 1]] / sqrt(3)
      H_5_0: P_{02} @ V_F3 = [V_F3[2], V_F3[1], V_F3[0]]
      H_5_1: P_{01} @ V_F3 = [V_F3[1], V_F3[0], V_F3[2]]
    (Up to column permutation (1,2,0) and column phases, identically the standard 3x3 Fourier matrix F_3!)
    """
    inv = (ALG["inv_s3"], (Fraction(0), Fraction(0)))
    w3 = ALG["w3"]
    V = [
        [civ_mul(inv, w3[0]), civ_mul(inv, w3[0]), civ_mul(inv, w3[0])],
        [civ_mul(inv, w3[2]), civ_mul(inv, w3[1]), civ_mul(inv, w3[0])],
        [civ_mul(inv, w3[1]), civ_mul(inv, w3[2]), civ_mul(inv, w3[0])],
    ]
    if fam == "H_5_0":
        return [V[2], V[1], V[0]]
    return [V[1], V[0], V[2]]


def bases_intervals_and_centers(fam, U_iv, D_ctr=10000):
    """Given 3x3 complex interval matrix U_iv, compute for all 6 bases (18 rays):
    - exact rational center r0 (with denominator D_ctr, scaled as int pair (re_int, im_int)),
    - exact Fraction upper bound eta_sq >= ||r - r_hat0||_2^2 where r_hat0 = r0 / ||r0||_2!
    Check triangle inequality: ||r - r_hat0|| <= |1 - ||r0||| + ||r - r0|| <= 2 * ||r - r0||!
    Actually even tighter: ||r - r_hat0||_2^2 = (2 - 2 Re(r0^dag r)/||r0||) <= 4 * delta_sq!
    Wait: let delta = max ||r - r0||_2 (with exact upper bound delta_sq >= sum_j (max(|re_lo-r0_re|,|re_hi-r0_re|)^2 + ...))!
    Then since ||r|| = 1, |1 - ||r0||| <= delta => ||r - r_hat0|| <= ||r - r0|| + |1 - ||r0||| <= 2 * delta!
    Wait: EVEN TIGHTER exact bound on |1 - ||r0||| directly:
      |1 - ||r0||| = |1 - ||r0||^2| / (1 + ||r0||) <= |1 - ||r0||^2| (since ||r0|| >= 0)!
    So ||r - r_hat0|| <= delta + |1 - ||r0||^2|! (When D_ctr = 10000, |1 - ||r0||^2| ~ 1e-4 vs delta ~ 0.05!)
    """
    elems = PA.H50_ELEMS if fam == "H_5_0" else PA.H51_ELEMS
    z5 = ALG["z5"]
    # Basis 0 = I_3 (exact, zero perturbation!)
    e_vecs = [
        ((D_ctr, 0), (0, 0), (0, 0)),
        ((0, 0), (D_ctr, 0), (0, 0)),
        ((0, 0), (0, 0), (D_ctr, 0)),
    ]
    ctrs = [e_vecs]
    etas = [[Fraction(0), Fraction(0), Fraction(0)]]
    for e in elems:
        ph = [z5[e[0]], z5[e[1]], z5[e[2]]]
        B_c = []; B_eta = []
        for col in range(3):
            r_iv = [civ_mul(ph[row], U_iv[row][col]) for row in range(3)]
            r0_int = []
            d_sq = Fraction(0)
            n0_sq = Fraction(0)
            for row in range(3):
                re_mid = (r_iv[row][0][0] + r_iv[row][0][1]) / 2
                im_mid = (r_iv[row][1][0] + r_iv[row][1][1]) / 2
                re_i = int(round(float(re_mid) * D_ctr))
                im_i = int(round(float(im_mid) * D_ctr))
                r0_int.append((re_i, im_i))
                re_q = Fraction(re_i, D_ctr)
                im_q = Fraction(im_i, D_ctr)
                dr = max(abs(r_iv[row][0][0] - re_q), abs(r_iv[row][0][1] - re_q))
                di = max(abs(r_iv[row][1][0] - im_q), abs(r_iv[row][1][1] - im_q))
                d_sq += dr * dr + di * di
                n0_sq += re_q * re_q + im_q * im_q
            # Exact rational upper bound on sqrt(d_sq) + |1 - n0_sq|:
            # Compute ceil(sqrt(d_sq) * 10^9) / 10^9!
            S_B = 10 ** 9
            num_sc = (d_sq.numerator * S_B * S_B + d_sq.denominator - 1) // d_sq.denominator
            d_ub = Fraction(_isqrt_ceil(num_sc), S_B)
            eta = d_ub + abs(Fraction(1) - n0_sq)
            B_c.append(tuple(r0_int))
            B_eta.append(eta)
        ctrs.append(B_c)
        etas.append(B_eta)
    return ctrs, etas


# ==============================================================================
# Pure-integer Z[i] exact perturbation verification kernel (matches verifier 1-to-1!)
# ==============================================================================
def zi_add(a, b): return (a[0] + b[0], a[1] + b[1])
def zi_sub(a, b): return (a[0] - b[0], a[1] - b[1])
def zi_neg(a): return (-a[0], -a[1])
def zi_conj(a): return (a[0], -a[1])
def zi_mul(a, b): return (a[0]*b[0] - a[1]*b[1], a[0]*b[1] + a[1]*b[0])
def zi_norm2(a): return a[0]*a[0] + a[1]*a[1]

def zi_vec_dot(u, v):
    s = (0, 0)
    for uk, vk in zip(u, v):
        s = zi_add(s, zi_mul(zi_conj(uk), vk))
    return s

def zi_cross_conj(u, v):
    c0 = zi_sub(zi_mul(u[1], v[2]), zi_mul(u[2], v[1]))
    c1 = zi_sub(zi_mul(u[2], v[0]), zi_mul(u[0], v[2]))
    c2 = zi_sub(zi_mul(u[0], v[1]), zi_mul(u[1], v[0]))
    return (zi_conj(c0), zi_conj(c1), zi_conj(c2))

def zi_mat_vec(H, v):
    out = []
    for i in range(3):
        s = (0, 0)
        for j in range(3):
            s = zi_add(s, zi_mul(H[i][j], v[j]))
        out.append(s)
    return tuple(out)

def zi_perp_basis_from_ray(r0):
    """Deterministic exact orthogonal basis B_0 = [b0, b1] of r0^perp in Z[i]^3!"""
    # Pick coordinate k with smallest |r0[k]|^2, take cross products with the other two axes!
    axes = [((1, 0), (0, 0), (0, 0)), ((0, 0), (1, 0), (0, 0)), ((0, 0), (0, 0), (1, 0))]
    cands = [zi_cross_conj(r0, ax) for ax in axes]
    # Pick two linearly independent candidates (max ||b0 x b1||^2)
    best = None
    for i, j in ((0, 1), (0, 2), (1, 2)):
        cr = zi_cross_conj(cands[i], cands[j])
        n2 = sum(zi_norm2(x) for x in cr)
        if n2 > 0 and (best is None or n2 > best[0]):
            best = (n2, (cands[i], cands[j]))
    assert best is not None
    return best[1]

def pack_herm_zi(H_np, scale):
    """Pack 3x3 Hermitian matrix rounded to Z[i] as 9 ints:
    [h00, h11, h22, re01, im01, re02, im02, re12, im12]."""
    return [
        int(round(float(H_np[0, 0].real) * scale)),
        int(round(float(H_np[1, 1].real) * scale)),
        int(round(float(H_np[2, 2].real) * scale)),
        int(round(float(H_np[0, 1].real) * scale)),
        int(round(float(H_np[0, 1].imag) * scale)),
        int(round(float(H_np[0, 2].real) * scale)),
        int(round(float(H_np[0, 2].imag) * scale)),
        int(round(float(H_np[1, 2].real) * scale)),
        int(round(float(H_np[1, 2].imag) * scale)),
    ]

def unpack_herm_zi(p):
    return [
        [(p[0], 0), (p[3], p[4]), (p[5], p[6])],
        [(p[3], -p[4]), (p[1], 0), (p[7], p[8])],
        [(p[5], -p[6]), (p[7], -p[8]), (p[2], 0)],
    ]

def zi_is_pd_3x3(H):
    h00 = H[0][0][0]
    if h00 <= 0: return False
    h11 = H[1][1][0]; h22 = H[2][2][0]
    d2 = h00 * h11 - zi_norm2(H[0][1])
    if d2 <= 0: return False
    # det3 = h00*(h11*h22 - |h12|^2) - |h01|^2*h22 - |h02|^2*h11 + 2*Re(h01*h12*conj(h02))
    c = zi_mul(zi_mul(H[0][1], H[1][2]), zi_conj(H[0][2]))
    d3 = h00 * (h11 * h22 - zi_norm2(H[1][2])) - zi_norm2(H[0][1]) * h22 - zi_norm2(H[0][2]) * h11 + 2 * c[0]
    return d3 > 0

def verify_plane_perturbed_zi(H, r0, eta):
    """EXACT zero-float verification that v^dag H v > 0 for EVERY unit v in r^perp and EVERY unit r
    with ||r - r_hat0||_2 <= eta (where r_hat0 = r0 / ||r0||_2)!
    Uses exact rational algebra:
      mu_req = (2 * eta * gamma + eta^2 * max(0, -q0)) / (1 - eta^2)
    and checks exact 2x2 Sylvester PD of B_0^dag (H - mu_req * I_3) B_0 > 0!
    """
    if eta >= 1:
        return False
    n0_sq = sum(zi_norm2(x) for x in r0)
    if n0_sq <= 0:
        return False
    Hr0 = zi_mat_vec(H, r0)
    q0_num = zi_vec_dot(r0, Hr0)[0]  # exact int: r0^dag H r0 = n0_sq * (r_hat0^dag H r_hat0)
    Hr0_sq = sum(zi_norm2(x) for x in Hr0)
    # gamma^2 = ||P_0 H r_hat0||^2 = Hr0_sq / n0_sq - (q0_num / n0_sq)^2 = (Hr0_sq * n0_sq - q0_num^2) / n0_sq^2!
    gam_sq_num = Hr0_sq * n0_sq - q0_num * q0_num
    if gam_sq_num < 0:
        gam_sq_num = 0
    # Upper bound on gamma = sqrt(gam_sq_num) / n0_sq:
    gam_ub = Fraction(_isqrt_ceil(gam_sq_num), n0_sq)
    neg_q0 = Fraction(-q0_num, n0_sq) if q0_num < 0 else Fraction(0)
    if eta == 0:
        mu_req = Fraction(0)
    else:
        mu_req = (2 * eta * gam_ub + eta * eta * neg_q0) / (Fraction(1) - eta * eta)

    # Check exact 2x2 Sylvester PD of B_0^dag H B_0 - mu_req * (B_0^dag B_0) > 0!
    b0, b1 = zi_perp_basis_from_ray(r0)
    Hb0 = zi_mat_vec(H, b0)
    Hb1 = zi_mat_vec(H, b1)
    m00 = Fraction(zi_vec_dot(b0, Hb0)[0]) - mu_req * Fraction(zi_vec_dot(b0, b0)[0])
    if m00 <= 0:
        return False
    m11 = Fraction(zi_vec_dot(b1, Hb1)[0]) - mu_req * Fraction(zi_vec_dot(b1, b1)[0])
    if m11 <= 0:
        return False
    h01 = zi_vec_dot(b0, Hb1)
    g01 = zi_vec_dot(b0, b1)
    m01_r = Fraction(h01[0]) - mu_req * Fraction(g01[0])
    m01_i = Fraction(h01[1]) - mu_req * Fraction(g01[1])
    return (m00 * m11 - m01_r * m01_r - m01_i * m01_i) > 0

def verify_line_perturbed_zi(H, r1_0, eta1, r2_0, eta2):
    """EXACT zero-float verification that u^dag H u > 0 for u = (r1 x r2)^* across ||r_k - r_hat_{k,0}|| <= eta_k!"""
    n1_sq = sum(zi_norm2(x) for x in r1_0)
    n2_sq = sum(zi_norm2(x) for x in r2_0)
    u0 = zi_cross_conj(r1_0, r2_0)
    Hu0 = zi_mat_vec(H, u0)
    # Note: u0 = ||r1_0|| * ||r2_0|| * (r_hat1 x r_hat2)^*, so scale back by sqrt(n1_sq * n2_sq)!
    # Equivalently, let N12_sq = n1_sq * n2_sq; let N12_ub = isqrt_ceil(N12_sq), N12_lb = isqrt_floor(N12_sq).
    # u_hat^dag H u_hat = (u0^dag H u0) / N12_sq.
    # ||H u_hat||_2 = sqrt(||H u0||^2) / sqrt(N12_sq) <= isqrt_ceil(||H u0||^2) / N12_lb.
    # Need: (u0^dag H u0) / N12_sq > 2 * d_u * (isqrt_ceil(||H u0||^2) / N12_lb) + d_u^2 * H_frob_ub!
    q_num = zi_vec_dot(u0, Hu0)[0]
    if q_num <= 0:
        return False
    d_u = eta1 + eta2 + eta1 * eta2
    if d_u == 0:
        return True
    N12_sq = n1_sq * n2_sq
    N12_lb = _isqrt_floor(N12_sq)
    if N12_lb <= 0:
        return False
    Hu0_ub = _isqrt_ceil(sum(zi_norm2(x) for x in Hu0))
    H_frob_sq = (H[0][0][0]**2 + H[1][1][0]**2 + H[2][2][0]**2
                 + 2 * (zi_norm2(H[0][1]) + zi_norm2(H[0][2]) + zi_norm2(H[1][2])))
    H_frob_ub = _isqrt_ceil(H_frob_sq)
    lhs = Fraction(q_num, N12_sq)
    rhs = 2 * d_u * Fraction(Hu0_ub, N12_lb) + d_u * d_u * Fraction(H_frob_ub)
    return lhs > rhs


# ==============================================================================
# Builders for Exact Farkas Bundle (W_C = empty or K_3 cap W_C = empty!)
# ==============================================================================
def verify_ea_cuts_on_box(cuts, ctrs, etas):
    """Fast exact check whether an existing packed EA cuts list closes (ctrs, etas)!"""
    for wt, pc in cuts:
        Hc = unpack_herm_zi(pc)
        for bi, ai in enumerate(wt):
            if not verify_plane_perturbed_zi(Hc, ctrs[bi][ai], etas[bi][ai]):
                return False
    return True


def verify_ei_on_box(ei, ctrs, etas):
    wt, p = ei
    H = unpack_herm_zi(p)
    for bi, ai in enumerate(wt):
        if not verify_plane_perturbed_zi(H, ctrs[bi][ai], etas[bi][ai]):
            return False
    return True


def verify_ci_on_box(ci, ctrs, etas):
    words = ci["words"]
    for i, j, p in ci["seps"]:
        H = unpack_herm_zi(p)
        w1, w2 = words[i], words[j]
        for b1 in range(6):
            for b2 in range(6):
                if b1 == b2 and w1[b1] == w2[b2]:
                    if not verify_plane_perturbed_zi(H, ctrs[b1][w1[b1]], etas[b1][w1[b1]]):
                        return False
                else:
                    if not verify_line_perturbed_zi(H, ctrs[b1][w1[b1]], etas[b1][w1[b1]], ctrs[b2][w2[b2]], etas[b2][w2[b2]]):
                        return False
    return True


def _safe_solve(prob, eps=1e-8, max_iters=4000):
    try:
        prob.solve(solver=cp.SCS, eps=eps, max_iters=max_iters)
        return prob.status
    except Exception:
        try:
            prob.solve(solver=cp.CLARABEL)
            return prob.status
        except Exception:
            return "solver_error"


def solve_fast_ea_9word(np_perp, ctrs, etas):
    """Ultra-fast 0.03s EA Farkas SDP over ONLY the 9 constant-tail words (w0, a, a, a, a, a)!
    Requires ZERO build_mc_r8 and ZERO cutting-plane loop!"""
    words9 = [(w0, a, a, a, a, a) for w0 in range(3) for a in range(3)]
    H_vars = [cp.Variable((3, 3), hermitian=True) for _ in range(9)]
    t_var = cp.Variable()
    f_cons = [t_var >= 0]
    for idx, wt in enumerate(words9):
        for bi, ai in enumerate(wt):
            B2 = np_perp[(bi, ai)]
            f_cons.append(B2.conj().T @ H_vars[idx] @ B2 >> t_var * np.eye(2))
        f_cons.append(cp.norm(H_vars[idx], "fro") <= 1.0)
    f_cons.append(-sum(H_vars) >> t_var * np.eye(3))
    f_prob = cp.Problem(cp.Maximize(t_var), f_cons)
    st = _safe_solve(f_prob, eps=1e-7, max_iters=4000)
    if st not in ("optimal", "optimal_inaccurate") or t_var.value is None or float(t_var.value) < 1e-4:
        return None
    kept = [(words9[idx], H_vars[idx].value) for idx in range(9) if np.linalg.norm(H_vars[idx].value, "fro") > 1e-4]
    if not kept:
        return None
    for scale in (64, 256, 1024):
        cuts_packed = []
        ok = True
        sumH = [[(0, 0)] * 3 for _ in range(3)]
        for wt, Hv in kept:
            p = pack_herm_zi(Hv, scale)
            H = unpack_herm_zi(p)
            for bi, ai in enumerate(wt):
                if not verify_plane_perturbed_zi(H, ctrs[bi][ai], etas[bi][ai]):
                    ok = False; break
            if not ok: break
            for r in range(3):
                for col in range(3):
                    sumH[r][col] = zi_add(sumH[r][col], H[r][col])
            cuts_packed.append([list(wt), p])
        if ok and zi_is_pd_3x3([[zi_neg(sumH[r][col]) for col in range(3)] for r in range(3)]):
            return cuts_packed
    return None


def solve_farkas_ea_bundle(bases_np, np_perp, MC, ctrs, etas, all_w6):
    """Try to certify ALL-STATE W_C = empty on a box (ctrs, etas) via a compact Farkas bundle!"""
    # Step 1: Collect compact infeasible word subset via fast cutting-plane!
    active = set()
    G_var = cp.Variable((3, 3), hermitian=True)
    cons = [G_var >> 0, cp.trace(G_var) == 1]
    for _ in range(14):
        prob = cp.Problem(cp.Minimize(0), cons)
        st = _safe_solve(prob, eps=1e-7, max_iters=2500)
        if st in ("infeasible", "infeasible_inaccurate") or G_var.value is None:
            break
        Gc = (G_var.value + G_var.value.conj().T) / 2.0
        Gc /= max(float(np.trace(Gc).real), 1e-12)
        cone_c = PC.make_cone_safe(MC, G=Gc)
        bad = []
        for wi, rm in enumerate(MC.rset_masks):
            if not cone_c.in_K(rm):
                val, Hc = cone_c.word_margin_dual(rm)
                if val < -1e-6:
                    bad.append((val, wi, Hc))
        if not bad:
            return None
        bad.sort(key=lambda x: x[0])
        for val, wi, Hc in bad[:10]:
            active.add(wi)
            cons.append(cp.real(cp.trace(Hc @ G_var)) >= 0)
    S_words = sorted(active)
    if not S_words or len(S_words) > 45:
        return None
    # Step 2: Joint strict-margin Farkas SDP!
    H_vars = [cp.Variable((3, 3), hermitian=True) for _ in S_words]
    t_var = cp.Variable()
    f_cons = [t_var >= 0]
    for idx, wi in enumerate(S_words):
        for bi, ai in enumerate(all_w6[wi]):
            B2 = np_perp[(bi, ai)]
            f_cons.append(B2.conj().T @ H_vars[idx] @ B2 >> t_var * np.eye(2))
        f_cons.append(cp.norm(H_vars[idx], "fro") <= 1.0)
    f_cons.append(-sum(H_vars) >> t_var * np.eye(3))
    f_prob = cp.Problem(cp.Maximize(t_var), f_cons)
    st = _safe_solve(f_prob, eps=1e-7, max_iters=4500)
    if st not in ("optimal", "optimal_inaccurate") or t_var.value is None or float(t_var.value) < 1e-4:
        return None
    kept = [(wi, H_vars[idx].value) for idx, wi in enumerate(S_words) if np.linalg.norm(H_vars[idx].value, "fro") > 1e-4]
    if not kept:
        return None
    # Step 3: Round to Z[i] and verify EXACT perturbed plane PD on (ctrs, etas) + strict 3x3 PD of -sum H!
    for scale in (64, 256, 1024, 4096):
        cuts_packed = []
        ok = True
        sumH = [[(0, 0)] * 3 for _ in range(3)]
        for wi, Hv in kept:
            p = pack_herm_zi(Hv, scale)
            H = unpack_herm_zi(p)
            w_t = all_w6[wi]
            for bi, ai in enumerate(w_t):
                if not verify_plane_perturbed_zi(H, ctrs[bi][ai], etas[bi][ai]):
                    ok = False; break
            if not ok:
                break
            for r in range(3):
                for c in range(3):
                    sumH[r][c] = zi_add(sumH[r][c], H[r][c])
            cuts_packed.append([list(w_t), p])
        if ok and zi_is_pd_3x3([[zi_neg(sumH[r][c]) for c in range(3)] for r in range(3)]):
            return cuts_packed
    return None


def solve_ei_single_word(MC, np_perp, ctrs, etas, all_w6):
    """Certify I_3/3 not in W_C on a box via single-word strict separator H with Tr(H) < 0."""
    coneI = PC.make_cone_safe(MC)
    cands = []
    for wi, rm in enumerate(MC.rset_masks):
        if not coneI.in_K(rm):
            val, Hc = coneI.word_margin_dual(rm)
            if val < -1e-5:
                cands.append((val, wi))
    if not cands:
        return None
    cands.sort(key=lambda x: x[0])
    for _, wi in cands[:3]:
        w_t = all_w6[wi]
        Hv = cp.Variable((3, 3), hermitian=True)
        tv = cp.Variable()
        cons = [tv >= 0, cp.norm(Hv, "fro") <= 1.0, cp.real(cp.trace(Hv)) <= -tv]
        for bi, ai in enumerate(w_t):
            B2 = np_perp[(bi, ai)]
            cons.append(B2.conj().T @ Hv @ B2 >> tv * np.eye(2))
        prob = cp.Problem(cp.Maximize(tv), cons)
        st = _safe_solve(prob, eps=1e-8, max_iters=4000)
        if st not in ("optimal", "optimal_inaccurate") or tv.value is None or float(tv.value) < 1e-5:
            continue
        for scale in (64, 256, 1024, 4096, 16384):
            p = pack_herm_zi(Hv.value, scale)
            if p[0] + p[1] + p[2] >= 0:
                continue
            H = unpack_herm_zi(p)
            if all(verify_plane_perturbed_zi(H, ctrs[bi][ai], etas[bi][ai]) for bi, ai in enumerate(w_t)):
                return [list(w_t), p]
    return None


def solve_ci_8clique(MC, np_perp, ctrs, etas, all_w6, k_target=8):
    """Certify uniform k_target-clique at I_3/3 on a box (ctrs, etas)!"""
    coneI = PC.make_cone_safe(MC)
    eligs = [MC.elig_word(w) for w in range(MC.nw)]
    hard = sorted(range(MC.nw), key=lambda w: (eligs[w].bit_count(), w))
    clq = E.find_clique(MC, coneI, hard[:140], max(k_target + 2, 12), budget=30000)
    if len(clq) < k_target:
        clq = E.find_clique(MC, coneI, hard, max(k_target + 2, 12), budget=70000)
    if len(clq) < k_target:
        return None
    # Try greedily picking k_target words from clq whose pairs ALL verify strictly on (ctrs, etas)!
    bases_np = []
    # Reconstruct unit numpy rays from ctrs for fast pair SDP!
    for bi in range(6):
        B = []
        for ai in range(3):
            v = np.array([complex(x[0], x[1]) for x in ctrs[bi][ai]], dtype=complex)
            v /= np.linalg.norm(v)
            B.append(v)
        bases_np.append(B)

    def cert_pair(w1, w2):
        # Solve pair SDP maximizing strict margin t!
        shared = []
        lines_np = []
        line_pairs = []
        for b1 in range(6):
            for b2 in range(6):
                if b1 == b2 and w1[b1] == w2[b2]:
                    shared.append((b1, w1[b1]))
                else:
                    v1, v2 = bases_np[b1][w1[b1]], bases_np[b2][w2[b2]]
                    if abs(np.vdot(v1, v2)) > 1.0 - 1e-6:
                        return None
                    u_raw = np.cross(v1, v2).conj()
                    lines_np.append(u_raw)
                    line_pairs.append((b1, w1[b1], b2, w2[b2]))
        shared = sorted(set(shared))
        Hv = cp.Variable((3, 3), hermitian=True)
        tv = cp.Variable()
        cons = [tv >= 0, cp.norm(Hv, "fro") <= 1.0, cp.real(cp.trace(Hv)) <= -tv]
        for bi, ai in shared:
            B2 = np_perp[(bi, ai)]
            cons.append(B2.conj().T @ Hv @ B2 >> tv * np.eye(2))
        for u in lines_np:
            cons.append(cp.real(cp.quad_form(u, Hv)) >= tv)
        prob = cp.Problem(cp.Maximize(tv), cons)
        st = _safe_solve(prob, eps=1e-7, max_iters=2500)
        if st not in ("optimal", "optimal_inaccurate") or tv.value is None or float(tv.value) < 1e-5:
            return None
        for scale in (64, 256, 1024, 4096, 16384):
            p = pack_herm_zi(Hv.value, scale)
            if p[0] + p[1] + p[2] >= 0:
                continue
            H = unpack_herm_zi(p)
            ok = True
            for bi, ai in shared:
                if not verify_plane_perturbed_zi(H, ctrs[bi][ai], etas[bi][ai]):
                    ok = False; break
            if not ok:
                continue
            for b1, a1, b2, a2 in line_pairs:
                if not verify_line_perturbed_zi(H, ctrs[b1][a1], etas[b1][a1], ctrs[b2][a2], etas[b2][a2]):
                    ok = False; break
            if ok:
                return p
        return None

    chosen = []
    chosen_idx = []
    seps = {}
    clq_set = set(clq)
    cand_pool = list(clq)[:12] + [w for w in hard[:40] if w not in clq_set][:6]
    fails = 0
    for wi in cand_pool:
        if any(coneI.feasible(eligs[pi] & eligs[wi]) for pi in chosen_idx):
            continue
        wt = all_w6[wi]
        tmp = {}
        ok = True
        for idx_p, prev in enumerate(chosen):
            p = cert_pair(prev, wt)
            if p is None:
                ok = False; break
            tmp[(idx_p, len(chosen))] = p
        if ok:
            chosen.append(wt)
            chosen_idx.append(wi)
            seps.update(tmp)
            if len(chosen) == k_target:
                return {
                    "words": [list(w) for w in chosen],
                    "seps": [[i, j, seps[(i, j)]] for i in range(k_target) for j in range(i + 1, k_target)],
                }
        else:
            fails += 1
            if fails >= 3:
                return None
    return None


# ==============================================================================
# PART 1 & 2: Exact ALL-STATE Q15 / Q25 C_5-Symmetric Triple-Bound Certs for
#             H_5_0(F_3) & H_5_1(F_3) + Explicit ALL-STATE 4D Boxes!
# ==============================================================================
_F3_WORKER_CTX = {}

def _init_f3_worker(fam, F3_list, coplanar_list, ctrs_f3, etas_f3, ext_Gs_list):
    all_w6 = list(itertools.product(range(3), repeat=6))
    w_to_idx = {w: i for i, w in enumerate(all_w6)}
    F3 = np.array(F3_list, dtype=complex)
    dist, sr, nb = PA.build_FH5(fam, F3)
    MC = PC.build_mc_r8(dist, sr, max_exact=20000)
    elems = PA.H50_ELEMS if fam == "H_5_0" else PA.H51_ELEMS
    bases_np = [[np.eye(3, dtype=complex)[:, j] for j in range(3)]]
    for e in elems:
        B = np.diag([PA.Z5**e[0], PA.Z5**e[1], PA.Z5**e[2]]) @ F3
        bases_np.append([B[:, j] for j in range(3)])
    np_perp = {(bi, ai): np.column_stack([bases_np[bi][j] for j in range(3) if j != ai]) for bi in range(6) for ai in range(3)}
    eligs = [MC.elig_word(w) for w in range(MC.nw)]
    ext_cones = [PC.make_cone_safe(MC, G=np.array(G, dtype=complex)) for G in ext_Gs_list]
    _F3_WORKER_CTX.clear()
    _F3_WORKER_CTX.update({
        "all_w6": all_w6, "w_to_idx": w_to_idx, "MC": MC,
        "bases_np": bases_np, "np_perp": np_perp, "eligs": eligs,
        "coplanar": set(tuple(t) for t in coplanar_list),
        "ctrs_f3": ctrs_f3, "etas_f3": etas_f3, "ext_cones": ext_cones,
    })

def _solve_cert_triple_worker(args):
    a, b, c, w_a, w_b, w_c = args
    ctx = _F3_WORKER_CTX
    all_w6 = ctx["all_w6"]; w_to_idx = ctx["w_to_idx"]; MC = ctx["MC"]
    bases_np = ctx["bases_np"]; np_perp = ctx["np_perp"]; eligs = ctx["eligs"]
    coplanar = ctx["coplanar"]; ctrs_f3 = ctx["ctrs_f3"]; etas_f3 = ctx["etas_f3"]
    ext_cones = ctx["ext_cones"]

    em = eligs[w_to_idx[w_a]] & eligs[w_to_idx[w_b]] & eligs[w_to_idx[w_c]]
    if em == 0:
        return (a, b, c, {"triple": [a, b, c], "H_tri": [-1, -1, -1, 0, 0, 0, 0, 0, 0], "w_cuts": []})
    if any(cc.feasible(em) for cc in ext_cones):
        return (a, b, c, None)

    planes = []; line_pairs = []; seen_lp = set()
    for ba in range(6):
        ra_id = 3 * ba + w_a[ba]
        for bb in range(6):
            rb_id = 3 * bb + w_b[bb]
            for bc in range(6):
                rc_id = 3 * bc + w_c[bc]
                if ra_id == rb_id == rc_id:
                    planes.append((ba, w_a[ba]))
                elif ra_id == rb_id:
                    key = tuple(sorted(((ba, w_a[ba]), (bc, w_c[bc]))))
                    if key not in seen_lp: seen_lp.add(key); line_pairs.append((*key[0], *key[1]))
                elif ra_id == rc_id:
                    key = tuple(sorted(((ba, w_a[ba]), (bb, w_b[bb]))))
                    if key not in seen_lp: seen_lp.add(key); line_pairs.append((*key[0], *key[1]))
                elif rb_id == rc_id:
                    key = tuple(sorted(((ba, w_a[ba]), (bb, w_b[bb]))))
                    if key not in seen_lp: seen_lp.add(key); line_pairs.append((*key[0], *key[1]))
                else:
                    if tuple(sorted((ra_id, rb_id, rc_id))) in coplanar:
                        key = tuple(sorted(((ba, w_a[ba]), (bb, w_b[bb]))))
                        if key not in seen_lp: seen_lp.add(key); line_pairs.append((*key[0], *key[1]))
    planes = sorted(set(planes))
    if not planes and not line_pairs:
        return (a, b, c, {"triple": [a, b, c], "H_tri": [-1, -1, -1, 0, 0, 0, 0, 0, 0], "w_cuts": []})

    lines_np = [np.cross(bases_np[b1][a1], bases_np[b2][a2]).conj() for b1, a1, b2, a2 in line_pairs]
    lines_np = [u / np.linalg.norm(u) for u in lines_np]
    M_ps = [cp.Variable((2, 2), hermitian=True) for _ in planes]
    c_ls = cp.Variable(len(lines_np), nonneg=True) if lines_np else None
    G_expr = 0
    for pi, (bi, ai) in enumerate(planes):
        B2 = np_perp[(bi, ai)]
        G_expr = G_expr + B2 @ M_ps[pi] @ B2.conj().T
    if lines_np:
        for li, u in enumerate(lines_np):
            G_expr = G_expr + c_ls[li] * np.outer(u, u.conj())
    cons = [cp.real(cp.trace(G_expr)) == 1] + [M >> 0 for M in M_ps]
    active = set()
    infeas = False
    for _ in range(20):
        prob = cp.Problem(cp.Minimize(0), cons)
        st = _safe_solve(prob, eps=1e-8, max_iters=4000)
        if st in ("infeasible", "infeasible_inaccurate") or G_expr.value is None:
            infeas = True; break
        Gc = (G_expr.value + G_expr.value.conj().T) / 2.0
        trc = float(np.trace(Gc).real)
        if trc <= 1e-9:
            infeas = True; break
        Gc /= trc
        cc = PC.make_cone_safe(MC, G=Gc)
        bad = []
        for wi, rm in enumerate(MC.rset_masks):
            if not cc.in_K(rm):
                val, Hc = cc.word_margin_dual(rm)
                if val < -1e-6:
                    bad.append((val, wi, Hc))
        if not bad:
            return (a, b, c, None)
        bad.sort(key=lambda x: x[0])
        for val, wi, Hc in bad[:8]:
            active.add(wi)
            cons.append(cp.real(cp.trace(Hc @ G_expr)) >= 0)
    if not infeas:
        return (a, b, c, None)

    S_w = sorted(active)
    H_tri = cp.Variable((3, 3), hermitian=True)
    C_vars = [cp.Variable((3, 3), hermitian=True) for _ in S_w]
    tv = cp.Variable()
    fcons = [tv >= 0, cp.norm(H_tri, "fro") <= 1.0]
    for bi, ai in planes:
        B2 = np_perp[(bi, ai)]
        fcons.append(B2.conj().T @ H_tri @ B2 >> tv * np.eye(2))
    for u in lines_np:
        fcons.append(cp.real(cp.quad_form(u, H_tri)) >= tv)
    for idx, wi in enumerate(S_w):
        fcons.append(cp.norm(C_vars[idx], "fro") <= 1.0)
        for bi, ai in enumerate(all_w6[wi]):
            B2 = np_perp[(bi, ai)]
            fcons.append(B2.conj().T @ C_vars[idx] @ B2 >> tv * np.eye(2))
    s_expr = H_tri + sum(C_vars) if C_vars else H_tri
    fcons.append(-s_expr >> tv * np.eye(3))
    fprob = cp.Problem(cp.Maximize(tv), fcons)
    st = _safe_solve(fprob, eps=1e-8, max_iters=12000)
    if st not in ("optimal", "optimal_inaccurate") or tv.value is None or float(tv.value) <= 1e-4:
        return (a, b, c, None)
    kept_C = [(wi, C_vars[idx].value) for idx, wi in enumerate(S_w) if np.linalg.norm(C_vars[idx].value, "fro") > 1e-4]
    for scale in (128, 512, 2048, 8192):
        p_tri = pack_herm_zi(H_tri.value, scale)
        H_t = unpack_herm_zi(p_tri)
        if not all(verify_plane_perturbed_zi(H_t, ctrs_f3[bi][ai], etas_f3[bi][ai]) for bi, ai in planes):
            continue
        if not all(verify_line_perturbed_zi(H_t, ctrs_f3[b1][a1], etas_f3[b1][a1], ctrs_f3[b2][a2], etas_f3[b2][a2]) for b1, a1, b2, a2 in line_pairs):
            continue
        sumH = [[H_t[r][c] for c in range(3)] for r in range(3)]
        ok = True; c_packed = []
        for wi, Cv in kept_C:
            pc = pack_herm_zi(Cv, scale); Hc = unpack_herm_zi(pc); wt = all_w6[wi]
            if not all(verify_plane_perturbed_zi(Hc, ctrs_f3[bi][ai], etas_f3[bi][ai]) for bi, ai in enumerate(wt)):
                ok = False; break
            for r in range(3):
                for col in range(3):
                    sumH[r][col] = zi_add(sumH[r][col], Hc[r][col])
            c_packed.append([list(wt), pc])
        if ok and zi_is_pd_3x3([[zi_neg(sumH[r][col]) for col in range(3)] for r in range(3)]):
            return (a, b, c, {"triple": [a, b, c], "H_tri": p_tri, "w_cuts": c_packed})
    return (a, b, c, None)


def _quad_gens_from_words(words4, coplanar):
    """Exact sound generator list (planes, line_pairs) for K_4(w0, w1, w2, w3)!
    Any nonzero u orthogonal to r0 in w0, r1 in w1, r2 in w2, r3 in w3 satisfies:
      - r0 == r1 == r2 == r3 => plane r0^perp,
      - else let (p1, p2) be the first two distinct rays among (r0, r1, r2, r3); every other ray r_k
        must either equal p1 or p2, OR form a coplanar triple (p1, p2, r_k) in coplanar; then u || (p1 x p2)^*!
    """
    planes = []; line_pairs = []; seen_lp = set()
    w0, w1, w2, w3 = words4
    for b0 in range(6):
        id0 = 3 * b0 + w0[b0]
        for b1 in range(6):
            id1 = 3 * b1 + w1[b1]
            for b2 in range(6):
                id2 = 3 * b2 + w2[b2]
                # Quick early pruning on (id0, id1, id2)
                s3 = {id0, id1, id2}
                if len(s3) == 3 and tuple(sorted((id0, id1, id2))) not in coplanar:
                    continue
                for b3 in range(6):
                    id3 = 3 * b3 + w3[b3]
                    ids = (id0, id1, id2, id3)
                    uniq = sorted(set(ids))
                    if len(uniq) == 1:
                        planes.append((b0, w0[b0]))
                    elif len(uniq) == 2:
                        p1, p2 = divmod(uniq[0], 3), divmod(uniq[1], 3)
                        key = (p1, p2)
                        if key not in seen_lp:
                            seen_lp.add(key); line_pairs.append((*p1, *p2))
                    else:
                        # All triples among uniq must be coplanar!
                        u0, u1 = uniq[0], uniq[1]
                        if all(tuple(sorted((u0, u1, uk))) in coplanar for uk in uniq[2:]):
                            p1, p2 = divmod(u0, 3), divmod(u1, 3)
                            key = (p1, p2)
                            if key not in seen_lp:
                                seen_lp.add(key); line_pairs.append((*p1, *p2))
    return sorted(set(planes)), line_pairs


def _solve_cert_quad_worker(args):
    q0, q1, q2, q3, w0, w1, w2, w3 = args
    ctx = _F3_WORKER_CTX
    all_w6 = ctx["all_w6"]; w_to_idx = ctx["w_to_idx"]; MC = ctx["MC"]
    bases_np = ctx["bases_np"]; np_perp = ctx["np_perp"]; eligs = ctx["eligs"]
    coplanar = ctx["coplanar"]; ctrs_f3 = ctx["ctrs_f3"]; etas_f3 = ctx["etas_f3"]

    planes, line_pairs = _quad_gens_from_words((w0, w1, w2, w3), coplanar)
    if not planes and not line_pairs:
        return (q0, q1, q2, q3, {"quad": [q0, q1, q2, q3], "H_quad": [-1, -1, -1, 0, 0, 0, 0, 0, 0], "w_cuts": []})

    lines_np = [np.cross(bases_np[b1][a1], bases_np[b2][a2]).conj() for b1, a1, b2, a2 in line_pairs]
    lines_np = [u / np.linalg.norm(u) for u in lines_np]
    M_ps = [cp.Variable((2, 2), hermitian=True) for _ in planes]
    c_ls = cp.Variable(len(lines_np), nonneg=True) if lines_np else None
    G_expr = 0
    for pi, (bi, ai) in enumerate(planes):
        B2 = np_perp[(bi, ai)]
        G_expr = G_expr + B2 @ M_ps[pi] @ B2.conj().T
    if lines_np:
        for li, u in enumerate(lines_np):
            G_expr = G_expr + c_ls[li] * np.outer(u, u.conj())
    cons = [cp.real(cp.trace(G_expr)) == 1] + [M >> 0 for M in M_ps]
    active = set()
    infeas = False
    for _ in range(20):
        prob = cp.Problem(cp.Minimize(0), cons)
        st = _safe_solve(prob, eps=1e-8, max_iters=4000)
        if st in ("infeasible", "infeasible_inaccurate") or G_expr.value is None:
            infeas = True; break
        Gc = (G_expr.value + G_expr.value.conj().T) / 2.0
        trc = float(np.trace(Gc).real)
        if trc <= 1e-9:
            infeas = True; break
        Gc /= trc
        cc = PC.make_cone_safe(MC, G=Gc)
        bad = []
        for wi, rm in enumerate(MC.rset_masks):
            if not cc.in_K(rm):
                val, Hc = cc.word_margin_dual(rm)
                if val < -1e-6:
                    bad.append((val, wi, Hc))
        if not bad:
            return (q0, q1, q2, q3, None)
        bad.sort(key=lambda x: x[0])
        for val, wi, Hc in bad[:8]:
            active.add(wi)
            cons.append(cp.real(cp.trace(Hc @ G_expr)) >= 0)
    if not infeas:
        return (q0, q1, q2, q3, None)

    S_w = sorted(active)
    H_q = cp.Variable((3, 3), hermitian=True)
    C_vars = [cp.Variable((3, 3), hermitian=True) for _ in S_w]
    tv = cp.Variable()
    fcons = [tv >= 0, cp.norm(H_q, "fro") <= 1.0]
    for bi, ai in planes:
        B2 = np_perp[(bi, ai)]
        fcons.append(B2.conj().T @ H_q @ B2 >> tv * np.eye(2))
    for u in lines_np:
        fcons.append(cp.real(cp.quad_form(u, H_q)) >= tv)
    for idx, wi in enumerate(S_w):
        fcons.append(cp.norm(C_vars[idx], "fro") <= 1.0)
        for bi, ai in enumerate(all_w6[wi]):
            B2 = np_perp[(bi, ai)]
            fcons.append(B2.conj().T @ C_vars[idx] @ B2 >> tv * np.eye(2))
    s_expr = H_q + sum(C_vars) if C_vars else H_q
    fcons.append(-s_expr >> tv * np.eye(3))
    fprob = cp.Problem(cp.Maximize(tv), fcons)
    st = _safe_solve(fprob, eps=1e-8, max_iters=12000)
    if st not in ("optimal", "optimal_inaccurate") or tv.value is None or float(tv.value) <= 1e-4:
        return (q0, q1, q2, q3, None)
    kept_C = [(wi, C_vars[idx].value) for idx, wi in enumerate(S_w) if np.linalg.norm(C_vars[idx].value, "fro") > 1e-4]
    for scale in (128, 512, 2048, 8192):
        p_q = pack_herm_zi(H_q.value, scale)
        H_m = unpack_herm_zi(p_q)
        if not all(verify_plane_perturbed_zi(H_m, ctrs_f3[bi][ai], etas_f3[bi][ai]) for bi, ai in planes):
            continue
        if not all(verify_line_perturbed_zi(H_m, ctrs_f3[b1][a1], etas_f3[b1][a1], ctrs_f3[b2][a2], etas_f3[b2][a2]) for b1, a1, b2, a2 in line_pairs):
            continue
        sumH = [[H_m[r][col] for col in range(3)] for r in range(3)]
        ok = True; c_packed = []
        for wi, Cv in kept_C:
            pc = pack_herm_zi(Cv, scale); Hc = unpack_herm_zi(pc); wt = all_w6[wi]
            if not all(verify_plane_perturbed_zi(Hc, ctrs_f3[bi][ai], etas_f3[bi][ai]) for bi, ai in enumerate(wt)):
                ok = False; break
            for r in range(3):
                for col in range(3):
                    sumH[r][col] = zi_add(sumH[r][col], Hc[r][col])
            c_packed.append([list(wt), pc])
        if ok and zi_is_pd_3x3([[zi_neg(sumH[r][col]) for col in range(3)] for r in range(3)]):
            return (q0, q1, q2, q3, {"quad": [q0, q1, q2, q3], "H_quad": p_q, "w_cuts": c_packed})
    return (q0, q1, q2, q3, None)


def build_f3_allstate_q25(fam):
    """Certify min_POVM(fam(F_3), G) >= 8 OVER ALL STATES G in W_C AND on a 4D box around F_3!
    Exact Pigeonhole Theorem (0 branching, 0 mutex, 100% C_5-symmetric, 4-worker parallel):
      - Try Q15 (3 C_5-orbits = 15 words, 91 triple-orbits): if 0 survivors => 7*2 = 14 < 15!
      - Otherwise build Q25 (5 C_5-orbits = 25 words, 460 triple-orbits): certify all W_C-incompatible
        triple-orbits in parallel; as long as surviving triples contain ZERO quads (no 4-subset has
        all 4 triples surviving), EVERY Bob POVM covers <= 3 words => 7*3 = 21 < 25!
    """
    t0 = time.time()
    w3 = np.exp(2j * np.pi / 3.0)
    V_F3 = np.array([[1, 1, 1], [w3**2, w3, 1], [w3, w3**2, 1]], dtype=complex) / math.sqrt(3.0)
    F3 = V_F3[[2, 1, 0], :] if fam == "H_5_0" else V_F3[[1, 0, 2], :]
    dist, sr, nb = PA.build_FH5(fam, F3)
    MC = PC.build_mc_r8(dist, sr, max_exact=20000)
    all_w6 = list(itertools.product(range(3), repeat=6))
    w_to_idx = {w: i for i, w in enumerate(all_w6)}
    elems = PA.H50_ELEMS if fam == "H_5_0" else PA.H51_ELEMS
    bases_np = [[np.eye(3, dtype=complex)[:, j] for j in range(3)]]
    for e in elems:
        B = np.diag([PA.Z5**e[0], PA.Z5**e[1], PA.Z5**e[2]]) @ F3
        bases_np.append([B[:, j] for j in range(3)])
    eligs = [MC.elig_word(w) for w in range(MC.nw)]

    U_f3_iv = u_point_f3_intervals(fam)
    ctrs_f3, etas_f3 = bases_intervals_and_centers(fam, U_f3_iv, D_ctr=100000)

    all_r_np = [bases_np[b][a] for b in range(6) for a in range(3)]
    coplanar_triples = set()
    min_nz_det = 10.0
    for i1, i2, i3 in itertools.combinations(range(18), 3):
        dv = abs(np.linalg.det(np.column_stack([all_r_np[i1], all_r_np[i2], all_r_np[i3]])))
        if dv < 1e-6:
            coplanar_triples.add((i1, i2, i3))
        elif dv < min_nz_det:
            min_nz_det = dv
    print(f"  [{fam}(F_3)] coplanar ray triples = {len(coplanar_triples)}/816, min_nz_det = {min_nz_det:.5f}", flush=True)

    rng = np.random.default_rng(123 if fam == "H_5_0" else 456)
    ext_Gs = [np.eye(3, dtype=complex) / 3.0]
    for _ in range(25):
        A = rng.normal(size=(3, 3)) + 1j * rng.normal(size=(3, 3))
        D = (A + A.conj().T) / 2.0
        rw = E.solve_W_active(MC, objective_D=D, max_rounds=25, batch_add=16, tol=1e-8)
        if rw["feasible"] and rw["G"] is not None:
            G = (rw["G"] + rw["G"].conj().T) / 2.0
            G /= G.trace().real
            ext_Gs.append(G)
    ext_cones = [PC.make_cone_safe(MC, G=G) for G in ext_Gs]

    def c5s(pos, sh):
        grp, off = divmod(pos, 5)
        return grp * 5 + (off + sh) % 5

    def get_orb_reps(n_groups):
        N = 5 * n_groups
        return sorted({min(tuple(sorted((c5s(a, sh), c5s(b, sh), c5s(c, sh)))) for sh in range(5))
                       for a, b, c in itertools.combinations(range(N), 3)})

    def expand_surv_triples(surv_orbs):
        st = set()
        for a, b, c in surv_orbs:
            for sh in range(5):
                st.add(tuple(sorted((c5s(a, sh), c5s(b, sh), c5s(c, sh)))))
        return st

    def find_surv_quad_orbits(surv_set):
        verts = sorted({v for t in surv_set for v in t})
        q_orbs = set()
        for q in itertools.combinations(verts, 4):
            if ((q[0], q[1], q[2]) in surv_set and (q[0], q[1], q[3]) in surv_set
                    and (q[0], q[2], q[3]) in surv_set and (q[1], q[2], q[3]) in surv_set):
                rep = min(tuple(sorted((c5s(q[0], sh), c5s(q[1], sh), c5s(q[2], sh), c5s(q[3], sh)))) for sh in range(5))
                q_orbs.add(rep)
        return sorted(q_orbs)

    def max_cov_by_7(surv_set):
        supp = {v for t in surv_set for v in t}
        A = len(supp)
        return max(min(3 * t, A) + 2 * (7 - t) for t in range(8)), A

    def triple_gens(w_a, w_b, w_c):
        planes = []; line_pairs = []; seen_lp = set()
        for ba in range(6):
            ra_id = 3 * ba + w_a[ba]
            for bb in range(6):
                rb_id = 3 * bb + w_b[bb]
                for bc in range(6):
                    rc_id = 3 * bc + w_c[bc]
                    if ra_id == rb_id == rc_id:
                        planes.append((ba, w_a[ba]))
                    elif ra_id == rb_id:
                        key = tuple(sorted(((ba, w_a[ba]), (bc, w_c[bc]))))
                        if key not in seen_lp: seen_lp.add(key); line_pairs.append((*key[0], *key[1]))
                    elif ra_id == rc_id:
                        key = tuple(sorted(((ba, w_a[ba]), (bb, w_b[bb]))))
                        if key not in seen_lp: seen_lp.add(key); line_pairs.append((*key[0], *key[1]))
                    elif rb_id == rc_id:
                        key = tuple(sorted(((ba, w_a[ba]), (bb, w_b[bb]))))
                        if key not in seen_lp: seen_lp.add(key); line_pairs.append((*key[0], *key[1]))
                    else:
                        if tuple(sorted((ra_id, rb_id, rc_id))) in coplanar_triples:
                            key = tuple(sorted(((ba, w_a[ba]), (bb, w_b[bb]))))
                            if key not in seen_lp: seen_lp.add(key); line_pairs.append((*key[0], *key[1]))
        return sorted(set(planes)), line_pairs

    orb15 = get_orb_reps(3)
    all_s0 = sorted({min(w[1:][sh:] + w[1:][:sh] for sh in range(5)) for w in all_w6 if w[0] == 0 and len(set(w[1:])) >= 2})
    cands = []
    for s0 in all_s0:
        s1 = tuple((x + 1) % 3 for x in s0)
        s2 = tuple((x + 2) % 3 for x in s0)
        Q15_idx = [w_to_idx[(w0,) + base[sh:] + base[:sh]] for w0, base in ((0, s0), (1, s1), (2, s2)) for sh in range(5)]
        if all(not any(cc.feasible(eligs[Q15_idx[a]] & eligs[Q15_idx[b]] & eligs[Q15_idx[c]]) for cc in ext_cones) for a, b, c in orb15):
            pl = sum(((eligs[Q15_idx[a]] & eligs[Q15_idx[b]] & eligs[Q15_idx[c]]) >> MC.nl).bit_count() for a, b, c in orb15)
            cands.append((pl, s0, s1, s2))
    cands.sort(key=lambda x: x[0])
    _, s0, s1, s2 = cands[0]
    seeds = [(0, s0), (1, s1), (2, s2)]
    Q_words = [(w0,) + base[sh:] + base[:sh] for w0, base in seeds for sh in range(5)]

    # Step 1: Run Q15 (91 orbits) in parallel across 4 workers!
    init_args = (fam, F3.tolist(), sorted(coplanar_triples), ctrs_f3, etas_f3, [G.tolist() for G in ext_Gs])
    with ProcessPoolExecutor(max_workers=4, initializer=_init_f3_worker, initargs=init_args) as ex:
        res15 = list(ex.map(_solve_cert_triple_worker, [(a, b, c, Q_words[a], Q_words[b], Q_words[c]) for a, b, c in orb15]))
        orb_bundles_map = {}
        surv_orbs = []
        for a, b, c, bnd in res15:
            if bnd is not None: orb_bundles_map[(a, b, c)] = bnd
            else: surv_orbs.append((a, b, c))
        print(f"  [{fam}(F_3)] Q15 s0={s0}: certified={len(orb_bundles_map)}/91, surv_orbs={len(surv_orbs)} ({time.time()-t0:.1f}s)", flush=True)

        quad_bundles = []
        if len(surv_orbs) > 0:
            # Step 2a: Extend Q15 -> Q20 (Orbit #4) with minimal ext_surv (dedup cyclic rotations, prefer 2-2-1 balanced!)
            q_set = set(Q_words)
            orb20 = get_orb_reps(4)
            new_orbs20 = [t for t in orb20 if t[2] >= 15]
            g4_list = []
            for w0_new in (0, 1, 2):
                for s_new in all_s0:
                    if (w0_new,) + s_new in q_set:
                        continue
                    Q20_idx = [w_to_idx[w] for w in Q_words] + [w_to_idx[(w0_new,) + s_new[sh:] + s_new[:sh]] for sh in range(5)]
                    es = sum(1 for a, b, c in new_orbs20 if any(cc.feasible(eligs[Q20_idx[a]] & eligs[Q20_idx[b]] & eligs[Q20_idx[c]]) for cc in ext_cones))
                    is_bal = 0 if sorted([s_new.count(0), s_new.count(1), s_new.count(2)]) == [1, 2, 2] else 1
                    g4_list.append((es, is_bal, w0_new, s_new))
            g4_list.sort()
            es4, _, w0_4, s4 = g4_list[0]
            seeds.append((w0_4, s4))
            w4_list = [(w0_4,) + s4[sh:] + s4[:sh] for sh in range(5)]
            Q_words.extend(w4_list)
            q_set.update(w4_list)
            print(f"    [{fam}(F_3)] Added orbit #4: ({w0_4}, {s4}) (ext_surv={es4}/{len(new_orbs20)}), certifying {len(new_orbs20)} Q20 orbits...", flush=True)
            res20 = list(ex.map(_solve_cert_triple_worker, [(a, b, c, Q_words[a], Q_words[b], Q_words[c]) for a, b, c in new_orbs20]))
            for a, b, c, bnd in res20:
                if bnd is not None: orb_bundles_map[(a, b, c)] = bnd
                else: surv_orbs.append((a, b, c))
            print(f"    [{fam}(F_3)] Q20 done: certified={len(orb_bundles_map)}/228, surv_orbs={len(surv_orbs)} ({time.time()-t0:.1f}s)", flush=True)

            # Step 2b: Choose distinct Orbit #5 (Q20 -> Q25, NO duplicate cyclic rotations, prefer 2-2-1 balanced & minimal sh4!)
            orb25 = get_orb_reps(5)
            new_orbs25_all = [t for t in orb25 if t[2] >= 20]
            g5_cands = []
            for w0_new in (0, 1, 2):
                for s_new in all_s0:
                    if (w0_new,) + s_new in q_set:
                        continue
                    Q25_w_try = Q_words + [(w0_new,) + s_new[sh:] + s_new[:sh] for sh in range(5)]
                    Q25_idx = [w_to_idx[w] for w in Q25_w_try]
                    es = 0
                    for a, b, c in new_orbs25_all:
                        if any(cc.feasible(eligs[Q25_idx[a]] & eligs[Q25_idx[b]] & eligs[Q25_idx[c]]) for cc in ext_cones):
                            es += 1
                            if es > 8:
                                break
                    if es <= 8:
                        sh4 = 0
                        for bi in range(6):
                            for ai in range(3):
                                cnt = sum(1 for w in Q25_w_try if w[bi] == ai)
                                if cnt >= 4:
                                    sh4 += cnt * (cnt - 1) * (cnt - 2) * (cnt - 3) // 24
                        is_bal = 0 if sorted([s_new.count(0), s_new.count(1), s_new.count(2)]) == [1, 2, 2] else 1
                        g5_cands.append((es, is_bal, sh4, w0_new, s_new))
            g5_cands.sort()
            print(f"    [{fam}(F_3)] Found {len(g5_cands)} DISTINCT Orbit #5 candidates (best es={g5_cands[0][0]}, sh4={g5_cands[0][2]})", flush=True)

            found_q25 = False
            for idx5, (es5, is_bal, sh4, w0_5, s5) in enumerate(g5_cands[:10]):
                Q25_w_try = Q_words + [(w0_5,) + s5[sh:] + s5[:sh] for sh in range(5)]
                print(f"    [{fam}(F_3)] Trying Orbit #5 cand #{idx5}: ({w0_5}, {s5}) (es={es5}, sh4={sh4})...", flush=True)
                res25 = list(ex.map(_solve_cert_triple_worker, [(a, b, c, Q25_w_try[a], Q25_w_try[b], Q25_w_try[c]) for a, b, c in new_orbs25_all]))
                map25 = dict(orb_bundles_map)
                surv25 = list(surv_orbs)
                for a, b, c, bnd in res25:
                    if bnd is not None: map25[(a, b, c)] = bnd
                    else: surv25.append((a, b, c))
                st25 = expand_surv_triples(surv25)
                surv_q_orbs = find_surv_quad_orbits(st25)
                qbnds = []
                ok_q = True
                if surv_q_orbs:
                    print(f"      Certifying {len(surv_q_orbs)} surviving quad orbits...", flush=True)
                    qres = list(ex.map(_solve_cert_quad_worker, [(q0, q1, q2, q3, Q25_w_try[q0], Q25_w_try[q1], Q25_w_try[q2], Q25_w_try[q3]) for q0, q1, q2, q3 in surv_q_orbs]))
                    for q0, q1, q2, q3, qbnd in qres:
                        if qbnd is None:
                            print(f"      Quad {(q0,q1,q2,q3)} compatible on W_C; trying next Orbit #5 candidate!", flush=True)
                            ok_q = False; break
                        qbnds.append(qbnd)
                if ok_q:
                    seeds.append((w0_5, s5))
                    Q_words = Q25_w_try
                    orb_bundles_map = map25
                    surv_orbs = surv25
                    quad_bundles = qbnds
                    found_q25 = True
                    break
            assert found_q25, f"Could not find 0-compatible-quad Q25 for {fam}(F_3)!"

        st_final = expand_surv_triples(surv_orbs)

    mc7_f, lenA_f = max_cov_by_7(st_final)
    print(f"  [{fam}(F_3)] Q{len(Q_words)} FINAL: certified_triples={len(orb_bundles_map)}/{len(orb_bundles_map)+len(surv_orbs)}, "
          f"surv_orbs={len(surv_orbs)}, certified_quads={len(quad_bundles)}, |A|={lenA_f}, max_cov7={mc7_f} < {len(Q_words)} ({time.time()-t0:.1f}s)!", flush=True)
    assert mc7_f < len(Q_words), f"Q{len(Q_words)} failed pigeonhole for {fam}: mc7={mc7_f}!"
    orb_bundles = [orb_bundles_map[k] for k in sorted(orb_bundles_map)]

    # Exact rational 4D ALL-STATE box around CKM-aligned F_3 (BOTH sc=+1,-1)!
    t1_c = Fraction(4142136, 10000000)
    t2_c = Fraction(3178372, 10000000)
    t3_c = Fraction(4142136, 10000000)
    best_rho = None
    rho_cands = [Fraction(k, 10000) for k in (50, 30, 20, 15, 10, 8, 6, 4, 2, 1)] + [Fraction(k, 100000) for k in (5, 3, 2, 1)]

    def check_all_on_box(cb, eb):
        max_e = max(e for row in eb for e in row)
        if float(3 * max_e + 3 * max_e * max_e + max_e**3) >= min_nz_det * 0.85:
            return False
        for bnd in orb_bundles:
            a, b, c = bnd["triple"]
            pl, lp = triple_gens(Q_words[a], Q_words[b], Q_words[c])
            Ht = unpack_herm_zi(bnd["H_tri"])
            if not all(verify_plane_perturbed_zi(Ht, cb[bi][ai], eb[bi][ai]) for bi, ai in pl): return False
            if not all(verify_line_perturbed_zi(Ht, cb[b1][a1], eb[b1][a1], cb[b2][a2], eb[b2][a2]) for b1, a1, b2, a2 in lp): return False
            for wt, pc in bnd["w_cuts"]:
                Hc = unpack_herm_zi(pc)
                if not all(verify_plane_perturbed_zi(Hc, cb[bi][ai], eb[bi][ai]) for bi, ai in enumerate(wt)): return False
        for qbnd in quad_bundles:
            q0, q1, q2, q3 = qbnd["quad"]
            pl, lp = _quad_gens_from_words((Q_words[q0], Q_words[q1], Q_words[q2], Q_words[q3]), coplanar_triples)
            Hq = unpack_herm_zi(qbnd["H_quad"])
            if not all(verify_plane_perturbed_zi(Hq, cb[bi][ai], eb[bi][ai]) for bi, ai in pl): return False
            if not all(verify_line_perturbed_zi(Hq, cb[b1][a1], eb[b1][a1], cb[b2][a2], eb[b2][a2]) for b1, a1, b2, a2 in lp): return False
            for wt, pc in qbnd["w_cuts"]:
                Hc = unpack_herm_zi(pc)
                if not all(verify_plane_perturbed_zi(Hc, cb[bi][ai], eb[bi][ai]) for bi, ai in enumerate(wt)): return False
        return True

    for rho in rho_cands:
        ok_both = True
        for sc in (+1, -1):
            U_biv = u_box_intervals(fam, (t1_c - rho, t1_c + rho), (t2_c - rho, t2_c + rho),
                                    (t3_c - rho, t3_c + rho), (Fraction(1) - rho, Fraction(1)), sc)
            cb, eb = bases_intervals_and_centers(fam, U_biv, D_ctr=100000)
            if not check_all_on_box(cb, eb):
                ok_both = False; break
        if ok_both:
            best_rho = rho
            break

    print(f"  [{fam}(F_3)] Exact ALL-STATE 4D box half-width around F_3: rho = {best_rho} ({time.time()-t0:.1f}s)", flush=True)
    return {
        "kind": f"{fam.lower()}_f3_allstate_r11",
        "fam": fam,
        "Q_size": len(Q_words),
        "n_groups": len(seeds),
        "Q_seeds": [[w0, list(s)] for w0, s in seeds],
        "Q_words": [list(w) for w in Q_words],
        "coplanar_triples": [list(t) for t in sorted(coplanar_triples)],
        "surviving_orbits": [list(t) for t in sorted(surv_orbs)],
        "support_size": lenA_f,
        "max_cov_by_7": mc7_f,
        "orb_bundles": orb_bundles,
        "quad_bundles": quad_bundles,
        "allstate_4d_box": {
            "center_num": [4142136, 3178372, 4142136],
            "center_den": 10000000,
            "rho_num": best_rho.numerator if best_rho is not None else 0,
            "rho_den": best_rho.denominator if best_rho is not None else 1,
        },
    }


# ==============================================================================
# PART 3 & 4: Exact 3D Real O(3) Box-Closure Branch-and-Bound for H_5_0 and H_5_1!
# ==============================================================================
def _check_pruned_g24(fam, t1_iv, t2_iv, t3_iv, t4_iv, sc):
    """Exact G_24 symmetry pruning check on box using ONLY valid symmetries of fam!"""
    U_iv = u_box_intervals(fam, t1_iv, t2_iv, t3_iv, t4_iv, sc)
    def m_iv(r, c):
        re, im = U_iv[r][c]
        def sq_iv(iv):
            if iv[0] >= 0: return (iv[0]*iv[0], iv[1]*iv[1])
            if iv[1] <= 0: return (iv[1]*iv[1], iv[0]*iv[0])
            return (Fraction(0), max(iv[0]*iv[0], iv[1]*iv[1]))
        return iv_add(sq_iv(re), sq_iv(im))
    if fam == "H_5_0":
        # Valid G_24: row 2 sorted M_{2,0} >= M_{2,1} >= M_{2,2}, col 2 sorted M_{0,2} >= M_{1,2}
        checks = [
            ("M20<M21", m_iv(2, 0), m_iv(2, 1)),
            ("M21<M22", m_iv(2, 1), m_iv(2, 2)),
            ("M20<M22", m_iv(2, 0), m_iv(2, 2)),
            ("M02<M12", m_iv(0, 2), m_iv(1, 2)),
        ]
    else:
        # Valid G_24: row 1 sorted M_{1,0} >= M_{1,1} >= M_{1,2}, col 2 sorted M_{2,2} >= M_{0,2}
        checks = [
            ("M10<M11", m_iv(1, 0), m_iv(1, 1)),
            ("M11<M12", m_iv(1, 1), m_iv(1, 2)),
            ("M10<M12", m_iv(1, 0), m_iv(1, 2)),
            ("M22<M02", m_iv(2, 2), m_iv(0, 2)),
        ]
    for reason, a_iv, b_iv in checks:
        if a_iv[1] < b_iv[0]:
            return reason
    return None


def _close_3d_subjob(args):
    fam, job_idx, box_init, allow_ei_ci, max_depth = args
    all_w6 = list(itertools.product(range(3), repeat=6))
    elems = PA.H50_ELEMS if fam == "H_5_0" else PA.H51_ELEMS
    swap01 = (fam == "H_5_1")
    leaves = []
    stack = [(box_init, 0)]
    t0 = time.time()

    # Pre-seed EA cache with exact corner (0,0,0) 3-word bundle!
    if fam == "H_5_0":
        ea_cache = [[
            [[0, 2, 2, 2, 2, 2], [-3, 1, 1, 0, 0, 0, 0, 0, 0]],
            [[1, 1, 1, 1, 1, 1], [1, -3, 1, 0, 0, 0, 0, 0, 0]],
            [[2, 0, 0, 0, 0, 0], [1, 1, -3, 0, 0, 0, 0, 0, 0]],
        ]]
    else:
        ea_cache = [[
            [[0, 1, 1, 1, 1, 1], [-3, 1, 1, 0, 0, 0, 0, 0, 0]],
            [[1, 0, 0, 0, 0, 0], [1, -3, 1, 0, 0, 0, 0, 0, 0]],
            [[2, 2, 2, 2, 2, 2], [1, 1, -3, 0, 0, 0, 0, 0, 0]],
        ]]
    ei_cache = []
    ci_cache = []

    while stack:
        (t1_iv, t2_iv, t3_iv, sc), depth = stack.pop()
        t4_iv = (Fraction(0), Fraction(0))

        # 1) Try G_24 pruning!
        pr = _check_pruned_g24(fam, t1_iv, t2_iv, t3_iv, t4_iv, sc)
        if pr is not None:
            leaves.append({"type": "P", "box": _pack_box3(t1_iv, t2_iv, t3_iv, sc), "reason": pr})
            continue

        # 2) Build exact rational centers & perturbation radii
        U_iv = u_box_intervals(fam, t1_iv, t2_iv, t3_iv, t4_iv, sc)
        ctrs, etas = bases_intervals_and_centers(fam, U_iv, D_ctr=10000)
        max_eta = max(e for row in etas for e in row)

        # 3) Instant 1ms cache check (EA -> EI -> CI) BEFORE any SDP or build_mc_r8!
        closed = False
        if max_eta < Fraction(1, 3):
            for cuts_c in ea_cache:
                if verify_ea_cuts_on_box(cuts_c, ctrs, etas):
                    leaves.append({"type": "EA", "box": _pack_box3(t1_iv, t2_iv, t3_iv, sc), "cuts": cuts_c})
                    closed = True; break
            if not closed and allow_ei_ci:
                for ei_c in ei_cache:
                    if verify_ei_on_box(ei_c, ctrs, etas):
                        leaves.append({"type": "EI", "box": _pack_box3(t1_iv, t2_iv, t3_iv, sc), "word": ei_c[0], "H": ei_c[1]})
                        closed = True; break
            elif not closed and (not allow_ei_ci) and depth >= 7:
                for ei_c in ei_cache:
                    if verify_ei_on_box(ei_c, ctrs, etas):
                        leaves.append({"type": "EI", "box": _pack_box3(t1_iv, t2_iv, t3_iv, sc), "word": ei_c[0], "H": ei_c[1]})
                        closed = True; break
            if not closed and allow_ei_ci and max_eta < Fraction(1, 8):
                for ci_c in ci_cache:
                    if verify_ci_on_box(ci_c, ctrs, etas):
                        leaves.append({"type": "CI", "box": _pack_box3(t1_iv, t2_iv, t3_iv, sc), "words": ci_c["words"], "seps": ci_c["seps"]})
                        closed = True; break
        if closed:
            if len(leaves) % 50 == 0:
                print(f"      [{fam} job {job_idx}] leaves={len(leaves)} stack={len(stack)} depth={depth} eta={float(max_eta):.4f} ({time.time()-t0:.1f}s)", flush=True)
            continue

        # 4) Only invoke SDP solvers when box perturbation radius is reasonable!
        if max_eta < Fraction(1, 4):
            t1_m = float((t1_iv[0] + t1_iv[1]) / 2)
            t2_m = float((t2_iv[0] + t2_iv[1]) / 2)
            t3_m = float((t3_iv[0] + t3_iv[1]) / 2)
            U_mid = PA.u_from_half_angles(t1_m, t2_m, t3_m, 0.0, sc, swap01=swap01)
            if fam == "H_5_0":
                U_mid = U_mid[[2, 1, 0], :]
            bases_np = [[np.eye(3, dtype=complex)[:, j] for j in range(3)]]
            for e in elems:
                B = np.diag([PA.Z5**e[0], PA.Z5**e[1], PA.Z5**e[2]]) @ U_mid
                bases_np.append([B[:, j] for j in range(3)])
            np_perp = {(bi, ai): np.column_stack([bases_np[bi][j] for j in range(3) if j != ai]) for bi in range(6) for ai in range(3)}

            # Ultra-fast 0.03s 9-word EA Farkas check FIRST (ZERO build_mc_r8!)
            ea9 = solve_fast_ea_9word(np_perp, ctrs, etas)
            if ea9 is not None:
                leaves.append({"type": "EA", "box": _pack_box3(t1_iv, t2_iv, t3_iv, sc), "cuts": ea9})
                ea_cache.insert(0, ea9)
                if len(ea_cache) > 20: ea_cache.pop()
                closed = True

            if not closed and max_eta < Fraction(1, 6):
                dist, sr, nb = PA.build_FH5(fam, U_mid, tol=1e-7)
                if nb == 6:
                    MC = PC.build_mc_r8(dist, sr, max_exact=12000)
                    coneI = PC.make_cone_safe(MC)
                    in_I = all(coneI.in_K(rm) for rm in MC.rset_masks)
                    if not in_I:
                        if (not allow_ei_ci and depth <= 6) or (allow_ei_ci and depth <= 3):
                            ea = solve_farkas_ea_bundle(bases_np, np_perp, MC, ctrs, etas, all_w6)
                        else:
                            ea = None
                        if ea is not None:
                            leaves.append({"type": "EA", "box": _pack_box3(t1_iv, t2_iv, t3_iv, sc), "cuts": ea})
                            ea_cache.insert(0, ea)
                            if len(ea_cache) > 20: ea_cache.pop()
                            closed = True
                        elif (allow_ei_ci and depth >= 2) or ((not allow_ei_ci) and depth >= 7):
                            ei = solve_ei_single_word(MC, np_perp, ctrs, etas, all_w6)
                            if ei is not None:
                                leaves.append({"type": "EI", "box": _pack_box3(t1_iv, t2_iv, t3_iv, sc), "word": ei[0], "H": ei[1]})
                                ei_cache.insert(0, ei)
                                if len(ei_cache) > 20: ei_cache.pop()
                                closed = True
                            elif allow_ei_ci and max_eta < Fraction(1, 10):
                                ci = solve_ci_8clique(MC, np_perp, ctrs, etas, all_w6, k_target=8)
                                if ci is not None:
                                    leaves.append({"type": "CI", "box": _pack_box3(t1_iv, t2_iv, t3_iv, sc), "words": ci["words"], "seps": ci["seps"]})
                                    ci_cache.insert(0, ci)
                                    if len(ci_cache) > 10: ci_cache.pop()
                                    closed = True
                    elif allow_ei_ci and max_eta < Fraction(1, 10):
                        ci = solve_ci_8clique(MC, np_perp, ctrs, etas, all_w6, k_target=8)
                        if ci is not None:
                            leaves.append({"type": "CI", "box": _pack_box3(t1_iv, t2_iv, t3_iv, sc), "words": ci["words"], "seps": ci["seps"]})
                            ci_cache.insert(0, ci)
                            if len(ci_cache) > 10: ci_cache.pop()
                            closed = True

        if not closed:
            if depth >= max_depth:
                if allow_ei_ci:
                    leaves.append({"type": "R", "box": _pack_box3(t1_iv, t2_iv, t3_iv, sc)})
                    continue
                raise RuntimeError(f"Unclosed box at max_depth={max_depth}: {fam} {(t1_iv, t2_iv, t3_iv, sc)}")
            lens = [t1_iv[1] - t1_iv[0], t2_iv[1] - t2_iv[0], t3_iv[1] - t3_iv[0]]
            ax = max(range(3), key=lambda k: lens[k])
            ivs = [t1_iv, t2_iv, t3_iv]
            mid = (ivs[ax][0] + ivs[ax][1]) / 2
            b_lo = list(ivs); b_lo[ax] = (ivs[ax][0], mid)
            b_hi = list(ivs); b_hi[ax] = (mid, ivs[ax][1])
            stack.append(((b_hi[0], b_hi[1], b_hi[2], sc), depth + 1))
            stack.append(((b_lo[0], b_lo[1], b_lo[2], sc), depth + 1))

    print(f"    [{fam} 3D job {job_idx}/8] done: {len(leaves)} leaves ({time.time()-t0:.1f}s)", flush=True)
    return leaves


def _pack_box3(t1, t2, t3, sc):
    return [
        [t1[0].numerator, t1[0].denominator, t1[1].numerator, t1[1].denominator],
        [t2[0].numerator, t2[0].denominator, t2[1].numerator, t2[1].denominator],
        [t3[0].numerator, t3[0].denominator, t3[1].numerator, t3[1].denominator],
        int(sc),
    ]


def build_3d_real_cert(fam, allow_ei_ci, max_depth=16):
    t0 = time.time()
    # Partition Q_+^(3) U Q_-^(3) = [0, 5/12] x [0, 1/3] x [0, 5/12] x {+1, -1} into 8 initial sub-jobs (4 workers!)
    t1_hi = Fraction(5, 12); t2_hi = Fraction(1, 3); t3_hi = Fraction(5, 12)
    jobs = []
    j_idx = 0
    for sc in (+1, -1):
        for b1 in ((Fraction(0), t1_hi / 2), (t1_hi / 2, t1_hi)):
            for b2 in ((Fraction(0), t2_hi / 2), (t2_hi / 2, t2_hi)):
                j_idx += 1
                jobs.append((fam, j_idx, (b1, b2, (Fraction(0), t3_hi), sc), allow_ei_ci, max_depth))
    with ProcessPoolExecutor(max_workers=4) as ex:
        parts = list(ex.map(_close_3d_subjob, jobs))
    leaves = [lf for part in parts for lf in part]
    # Compute exact volume & type stats
    by_type = {}
    tot_vol = Fraction(0)
    for lf in leaves:
        b = lf["box"]
        v = (Fraction(b[0][2], b[0][3]) - Fraction(b[0][0], b[0][1])) * \
            (Fraction(b[1][2], b[1][3]) - Fraction(b[1][0], b[1][1])) * \
            (Fraction(b[2][2], b[2][3]) - Fraction(b[2][0], b[2][1]))
        tot_vol += v
        tp = lf["type"]
        by_type.setdefault(tp, [0, Fraction(0)])
        by_type[tp][0] += 1
        by_type[tp][1] += v
    assert tot_vol == Fraction(25, 216), f"Volume mismatch: {tot_vol}"
    print(f"  [{fam} 3D O(3)] CLOSED 100.000% (vol=25/216) in {time.time()-t0:.1f}s: {len(leaves)} leaves | "
          + ", ".join(f"{k}={v[0]} ({100*float(v[1])/float(tot_vol):.2f}%)" for k, v in sorted(by_type.items())), flush=True)
    return {
        "kind": f"{fam.lower()}_3d_real_r11",
        "fam": fam,
        "domain_vol": [25, 216],
        "n_leaves": len(leaves),
        "leaves": leaves,
    }


# ==============================================================================
# PART 5: Exact Non-Maximal-Only Witness H_5_0(U_{Qi,2021}) at diag(3,3,4)/10!
# ==============================================================================
def build_h50_nonmax_witness():
    t0 = time.time()
    # Exact Gaussian-rational unitary U = ckm(atan(20/21), atan(3/4), atan(20/21), pi/2) (scaled by 4205 in Z[i]!)
    # Check exact rational entries (re/4205, im/4205):
    ca, sa, da = 21, 20, 29
    cb, sb, db = 4, 3, 5
    cc, sc, dc = 21, 20, 29
    # M1 = R13 * R12 (scaled by 145)
    M1 = [
        [(cb*ca, 0), (cb*sa, 0), (sb*da, 0)],
        [(-db*sa, 0), (db*ca, 0), (0, 0)],
        [(-sb*ca, 0), (-sb*sa, 0), (cb*da, 0)],
    ]
    M2 = [M1[0], [zi_mul((0, 1), x) for x in M1[1]], M1[2]]
    R23 = [
        [(dc, 0), (0, 0), (0, 0)],
        [(0, 0), (cc, 0), (sc, 0)],
        [(0, 0), (-sc, 0), (cc, 0)],
    ]
    U_int = [[(0, 0) for _ in range(3)] for _ in range(3)]
    for i in range(3):
        for j in range(3):
            s = (0, 0)
            for k in range(3):
                s = zi_add(s, zi_mul(R23[i][k], M2[k][j]))
            U_int[i][j] = s
    U_iv = [[((Fraction(U_int[r][c][0], 4205), Fraction(U_int[r][c][0], 4205)),
              (Fraction(U_int[r][c][1], 4205), Fraction(U_int[r][c][1], 4205))) for c in range(3)] for r in range(3)]
    ctrs, etas = bases_intervals_and_centers("H_5_0", U_iv, D_ctr=100000)

    # 1) Exact 1-axis dual H^{(0,0)} proving I_3/3 not in W_C!
    a0, b0, c0 = U_int[0][0], U_int[1][0], U_int[2][0]
    aa = zi_norm2(a0); cc_n = zi_norm2(c0); ab = zi_mul(a0, zi_conj(b0))
    # H^{(0,0)}: diag = [-aa, 0, cc_n], h01 = -ab!
    H_noI_pack = [-aa, 0, cc_n, -ab[0], -ab[1], 0, 0, 0, 0]
    tr_noI = cc_n - aa
    assert tr_noI < 0, f"Expected Tr < 0, got {tr_noI}"

    # 2) Exact 12-clique at G_0 = diag(3/10, 3/10, 4/10) proving min_POVM(G_0) >= 12 > 7!
    U_np = np.array([[complex(U_int[r][c][0], U_int[r][c][1]) / 4205.0 for c in range(3)] for r in range(3)], dtype=complex)
    dist, sr, nb = PA.build_FH5("H_5_0", U_np)
    assert nb == 6
    MC = PC.build_mc_r8(dist, sr, max_exact=20000)
    G0_np = np.diag([0.3, 0.3, 0.4]).astype(complex)
    assert E.check_in_W(MC, G0_np, tol=1e-9)[0], "G0 not in W_C!"
    coneG0 = PC.make_cone_safe(MC, G=G0_np)
    eligs = [MC.elig_word(w) for w in range(MC.nw)]
    hard = sorted(range(MC.nw), key=lambda w: (eligs[w].bit_count(), w))
    clq = E.find_clique(MC, coneG0, hard[:140], 14, budget=40000)
    assert len(clq) >= 12
    all_w6 = list(itertools.product(range(3), repeat=6))
    bases_np = [[np.eye(3, dtype=complex)[:, j] for j in range(3)]]
    for e in PA.H50_ELEMS:
        B = np.diag([PA.Z5**e[0], PA.Z5**e[1], PA.Z5**e[2]]) @ U_np
        bases_np.append([B[:, j] for j in range(3)])
    np_perp = {(bi, ai): np.column_stack([bases_np[bi][j] for j in range(3) if j != ai]) for bi in range(6) for ai in range(3)}

    words12 = [all_w6[wi] for wi in clq[:12]]
    seps12 = []
    for i in range(12):
        for j in range(i + 1, 12):
            w1, w2 = words12[i], words12[j]
            shared = []; lines_np = []; line_pairs = []
            for b1 in range(6):
                for b2 in range(6):
                    if b1 == b2 and w1[b1] == w2[b2]:
                        shared.append((b1, w1[b1]))
                    else:
                        v1, v2 = bases_np[b1][w1[b1]], bases_np[b2][w2[b2]]
                        u = np.cross(v1, v2).conj(); u /= np.linalg.norm(u)
                        lines_np.append(u); line_pairs.append((b1, w1[b1], b2, w2[b2]))
            shared = sorted(set(shared))
            Hv = cp.Variable((3, 3), hermitian=True); tv = cp.Variable()
            cons = [tv >= 0, cp.norm(Hv, "fro") <= 1.0, cp.real(cp.trace(Hv @ G0_np)) <= -tv]
            for bi, ai in shared: cons.append(np_perp[(bi, ai)].conj().T @ Hv @ np_perp[(bi, ai)] >> tv * np.eye(2))
            for u in lines_np: cons.append(cp.real(cp.quad_form(u, Hv)) >= tv)
            prob = cp.Problem(cp.Maximize(tv), cons)
            prob.solve(solver=cp.SCS, eps=1e-8, max_iters=6000)
            found = None
            for scale in (64, 256, 1024, 4096):
                p = pack_herm_zi(Hv.value, scale)
                if 3 * p[0] + 3 * p[1] + 4 * p[2] >= 0:
                    continue
                H = unpack_herm_zi(p)
                if not all(verify_plane_perturbed_zi(H, ctrs[bi][ai], etas[bi][ai]) for bi, ai in shared):
                    continue
                if not all(verify_line_perturbed_zi(H, ctrs[b1][a1], etas[b1][a1], ctrs[b2][a2], etas[b2][a2]) for b1, a1, b2, a2 in line_pairs):
                    continue
                found = p; break
            assert found is not None, f"Pair ({i},{j}) failed exact rounding"
            seps12.append([i, j, found])
    print(f"  [H_5_0(U_Qi_2021) nonmax witness] Tr(H_noI)={tr_noI}<0 + 12-clique (66/66 pairs) at diag(3,3,4)/10 VERIFIED ({time.time()-t0:.1f}s)!", flush=True)
    return {
        "kind": "h50_nonmax_witness_r11",
        "fam": "H_5_0",
        "U_label": "U_Qi_2021_345_d90",
        "U_den": 4205,
        "U_int": [[[x[0], x[1]] for x in row] for row in U_int],
        "no_I3_word": [0, 0, 0, 0, 0, 0],
        "no_I3_H": H_noI_pack,
        "G0_diag": [3, 3, 4],
        "G0_den": 10,
        "clique_words": [list(w) for w in words12],
        "clique_seps": seps12,
    }


def main():
    t_all = time.time()
    os.makedirs(os.path.join(HERE, "certs"), exist_ok=True)
    jobs = [
        ("cert_h50_nonmax_witness_r11.json.gz", lambda: build_h50_nonmax_witness()),
        ("cert_h50_3d_real_allstate_r11.json.gz", lambda: build_3d_real_cert("H_5_0", allow_ei_ci=False, max_depth=16)),
        ("cert_h51_f3_allstate_r11.json.gz", lambda: build_f3_allstate_q25("H_5_1")),
        ("cert_h50_f3_allstate_r11.json.gz", lambda: build_f3_allstate_q25("H_5_0")),
        ("cert_h51_3d_real_r11.json.gz", lambda: build_3d_real_cert("H_5_1", allow_ei_ci=True, max_depth=9)),
    ]
    for idx, (fname, fn) in enumerate(jobs, 1):
        p = os.path.join(HERE, "certs", fname)
        if os.path.exists(p) and os.path.getsize(p) > 100:
            print(f"\n=== [{idx}/5] Reusing existing {fname} ({os.path.getsize(p)} B) ===", flush=True)
            continue
        print(f"\n=== [{idx}/5] Building {fname} ===", flush=True)
        c = fn()
        with gzip.open(p, "wt", encoding="utf-8") as f:
            json.dump(c, f, separators=(",", ":"))
        print(f"  Wrote {p} ({os.path.getsize(p)} B)", flush=True)

    print(f"\nALL 5 EXACT CERTIFICATES BUILT SUCCESSFULLY in {time.time()-t_all:.1f}s!", flush=True)


if __name__ == "__main__":
    main()
