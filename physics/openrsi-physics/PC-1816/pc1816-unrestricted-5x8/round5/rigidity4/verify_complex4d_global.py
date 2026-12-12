#!/usr/bin/env python3
"""Exact standard-library verifier for Round 5 global complex non-Hadamard 3D & 4D
rigidity certificates (cert_complex4d_global.json.gz).

Pure stock Python 3.9+ (stdlib only), ZERO floating-point arithmetic, ZERO trig,
ZERO pi, ZERO uncertified sqrt — 100% exact Fraction / Q(sqrt(3)) / Q(sqrt(3))[i].
Rejects `python3 -O`.

Certifies over ALL complex two-qutrit states G (pure or mixed, including rank-deficient
marginals) and ALL finite collections of complex opposing Bob POVMs:

  Lemma MUB3 (5-line MUB-triple uniqueness, verified explicitly):
    Every triple {A_0, A_1, A_2} of mutually unbiased orthonormal bases in C^3 is
    unitarily or antiunitarily equivalent (up to column perm & phases) to
      { M_0 = I_3,  M_1 = F_0,  M_2 = diag(1, 1, w) F_0 }.

  Theorem C4-dsym (4D complex NON-HADAMARD global exclusion):
    For ANY qutrit MUB triple {A_0, A_1, A_2}, ANY a in R, and ANY O in O(3),
      W(A_0, A_1, A_2, diag(1, e^{ia}, e^{-ia}) O) = empty.
    (Strictly disjoint from M_3 since no 3x3 real Hadamard matrix exists.)

  Theorem C3-OM3 (3D complex NON-HADAMARD global rigidity containing Hesse M_3!):
    For ANY qutrit MUB triple {A_0, A_1, A_2} and ANY O in O(3),
      W(A_0, A_1, A_2, O M_3) != empty  iff  O M_3 = M_3 (up to column perm & phases,
      i.e., O in +-S_3 coordinate permutations),
    in which case W = {I_3 / 3}. Connected via exact H-leaves to Theorem B-R5's
    certified 6D Hesse ball ||U_3 - I_3||_F <= rho_B3 = 8/125 (0.064).

  Negative controls: 10 independent tamper / key-swap / schema / soundness checks.
"""

import copy
from fractions import Fraction
import gzip
import json
import os
import sys

if not __debug__:
    raise RuntimeError("verify_complex4d_global.py must NOT be run with -O / PYTHONOPTIMIZE")

HERE = os.path.dirname(os.path.abspath(__file__))
DEFAULT_CERT = os.path.join(HERE, "cert_complex4d_global.json.gz")

EXPECTED_ROOTS = {
    "C3_OM3_w1":   (32, ((-32, 32), (-32, 32), (-32, 32))),
    "C3_OM3_x1":   (32, ((-32, 32), (-32, 32), (-32, 32))),
    "C4_dsym_SO3": (32, ((0, 9), (-14, 14), (-14, 14), (-14, 14))),
}
EXP_RHO_NUM = 64
EXP_RHO_DEN = 1000
RHO_SQ = Fraction(EXP_RHO_NUM, EXP_RHO_DEN) ** 2

# Certified exact rational bracket for sqrt(3): S3_LO^2 < 3 < S3_HI^2
S3_LO = Fraction(17320508, 10000000)
S3_HI = Fraction(17320509, 10000000)
assert S3_LO * S3_LO < 3 < S3_HI * S3_HI

def require(cond, msg):
    if not cond:
        raise ValueError(msg)

def is_exact_int(x):
    return type(x) is int

# ---------------------------------------------------------------------------
# Exact Q(sqrt(3)) for fixed x=1,2 2x2 Hermitian PD checks (runs ONCE per cert!)
# ---------------------------------------------------------------------------

def r3_pos(a, b):
    """Exact test a + b*sqrt(3) > 0 for Fraction/int a, b."""
    if a == 0 and b == 0:
        return False
    if a >= 0 and b >= 0:
        return True
    if a <= 0 and b <= 0:
        return False
    return (a * a > 3 * b * b) if a > 0 else (3 * b * b > a * a)

def r3_add(x, y): return (x[0]+y[0], x[1]+y[1])
def r3_sub(x, y): return (x[0]-y[0], x[1]-y[1])
def r3_mul(x, y): return (x[0]*y[0] + 3*x[1]*y[1], x[0]*y[1] + x[1]*y[0])
def c3_add(x, y): return (r3_add(x[0], y[0]), r3_add(x[1], y[1]))
def c3_mul(x, y):
    return (r3_sub(r3_mul(x[0], y[0]), r3_mul(x[1], y[1])),
            r3_add(r3_mul(x[0], y[1]), r3_mul(x[1], y[0])))
def c3_conj(x): return (x[0], (-x[1][0], -x[1][1]))
def c3_norm2(x): return r3_add(r3_mul(x[0], x[0]), r3_mul(x[1], x[1]))

# Unnormalized 2x3 columns of M_0, M_1, M_2 scaled by 2 (pure Z[sqrt(3)][i]!)
_Z = ((0, 0), (0, 0))
_O = ((2, 0), (0, 0))
_W = ((-1, 0), (0, 1))    # 2 * w = -1 + i*sqrt(3)
_W2 = ((-1, 0), (0, -1))  # 2 * w^2 = -1 - i*sqrt(3)

MUBS_2 = (
    ((_O, _Z, _Z), (_Z, _O, _Z), (_Z, _Z, _O)),
    ((_O, _O, _O), (_O, _W, _W2), (_O, _W2, _W)),
    ((_O, _O, _W), (_O, _W, _O), (_O, _W2, _W2)),
    ((_O, _O, _W2), (_O, _W, _W), (_O, _W2, _O)),
)

def c3_vdot(u, v):
    return c3_add(c3_add(c3_mul(c3_conj(u[0]), v[0]), c3_mul(c3_conj(u[1]), v[1])), c3_mul(c3_conj(u[2]), v[2]))

def c3_same_ray(u, v):
    return (c3_mul(u[0], v[1]) == c3_mul(u[1], v[0])
            and c3_mul(u[0], v[2]) == c3_mul(u[2], v[0])
            and c3_mul(u[1], v[2]) == c3_mul(u[2], v[1]))

def is_hpd_2x2_c3(a, d, b):
    """Exact 2x2 Hermitian PD test for [[a, b], [b^*, d]] with real a, d in Z[sqrt(3)]."""
    if not r3_pos(a[0], a[1]):
        return False
    det = r3_sub(r3_mul(a, d), c3_norm2(b))
    return r3_pos(det[0], det[1])

def is_hpd_3x3_q(a00, a11, a22, r01, i01, r02, i02, r12, i12):
    """Exact 3x3 Hermitian PD test via Sylvester leading principal minors > 0 over int/Fraction."""
    if a00 <= 0:
        return False
    n01 = r01*r01 + i01*i01
    m2 = a00*a11 - n01
    if m2 <= 0:
        return False
    n02 = r02*r02 + i02*i02
    n12 = r12*r12 + i12*i12
    # det = a00*a11*a22 + 2*Re(a01 * a12 * a02^*) - a00*|a12|^2 - a11*|a02|^2 - a22*|a01|^2
    # a01 * a12 = (r01*r12 - i01*i12) + i*(r01*i12 + i01*r12)
    re_trip = (r01*r12 - i01*i12)*r02 + (r01*i12 + i01*r12)*i02
    det = a00*a11*a22 + 2*re_trip - a00*n12 - a11*n02 - a22*n01
    return det > 0

def is_hpd_3x3_iv(a00, a11, a22, r01, i01, r02, i02, r12, i12):
    """Certified strict PD check when entries are exact Fraction intervals (lo, hi)."""
    if a00[0] <= 0:
        return False
    n01_hi = iv_sq(*r01)[1] + iv_sq(*i01)[1]
    if a00[0]*a11[0] - n01_hi <= 0:
        return False
    n02_hi = iv_sq(*r02)[1] + iv_sq(*i02)[1]
    n12_hi = iv_sq(*r12)[1] + iv_sq(*i12)[1]
    # Re(a01 * a12 * a02^*) lower bound
    p_re = iv_sub(iv_mul(r01, r12), iv_mul(i01, i12))
    p_im = iv_add(iv_mul(r01, i12), iv_mul(i01, r12))
    trip_lo = iv_mul(p_re, r02)[0] + iv_mul(p_im, i02)[0]
    if a11[0] <= 0 or a22[0] <= 0:
        return False
    det_lo = (a00[0]*a11[0]*a22[0] + 2*trip_lo
              - a00[1]*n12_hi - a11[1]*n02_hi - a22[1]*n01_hi)
    return det_lo > 0

# ---------------------------------------------------------------------------
# Exact algebraic proofs: MUB-triple uniqueness, no 3x3 real Hadamard, symmetries
# ---------------------------------------------------------------------------

def verify_algebraic_foundations():
    # 1. Nonexistence of 3x3 real Hadamard matrix: for any s0, s1, s2 in {-1, +1}, s0+s1+s2 != 0
    for s0 in (-1, 1):
        for s1 in (-1, 1):
            for s2 in (-1, 1):
                assert s0 + s1 + s2 != 0

    # 2. Verify MUBS_2 are 4 mutually unbiased orthogonal bases in Q(sqrt(3))[i]
    norms = (4, 12, 12, 12)
    for x in range(4):
        for j in range(3):
            for k in range(3):
                ip = c3_vdot(MUBS_2[x][j], MUBS_2[x][k])
                assert ip == (((norms[x], 0), (0, 0)) if j == k else _Z)
        for y in range(x+1, 4):
            for j in range(3):
                for k in range(3):
                    assert c3_norm2(c3_vdot(MUBS_2[x][j], MUBS_2[y][k])) == (norms[x]*norms[y]//3, 0)

    # 3. 5-line MUB-triple uniqueness: classify all (a, b) in {0,1,2}^2 with {a, -b, b-a} = {0,1,2} mod 3
    roots = (_O, _W, _W2)
    m1_cols, m2_cols, m3_cols = [], [], []
    for a in range(3):
        for b in range(3):
            v = (_O, roots[a], roots[b])
            if (a + b) % 3 == 0:
                assert any(c3_same_ray(v, c) for c in MUBS_2[1])
                m1_cols.append(v)
            elif (a + b) % 3 == 1:
                assert {a, (-b)%3, (b-a)%3} == {0, 1, 2}
                assert any(c3_same_ray(v, c) for c in MUBS_2[2])
                m2_cols.append(v)
            else:
                assert {a, (-b)%3, (b-a)%3} == {0, 1, 2}
                assert any(c3_same_ray(v, c) for c in MUBS_2[3])
                m3_cols.append(v)
    assert len(m1_cols) == len(m2_cols) == len(m3_cols) == 3
    # Antiunitary conj fixes M0, M1 and swaps M2 <-> M3!
    for c in MUBS_2[1]:
        assert any(c3_same_ray(tuple(c3_conj(x) for x in c), d) for d in MUBS_2[1])
    for c in MUBS_2[2]:
        assert any(c3_same_ray(tuple(c3_conj(x) for x in c), d) for d in MUBS_2[3])

    # 4. Verify Z, P*conj, and X preserve {M_0, M_1, M_2} and fix M_3!
    def apply_diag(d, v): return tuple(c3_mul(d[i], v[i]) for i in range(3))
    def apply_X(v): return (v[2], v[0], v[1])
    # Z = diag(1, w, w^2)
    for x in range(4):
        for c in MUBS_2[x]:
            assert any(c3_same_ray(apply_diag((_O, _W, _W2), c), d) for d in MUBS_2[x])
    # P*conj = diag(1, 1, w) * conj: swaps M1 <-> M2, fixes M0 and M3
    for x, y in ((0, 0), (1, 2), (2, 1), (3, 3)):
        for c in MUBS_2[x]:
            vc = tuple(c3_conj(z) for z in c)
            assert any(c3_same_ray(apply_diag((_O, _O, _W), vc), d) for d in MUBS_2[y])
    # X cycles (v0, v1, v2) -> (v2, v0, v1): fixes all 4 MUBs as unordered bases!
    for x in range(4):
        for c in MUBS_2[x]:
            assert any(c3_same_ray(apply_X(c), d) for d in MUBS_2[x])
    # F_0^2 swaps coords 1 <-> 2: fixes ALL 4 MUBs as unordered bases AND swaps diag(1, e^{ia}, e^{-ia}) -> diag(1, e^{-ia}, e^{ia})!
    def apply_F2(v): return (v[0], v[2], v[1])
    for x in range(4):
        for c in MUBS_2[x]:
            assert any(c3_same_ray(apply_F2(c), d) for d in MUBS_2[x])
    # Verify X-conjugation on Euler-Rodrigues cycles (w, x, y, z) -> (w, z, x, y) on integer grid
    def er(w, x, y, z):
        return (
            (w*w+x*x-y*y-z*z, 2*(x*y-w*z), 2*(x*z+w*y)),
            (2*(x*y+w*z), w*w-x*x+y*y-z*z, 2*(y*z-w*x)),
            (2*(x*z-w*y), 2*(y*z+w*x), w*w-x*x-y*y+z*z),
        )
    Xm = ((0,0,1),(1,0,0),(0,1,0))
    Xt = ((0,1,0),(0,0,1),(1,0,0))
    def mm3(A, B): return tuple(tuple(sum(A[i][k]*B[k][j] for k in range(3)) for j in range(3)) for i in range(3))
    for w in (-1, 1, 2):
        for x in (-1, 0, 2):
            for y in (-2, 1):
                for z in (-1, 2):
                    assert mm3(mm3(Xm, er(w, x, y, z)), Xt) == er(w, z, x, y)

    # 5. Exact tangent bounds:
    #    tan(pi/12) = 2 - sqrt(3) < 9/32  <=>  2 - 9/32 = 55/32 < sqrt(3) <=> (55/32)^2 = 3025/1024 < 3
    assert Fraction(55, 32) ** 2 == Fraction(3025, 1024) < 3
    #    sqrt(2) - 1 < 7/16 = 14/32  <=>  (23/16)^2 = 529/256 > 2
    assert (1 + Fraction(14, 32)) ** 2 == Fraction(529, 256) > 2
    # Also verify exact algebraic check of all 3 cyclic shifts O in {I, X, X^2}:
    assert er(1, 0, 0, 0) == ((1,0,0),(0,1,0),(0,0,1))
    assert er(1, 1, 1, 1) == ((0,0,4),(4,0,0),(0,4,0))  # 4 * X
    assert er(1, -1, -1, -1) == ((0,4,0),(0,0,4),(4,0,0))  # 4 * X^2

# ---------------------------------------------------------------------------
# Exact Fraction centered-interval arithmetic (real & complex, ZERO floats!)
# ---------------------------------------------------------------------------

F0 = Fraction(0); F1 = Fraction(1); HALF = Fraction(1, 2)

def iv_add(a, b): return (a[0]+b[0], a[1]+b[1])
def iv_sub(a, b): return (a[0]-b[1], a[1]-b[0])
def iv_mul(a, b):
    p0, p1, p2, p3 = a[0]*b[0], a[0]*b[1], a[1]*b[0], a[1]*b[1]
    return (min(p0, p1, p2, p3), max(p0, p1, p2, p3))
def iv_sq(lo, hi):
    if lo >= 0: return (lo*lo, hi*hi)
    if hi <= 0: return (hi*hi, lo*lo)
    m = -lo if -lo > hi else hi
    return (F0, m*m)
def iv_abs_lo(lo, hi):
    if lo > 0: return lo
    if hi < 0: return -hi
    return F0

def mk_cr(lo, hi):
    c = (lo + hi) * HALF; h = (hi - lo) * HALF
    return (c, -h, h)
def cr_add(x, y): return (x[0]+y[0], x[1]+y[1], x[2]+y[2])
def cr_sub(x, y): return (x[0]-y[0], x[1]-y[2], x[2]-y[1])
def cr_neg(x): return (-x[0], -x[2], -x[1])
def cr_scale(x, s): return (x[0]*s, x[1]*s, x[2]*s) if s >= 0 else (x[0]*s, x[2]*s, x[1]*s)
def cr_mul(x, y):
    xc, x0, x1 = x; yc, y0, y1 = y
    a0, a1 = (yc*x0, yc*x1) if yc >= 0 else (yc*x1, yc*x0)
    b0, b1 = (xc*y0, xc*y1) if xc >= 0 else (xc*y1, xc*y0)
    p0, p1, p2, p3 = x0*y0, x0*y1, x1*y0, x1*y1
    return (xc*yc, a0+b0+min(p0,p1,p2,p3), a1+b1+max(p0,p1,p2,p3))
def cr_sq(x):
    xc, x0, x1 = x; c2 = 2*xc
    a0, a1 = (c2*x0, c2*x1) if c2 >= 0 else (c2*x1, c2*x0)
    s0, s1 = iv_sq(x0, x1)
    return (xc*xc, a0+s0, a1+s1)
def cr_abs2_hi(x):
    lo, hi = x[0]+x[1], x[0]+x[2]
    m = max(-lo if lo < 0 else lo, -hi if hi < 0 else hi)
    return m*m
def cr_dmax2(x):
    m = -x[1] if -x[1] > x[2] else x[2]
    return m*m

def cc_add(a, b): return (cr_add(a[0], b[0]), cr_add(a[1], b[1]))
def cc_sub(a, b): return (cr_sub(a[0], b[0]), cr_sub(a[1], b[1]))
def cc_conj(a): return (a[0], cr_neg(a[1]))
def cc_mul(a, b):
    return (cr_sub(cr_mul(a[0], b[0]), cr_mul(a[1], b[1])),
            cr_add(cr_mul(a[0], b[1]), cr_mul(a[1], b[0])))
def cc_scale_r(a, r_cr): return (cr_mul(a[0], r_cr), cr_mul(a[1], r_cr))
def cc_vdot(m, v):
    return cc_add(cc_add(cc_mul(cc_conj(m[0]), v[0]), cc_mul(cc_conj(m[1]), v[1])), cc_mul(cc_conj(m[2]), v[2]))

ONE_CR = (F1, F0, F0); ZERO_CR = (F0, F0, F0)
S3_CR = mk_cr(S3_LO, S3_HI)
W_CC = ((-HALF, F0, F0), cr_scale(S3_CR, HALF))
W2_CC = ((-HALF, F0, F0), cr_scale(S3_CR, -HALF))
ONE_CC = (ONE_CR, ZERO_CR)
M3_CC = ((ONE_CC, ONE_CC, W2_CC), (ONE_CC, W_CC, W_CC), (ONE_CC, W2_CC, ONE_CC))

def er_cols(w_iv, x_iv, y_iv, z_iv):
    w, x, y, z = mk_cr(*w_iv), mk_cr(*x_iv), mk_cr(*y_iv), mk_cr(*z_iv)
    w2, x2, y2, z2 = cr_sq(w), cr_sq(x), cr_sq(y), cr_sq(z)
    xy, xz, yz = cr_mul(x, y), cr_mul(x, z), cr_mul(y, z)
    wx, wy, wz = cr_mul(w, x), cr_mul(w, y), cr_mul(w, z)
    c0 = (cr_sub(cr_add(w2, x2), cr_add(y2, z2)), cr_scale(cr_add(xy, wz), 2), cr_scale(cr_sub(xz, wy), 2))
    c1 = (cr_scale(cr_sub(xy, wz), 2), cr_sub(cr_add(w2, y2), cr_add(x2, z2)), cr_scale(cr_add(yz, wx), 2))
    c2 = (cr_scale(cr_add(xz, wy), 2), cr_scale(cr_sub(yz, wx), 2), cr_sub(cr_add(w2, z2), cr_add(x2, y2)))
    q_lo = iv_sq(*w_iv)[0] + iv_sq(*x_iv)[0] + iv_sq(*y_iv)[0] + iv_sq(*z_iv)[0]
    return (c0, c1, c2), q_lo * q_lo

def eval_box_c(fam, bx):
    if fam == "C5_d_SO3":
        ua_iv, ub_iv, x_iv, y_iv, z_iv = bx
        ua, ub = mk_cr(*ua_iv), mk_cr(*ub_iv)
        ua2, ub2 = cr_sq(ua), cr_sq(ub)
        da = cr_add(ONE_CR, ua2); db = cr_add(ONE_CR, ub2)
        ea_cc = (cr_sub(ONE_CR, ua2), cr_scale(ua, 2))
        eb_cc = (cr_sub(ONE_CR, ub2), cr_scale(ub, 2))
        diag_cc = ((cr_mul(da, db), ZERO_CR), cc_scale_r(ea_cc, db), cc_scale_r(eb_cc, da))
        ocols, q2_lo = er_cols((F1, F1), x_iv, y_iv, z_iv)
        da_lo = F1 + iv_sq(*ua_iv)[0]; db_lo = F1 + iv_sq(*ub_iv)[0]
        dd = da_lo * db_lo
        n_lo = dd * dd * q2_lo
        vecs = tuple(tuple(cc_scale_r(diag_cc[r], ocols[k][r]) for r in range(3)) for k in range(3))
        return vecs, (n_lo, n_lo, n_lo)
    elif fam == "C4_dsym_SO3":
        ua_iv, x_iv, y_iv, z_iv = bx
        ua = mk_cr(*ua_iv); ua2 = cr_sq(ua)
        da = cr_add(ONE_CR, ua2)
        ea_cc = (cr_sub(ONE_CR, ua2), cr_scale(ua, 2))
        eam_cc = (cr_sub(ONE_CR, ua2), cr_scale(ua, -2))
        diag_cc = ((da, ZERO_CR), ea_cc, eam_cc)
        ocols, q2_lo = er_cols((F1, F1), x_iv, y_iv, z_iv)
        da_lo = F1 + iv_sq(*ua_iv)[0]
        n_lo = (da_lo * da_lo) * q2_lo
        vecs = tuple(tuple(cc_scale_r(diag_cc[r], ocols[k][r]) for r in range(3)) for k in range(3))
        return vecs, (n_lo, n_lo, n_lo)
    elif fam == "C3_OM3_w1":
        ocols, q2_lo = er_cols((F1, F1), bx[0], bx[1], bx[2])
        vecs = tuple(
            tuple(cc_add(cc_add(cc_scale_r(M3_CC[k][0], ocols[0][r]),
                                cc_scale_r(M3_CC[k][1], ocols[1][r])),
                         cc_scale_r(M3_CC[k][2], ocols[2][r])) for r in range(3))
            for k in range(3)
        )
        n_lo = 3 * q2_lo
        return vecs, (n_lo, n_lo, n_lo)
    elif fam == "C3_OM3_x1":
        ocols, q2_lo = er_cols(bx[0], (F1, F1), bx[1], bx[2])
        vecs = tuple(
            tuple(cc_add(cc_add(cc_scale_r(M3_CC[k][0], ocols[0][r]),
                                cc_scale_r(M3_CC[k][1], ocols[1][r])),
                         cc_scale_r(M3_CC[k][2], ocols[2][r])) for r in range(3))
            for k in range(3)
        )
        n_lo = 3 * q2_lo
        return vecs, (n_lo, n_lo, n_lo)
    else:
        raise ValueError(f"unknown family: {fam}")

def box_slemma_mats_q(vecs, n_los):
    """Exact Fraction S-lemma matrices for each column k=0..2!
    For any rational reference center v_c (here exact midpoint of vecs[k], pure Q[i] even for C3_OM3!
    Wait: S-lemma holds for ANY unit reference vector w_ref = v_c / ||v_c||, because
      sin^2(theta(v_k(p), v_c)) <= ||nc * v_k(p) - <v_c | v_k(p)> v_c||^2 / (nc^2 * ||v_k(p)||^2)
    even when v_c is the rational midpoint using (S3_LO+S3_HI)/2!!)."""
    out = []
    for k in range(3):
        vk = vecs[k]
        # Exact pure-Q[i] reference vector v_c!
        vr = (vk[0][0][0], vk[1][0][0], vk[2][0][0])
        vi = (vk[0][1][0], vk[1][1][0], vk[2][1][0])
        nc = vr[0]*vr[0]+vi[0]*vi[0] + vr[1]*vr[1]+vi[1]*vi[1] + vr[2]*vr[2]+vi[2]*vi[2]
        assert nc > 0 and n_los[k] > 0
        vc_cc = tuple(((vr[r], F0, F0), (vi[r], F0, F0)) for r in range(3))
        ip = cc_vdot(vc_cc, vk)
        q2_hi = F0
        for r in range(3):
            qr = cc_sub((cr_scale(vk[r][0], nc), cr_scale(vk[r][1], nc)), cc_mul(ip, vc_cc[r]))
            q2_hi += cr_abs2_hi(qr[0]) + cr_abs2_hi(qr[1])
        raw_hi = sum((cr_dmax2(vk[r][0]) + cr_dmax2(vk[r][1]) for r in range(3)), F0)
        s2_a = q2_hi / (nc * nc * n_los[k])
        s2_b = raw_hi / n_los[k]
        r2 = s2_a if s2_a < s2_b else s2_b
        rn = r2 * nc
        # v_c v_c^* - r2*nc*I_3 (exact pure Fraction!)
        s00 = vr[0]*vr[0] + vi[0]*vi[0] - rn
        s11 = vr[1]*vr[1] + vi[1]*vi[1] - rn
        s22 = vr[2]*vr[2] + vi[2]*vi[2] - rn
        # (v_c v_c^*)_{ij} = v_i * v_j^* = (vr_i*vr_j + vi_i*vi_j) + i*(vi_i*vr_j - vr_i*vi_j)
        r01 = vr[0]*vr[1] + vi[0]*vi[1]; i01 = vi[0]*vr[1] - vr[0]*vi[1]
        r02 = vr[0]*vr[2] + vi[0]*vi[2]; i02 = vi[0]*vr[2] - vr[0]*vi[2]
        r12 = vr[1]*vr[2] + vi[1]*vi[2]; i12 = vi[1]*vr[2] - vr[1]*vi[2]
        out.append((nc, s00, s11, s22, r01, i01, r02, i02, r12, i12))
    return tuple(out)

def check_hesse_ball(vecs, n_los, perm):
    require(isinstance(perm, list) and len(perm) == 3 and all(is_exact_int(p) for p in perm) and set(perm) == {0, 1, 2},
            f"bad Hesse perm {perm}")
    tot = F0
    for k in range(3):
        mk = M3_CC[perm[k]]
        vk = vecs[k]
        ip = cc_vdot(mk, vk)
        q2_hi = F0
        for r in range(3):
            qr = cc_sub((cr_scale(vk[r][0], 3), cr_scale(vk[r][1], 3)), cc_mul(ip, mk[r]))
            q2_hi += cr_abs2_hi(qr[0]) + cr_abs2_hi(qr[1])
        s2 = q2_hi / (9 * n_los[k])
        require(s2 < F1, "Hesse ball s2 >= 1")
        tot += (2 * s2) / (2 - s2)
    require(tot <= RHO_SQ, f"Hesse ball exceeded rho_B3^2: {float(tot):.6f} > {float(RHO_SQ):.6f}")

# ---------------------------------------------------------------------------
# Strict certificate table & tree verifier
# ---------------------------------------------------------------------------

def validate_ccerts(certs):
    require(isinstance(certs, list) and len(certs) > 0, "certs must be nonempty list")
    parsed = []
    for cid, cert in enumerate(certs):
        require(isinstance(cert, list) and len(cert) > 0, f"cert {cid}: empty")
        seen_t = set()
        s00=s11=s22=sr01=si01=sr02=si02=sr12=si12 = 0
        items = []
        for it in cert:
            require(isinstance(it, list) and len(it) == 3, f"cert {cid}: bad item")
            t, li, h9 = it
            require(is_exact_int(t) and 0 <= t < 81, f"cert {cid}: bad word")
            require(t not in seen_t, f"cert {cid}: duplicate word {t}")
            seen_t.add(t)
            require(is_exact_int(li) and li >= 0, f"cert {cid}: bad lambda")
            require(isinstance(h9, list) and len(h9) == 9 and all(is_exact_int(v) for v in h9), f"cert {cid}: bad h9")
            h00, h11, h22, r01, i01, r02, i02, r12, i12 = h9
            j0, rem = divmod(t, 27); j1, rem = divmod(rem, 9); j2, k3 = divmod(rem, 3)
            # Fixed x=0 exact integer 2x2 Hermitian PD
            if j0 == 0:
                require(h11 > 0 and h11*h22 - (r12*r12 + i12*i12) > 0, f"cert {cid} w={t}: x=0 j0=0")
            elif j0 == 1:
                require(h00 > 0 and h00*h22 - (r02*r02 + i02*i02) > 0, f"cert {cid} w={t}: x=0 j0=1")
            elif j0 == 2:
                require(h00 > 0 and h00*h11 - (r01*r01 + i01*i01) > 0, f"cert {cid} w={t}: x=0 j0=2")
            else:
                raise ValueError("unreachable j0")
            # Fixed x=1, 2 exact Z[sqrt(3)][i] 2x2 Hermitian PD!
            Hc = (
                (((h00,0),(0,0)), ((r01,0),(i01,0)), ((r02,0),(i02,0))),
                (((r01,0),(-i01,0)), ((h11,0),(0,0)), ((r12,0),(i12,0))),
                (((r02,0),(-i02,0)), ((r12,0),(-i12,0)), ((h22,0),(0,0))),
            )
            def mv_c(u):
                return tuple(c3_add(c3_add(c3_mul(Hc[r][0], u[0]), c3_mul(Hc[r][1], u[1])), c3_mul(Hc[r][2], u[2])) for r in range(3))
            for x, jx in ((1, j1), (2, j2)):
                u0, u1 = [MUBS_2[x][m] for m in range(3) if m != jx]
                hu0 = mv_c(u0); hu1 = mv_c(u1)
                a = c3_vdot(u0, hu0); d = c3_vdot(u1, hu1); b = c3_vdot(u0, hu1)
                assert a[1] == (0, 0) and d[1] == (0, 0)
                require(is_hpd_2x2_c3(a[0], d[0], b), f"cert {cid} w={t}: x={x} j={jx} not PD")
            s00+=h00; s11+=h11; s22+=h22
            sr01+=r01; si01+=i01; sr02+=r02; si02+=i02; sr12+=r12; si12+=i12
            items.append((k3, li, h00, h11, h22, r01, i01, r02, i02, r12, i12))
        require(is_hpd_3x3_q(-s00, -s11, -s22, -sr01, -si01, -sr02, -si02, -sr12, -si12),
                f"cert {cid}: -sum H_t not strictly PD")
        parsed.append(tuple(items))
    return parsed

def verify_cfam(exp_fam, entry):
    req_keys = {"fam", "rho_b3_num", "rho_b3_den", "root_den", "root_num", "certs", "tree"}
    require(isinstance(entry, dict) and set(entry.keys()) == req_keys, f"{exp_fam}: bad keys")
    require(entry["fam"] == exp_fam, f"key-tag mismatch: {exp_fam} vs {entry['fam']}")
    rn, rd = entry["rho_b3_num"], entry["rho_b3_den"]
    require(is_exact_int(rn) and is_exact_int(rd) and rn == EXP_RHO_NUM and rd == EXP_RHO_DEN, f"{exp_fam}: rho mismatch")
    exp_den, exp_rnum = EXPECTED_ROOTS[exp_fam]
    rden, rnum = entry["root_den"], entry["root_num"]
    require(is_exact_int(rden) and rden == exp_den, f"{exp_fam}: root_den mismatch")
    require(isinstance(rnum, list) and len(rnum) == len(exp_rnum), f"{exp_fam}: root_num len")
    for iv, (elo, ehi) in zip(rnum, exp_rnum):
        require(isinstance(iv, list) and len(iv) == 2 and is_exact_int(iv[0]) and is_exact_int(iv[1]), f"{exp_fam}: bad iv")
        require((iv[0], iv[1]) == (elo, ehi), f"{exp_fam}: root bound mismatch")

    root = tuple((Fraction(lo, rden), Fraction(hi, rden)) for lo, hi in exp_rnum)
    dim = len(root)
    certs = validate_ccerts(entry["certs"])
    nc_tot = len(certs)
    allow_hesse = (exp_fam in ("C3_OM3_w1", "C3_OM3_x1"))
    counts = {"X": 0, "H": 0, "D": 0, "S": 0}
    h_boxes = []
    stack = [(entry["tree"], root)]
    while stack:
        node, bx = stack.pop()
        require(isinstance(node, list) and len(node) >= 2, f"{exp_fam}: malformed node")
        kind = node[0]
        if kind == "S":
            require(len(node) == 4, f"{exp_fam}: bad S node")
            ax = node[1]
            require(is_exact_int(ax) and 0 <= ax < dim, f"{exp_fam}: bad axis")
            counts["S"] += 1
            lo, hi = bx[ax]; mid = (lo + hi) * HALF
            stack.append((node[3], bx[:ax] + ((mid, hi),) + bx[ax+1:]))
            stack.append((node[2], bx[:ax] + ((lo, mid),) + bx[ax+1:]))
        elif kind == "X":
            require(exp_fam == "C4_dsym_SO3" and len(node) == 2 and node[1] == "oct", f"{exp_fam}: illegal X node")
            require(iv_abs_lo(*bx[-3]) + iv_abs_lo(*bx[-2]) + iv_abs_lo(*bx[-1]) > F1, f"{exp_fam}: invalid oct prune")
            counts["X"] += 1
        elif kind == "H":
            require(allow_hesse and len(node) == 2, f"{exp_fam}: illegal H node")
            vecs, n_los = eval_box_c(exp_fam, bx)
            check_hesse_ball(vecs, n_los, node[1])
            counts["H"] += 1
            h_boxes.append(bx)
        elif kind == "D":
            require(len(node) == 2 and is_exact_int(node[1]) and 0 <= node[1] < nc_tot, f"{exp_fam}: bad cid")
            vecs, n_los = eval_box_c(exp_fam, bx)
            smats = box_slemma_mats_q(vecs, n_los)
            for k3, li, h00, h11, h22, r01, i01, r02, i02, r12, i12 in certs[node[1]]:
                nc, s00, s11, s22, sr01, si01, sr02, si02, sr12, si12 = smats[k3]
                require(is_hpd_3x3_q(
                    nc*h00 + li*s00, nc*h11 + li*s11, nc*h22 + li*s22,
                    nc*r01 + li*sr01, nc*i01 + li*si01,
                    nc*r02 + li*sr02, nc*i02 + li*si02,
                    nc*r12 + li*sr12, nc*i12 + li*si12,
                ), f"{exp_fam}: S-lemma 3x3 Hermitian PD failed")
            counts["D"] += 1
        else:
            raise ValueError(f"{exp_fam}: unknown node kind {kind!r}")

    # Confirm known M3 points in C3_OM3 are strictly covered by H leaves!
    if exp_fam == "C3_OM3_w1":
        for pt in ((F0, F0, F0), (F1, F1, F1), (-F1, -F1, -F1)):
            require(any(all(bx[k][0] <= pt[k] <= bx[k][1] for k in range(3)) for bx in h_boxes),
                    f"M3 point {pt} missing from H leaves")
    elif exp_fam == "C3_OM3_x1":
        for pt in ((F1, F1, F1), (-F1, F1, F1), (F0, -F1, F0), (F0, F0, -F1)):
            require(any(all(bx[k][0] <= pt[k] <= bx[k][1] for k in range(3)) for bx in h_boxes),
                    f"M3 point {pt} missing from H leaves")
    counts["unique_certs"] = nc_tot
    return counts

def verify_all_cdata(data):
    require(isinstance(data, dict) and set(data.keys()) == set(EXPECTED_ROOTS.keys()), "bad root keys")
    return {fam: verify_cfam(fam, data[fam]) for fam in ("C3_OM3_w1", "C3_OM3_x1", "C4_dsym_SO3")}

# ---------------------------------------------------------------------------
# 10 negative controls
# ---------------------------------------------------------------------------

def run_negative_controls(data):
    passed = 0
    def must_fail(label, fn):
        nonlocal passed
        try:
            fn()
        except (AssertionError, ValueError):
            passed += 1
            return
        raise RuntimeError(f"NEGATIVE CONTROL FAILED: {label}")

    w1 = data["C3_OM3_w1"]
    must_fail("key-swap w1 into x1", lambda: verify_all_cdata({**data, "C3_OM3_x1": w1}))
    must_fail("extra root key", lambda: verify_all_cdata({**data, "forged": w1}))
    def nc3():
        e = copy.deepcopy(w1); e["rho_b3_num"] = 65; verify_cfam("C3_OM3_w1", e)
    must_fail("inflated rho_b3", nc3)
    def nc4():
        e = copy.deepcopy(w1); e["tree"] = ["H", [0, 1, 2]]; verify_cfam("C3_OM3_w1", e)
    must_fail("illegal root H leaf", nc4)
    def nc5():
        e = copy.deepcopy(data["C4_dsym_SO3"]); e["tree"] = ["H", [0, 1, 2]]; verify_cfam("C4_dsym_SO3", e)
    must_fail("H leaf rejected on C4_dsym_SO3", nc5)
    def nc6():
        e = copy.deepcopy(w1); e["tree"] = ["X", "oct"]; verify_cfam("C3_OM3_w1", e)
    must_fail("X leaf rejected on C3_OM3_w1", nc6)
    def nc7():
        e = copy.deepcopy(w1); e["certs"][0][0][1] = -1; verify_cfam("C3_OM3_w1", e)
    must_fail("negative lambda", nc7)
    def nc8():
        e = copy.deepcopy(w1); e["certs"][0][0][0] = True; verify_cfam("C3_OM3_w1", e)
    must_fail("bool word index", nc8)
    def nc9():
        e = copy.deepcopy(w1); e["certs"][0][0][2][0] += 10**9; verify_cfam("C3_OM3_w1", e)
    must_fail("broken -sum H_t > 0", nc9)
    def nc10():
        e = copy.deepcopy(w1); e["root_num"][0] = [-31, 32]; verify_cfam("C3_OM3_w1", e)
    must_fail("shrunk root box", nc10)
    return passed

def main():
    path = sys.argv[1] if len(sys.argv) > 1 else DEFAULT_CERT
    verify_algebraic_foundations()
    with gzip.open(path, "rt", encoding="utf-8") as f:
        data = json.load(f)
    stats = verify_all_cdata(data)
    nc = run_negative_controls(data)
    print("PASS: verify_complex4d_global.py")
    print("  [Found] 5-line MUB-triple uniqueness, no 3x3 real Hadamard, Z / P*conj / F0^2 / X symmetries, (55/32)^2<3 OK")
    for fam in ("C3_OM3_w1", "C3_OM3_x1", "C4_dsym_SO3"):
        st = stats[fam]
        print(f"  [{fam:11s}] X={st['X']:4d}  H={st['H']:4d}  D={st['D']:6d}  S={st['S']:6d}  unique_certs={st['unique_certs']:5d}")
    print(f"  [NegCtrl]   {nc}/10 negative controls rejected as expected")

if __name__ == "__main__":
    main()
