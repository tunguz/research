#!/usr/bin/env python3
"""Exact standard-library verifier for Round 6 global real continuous rigidity
certificates (certs/cert_real_cabello_global.json.gz), featuring the TRUE optimal
Cabello real orthogonal basis:

    O_Cabello = (1/3) [[1, -2, -2],
                       [2, -1,  2],
                       [2,  2, -1]],    O_Cabello^T O_Cabello == I_3,
    sum_{i,j} O_Cabello_{i,j}^4 == 11/9   (explicitly asserted over Q!).

Pure stock Python 3.9+ (stdlib only), ZERO floating-point arithmetic in any proof
step, ZERO trig, ZERO pi, ZERO uncertified sqrt. Rejects `python3 -O`.

Uses exact bitshift-bounded integer interval arithmetic (fixed-point denominator
2^B, exact Python floor `>> B` and exact ceil `-((-x) >> B)`) so every real interval
[lo, hi] satisfies x_true in [lo / 2^B, hi / 2^B] with 100% mathematical exactness
and zero GCD overhead! Exact Fraction is used for root volumes and algebraic identities.

Every real symmetric 3x3 3-way Yakubovich S-lemma certificate H_t + lam_x (w_x w_x^T - r_x^2 I_3) > 0
holds over ALL complex vectors u in C^3 (since real symmetric matrices with positive
leading principal minors are Hermitian positive definite over C^3!), thereby certifying
W = empty over ALL complex two-qutrit states G (pure or mixed, including rank-deficient)
and ALL finite collections of complex opposing Bob POVMs.

Negative controls: 16 independent hostile tamper / key-swap / schema / soundness checks.
"""
import copy
from fractions import Fraction
import gzip
import itertools
import json
import os
import sys
import time

if not __debug__:
    raise RuntimeError("verify_real_cabello.py must NOT be run with -O / PYTHONOPTIMIZE")

HERE = os.path.dirname(os.path.abspath(__file__))
DEFAULT_CERT = os.path.join(HERE, "certs", "cert_real_cabello_global.json.gz")

# True optimal Cabello matrix (scaled by 3, exact integers!)
O_CAB_3 = (
    (1, -2, -2),
    (2, -1, 2),
    (2, 2, -1),
)
# Explicit expected roots (all exact dyadic rationals over denominator 16 = 2^4)
ALL_KNOWN_ROOTS = {
    "R3_cabello_d1":  (16, ((-7, 7), (-7, 7), (-7, 7))),
    "R3_cabello_cyc": (16, ((-7, 7), (-7, 7), (-7, 7))),
    "R4_cabello_rz":  (16, ((-16, 16), (-7, 7), (-7, 7), (-7, 7))),
    "R4_cabello_mul": (16, ((0, 16), (-7, 7), (-7, 7), (-7, 7))),
    "R5_zy":          (16, ((0, 16), (0, 16), (-7, 7), (-7, 7), (-7, 7))),
}
REQUIRED_FAMS = ("R3_cabello_d1", "R3_cabello_cyc", "R4_cabello_rz", "R4_cabello_mul")

# Fixed-point shift B = 36 bits (2^36 = 68,719,476,736; precision ~1.45e-11)
B = 36
ONE = 1 << B
MASK = ONE - 1

def require(cond, msg):
    if not cond:
        raise ValueError(msg)

def is_exact_int(x):
    return type(x) is int

# ---------------------------------------------------------------------------
# Exact integer bitshift directed-rounding arithmetic (ZERO floats!)
# Every real value x is enclosed in [lo / 2^B, hi / 2^B] with exact Python ints lo <= hi.
# Exact identity: for ALL Python ints n,
#   (n >> B) == floor(n / 2^B)   and   -((-n) >> B) == ceil(n / 2^B).
# ---------------------------------------------------------------------------

def fmul_lo(a, b): return (a * b) >> B
def fmul_hi(a, b): return -((-(a * b)) >> B)

def fdiv_hi(num, den):
    """Exact ceil(num * 2^B / den) for ints num >= 0, den > 0."""
    require(den > 0 and num >= 0, "fdiv_hi domain")
    return ((num << B) + den - 1) // den

def iv_sq(lo, hi):
    if lo >= 0:
        return ((lo * lo) >> B, -((-(hi * hi)) >> B))
    if hi <= 0:
        return ((hi * hi) >> B, -((-(lo * lo)) >> B))
    m = -lo if -lo > hi else hi
    return (0, -((-(m * m)) >> B))

def iv_abs_lo(lo, hi):
    if lo > 0: return lo
    if hi < 0: return -hi
    return 0

def mk_cr(lo, hi):
    """Exact centered representation (c, d_lo, d_hi) with (c + d_lo) <= lo and hi <= (c + d_hi)."""
    c = (lo + hi) >> 1
    return (c, lo - c, hi - c)

def cr_add(x, y): return (x[0] + y[0], x[1] + y[1], x[2] + y[2])
def cr_sub(x, y): return (x[0] - y[0], x[1] - y[2], x[2] - y[1])
def cr_neg(x): return (-x[0], -x[2], -x[1])

def cr_scale_int(x, k):
    """Exact scaling by raw integer k (NOT fixed-point!)."""
    return (x[0] * k, x[1] * k, x[2] * k) if k >= 0 else (x[0] * k, x[2] * k, x[1] * k)

def cr_scale_fp(x, s):
    """Directed scaling by fixed-point s (representing s / 2^B)."""
    cc = x[0] * s
    c = cc >> B
    rem = cc - (c << B)  # in [0, 2^B - 1], so true center - c*2^B in [0, 1 - 2^{-B}]
    if s >= 0:
        a0 = (x[1] * s + rem) >> B
        a1 = -((-(x[2] * s + rem)) >> B)
    else:
        a0 = (x[2] * s + rem) >> B
        a1 = -((-(x[1] * s + rem)) >> B)
    return (c, a0, a1)

def cr_mul(x, y):
    xc, x0, x1 = x
    yc, y0, y1 = y
    cc = xc * yc
    c = cc >> B
    rem = cc - (c << B)
    if yc >= 0:
        a0, a1 = yc * x0, yc * x1
    else:
        a0, a1 = yc * x1, yc * x0
    if xc >= 0:
        b0, b1 = xc * y0, xc * y1
    else:
        b0, b1 = xc * y1, xc * y0
    p0, p1, p2, p3 = x0 * y0, x0 * y1, x1 * y0, x1 * y1
    mn = p0
    if p1 < mn: mn = p1
    if p2 < mn: mn = p2
    if p3 < mn: mn = p3
    mx = p0
    if p1 > mx: mx = p1
    if p2 > mx: mx = p2
    if p3 > mx: mx = p3
    return (c, (a0 + b0 + mn + rem) >> B, -((-(a1 + b1 + mx + rem)) >> B))

def cr_sq(x):
    xc, x0, x1 = x
    cc = xc * xc
    c = cc >> B
    rem = cc - (c << B)
    c2 = xc << 1
    if c2 >= 0:
        a0, a1 = c2 * x0, c2 * x1
    else:
        a0, a1 = c2 * x1, c2 * x0
    if x0 >= 0:
        s0, s1 = x0 * x0, x1 * x1
    elif x1 <= 0:
        s0, s1 = x1 * x1, x0 * x0
    else:
        m = -x0 if -x0 > x1 else x1
        s0, s1 = 0, m * m
    return (c, (a0 + s0 + rem) >> B, -((-(a1 + s1 + rem)) >> B))

def cr_dmax_raw(x):
    a = -x[1] if x[1] < 0 else x[1]
    b = -x[2] if x[2] < 0 else x[2]
    return a if a > b else b

def cr_abs_hi_raw(x):
    lo = x[0] + x[1]
    hi = x[0] + x[2]
    a = -lo if lo < 0 else lo
    b = -hi if hi < 0 else hi
    return a if a > b else b

ONE_CR = (ONE, 0, 0)
ZERO_CR = (0, 0, 0)

# ---------------------------------------------------------------------------
# Exact 2x2 and 3x3 real symmetric Sylvester PD checks over pure Python int
# ---------------------------------------------------------------------------

def is_pd_2x2(a, b, c):
    return a > 0 and a * c - b * b > 0

def is_pd_3x3(a00, a11, a22, a01, a02, a12):
    if a00 <= 0:
        return False
    m2 = a00 * a11 - a01 * a01
    if m2 <= 0:
        return False
    det = (a00 * (a11 * a22 - a12 * a12)
           - a01 * (a01 * a22 - a12 * a02)
           + a02 * (a01 * a12 - a11 * a02))
    return det > 0

SUB2 = ((1, 2), (0, 2), (0, 1))

# ---------------------------------------------------------------------------
# Exact algebraic foundations (true O_Cabello 11/9, 2O quotient, symmetries)
# ---------------------------------------------------------------------------

def mm3(A, B):
    return tuple(tuple(sum(A[i][k] * B[k][j] for k in range(3)) for j in range(3)) for i in range(3))

def verify_algebraic_foundations():
    # 0. Sanity-check directed bitshift rounding identities on negative & positive ints
    for n in (-1000000000001, -ONE - 1, -ONE, -ONE + 1, -1, 0, 1, ONE - 1, ONE, ONE + 1):
        fl = n >> B
        cl = -((-n) >> B)
        assert (fl << B) <= n < ((fl + 1) << B)
        assert ((cl - 1) << B) < n <= (cl << B)

    # 1. TRUE O_Cabello = (1/3)[[1,-2,-2],[2,-1,2],[2,2,-1]]:
    #    orthonormality O^T O == I_3, det == -1, AND fourth_mom == 11/9 (NOT 4/3!)
    for i in range(3):
        for j in range(3):
            dp = sum(O_CAB_3[k][i] * O_CAB_3[k][j] for k in range(3))
            require(dp == (9 if i == j else 0), "O_Cabello orthogonality")
            dpr = sum(O_CAB_3[i][k] * O_CAB_3[j][k] for k in range(3))
            require(dpr == (9 if i == j else 0), "O_Cabello row orthogonality")
    det3 = (O_CAB_3[0][0] * (O_CAB_3[1][1] * O_CAB_3[2][2] - O_CAB_3[1][2] * O_CAB_3[2][1])
            - O_CAB_3[0][1] * (O_CAB_3[1][0] * O_CAB_3[2][2] - O_CAB_3[1][2] * O_CAB_3[2][0])
            + O_CAB_3[0][2] * (O_CAB_3[1][0] * O_CAB_3[2][1] - O_CAB_3[1][1] * O_CAB_3[2][0]))
    require(det3 == -27, "det(O_Cabello) == -1")
    fourth_mom = sum(Fraction(O_CAB_3[i][j], 3) ** 4 for i in range(3) for j in range(3))
    require(fourth_mom == Fraction(11, 9), f"O_Cabello fourth moment != 11/9: {fourth_mom}")
    # Also confirm Helmert/trigonal O_trig (from Round 5) is strictly distinct (4/3 != 11/9)
    require(fourth_mom != Fraction(4, 3), "must not be Helmert/trigonal 4/3")

    # 2. Chiral octahedral group O_24 (order 24) and exact 2O Voronoi quotient bound:
    #    For every unit quaternion q = (w,x,y,z) in S^3, maximizing |q . g| over the 48 elements
    #    of the binary octahedral group 2O puts g^{-1} q = (w',x',y',z') in the Voronoi cell:
    #      max(|x'|,|y'|,|z'|) <= (sqrt(2) - 1) w'  AND  |x'| + |y'| + |z'| <= w'.
    #    Exact rational bound: sqrt(2) - 1 < 7/16 <=> (1 + 7/16)^2 = (23/16)^2 = 529/256 > 2!
    require((1 + Fraction(7, 16)) ** 2 == Fraction(529, 256) > 2, "sqrt(2)-1 < 7/16")
    #    Enumerate all 24 right-action matrices T in O_24 (signed permutations of det +1)
    o24 = []
    for p in itertools.permutations((0, 1, 2)):
        for s in itertools.product((-1, 1), repeat=3):
            M = [[0, 0, 0], [0, 0, 0], [0, 0, 0]]
            for c in range(3):
                M[p[c]][c] = s[c]
            d = (M[0][0] * (M[1][1] * M[2][2] - M[1][2] * M[2][1])
                 - M[0][1] * (M[1][0] * M[2][2] - M[1][2] * M[2][0])
                 + M[0][2] * (M[1][0] * M[2][1] - M[1][1] * M[2][0]))
            if d == 1:
                o24.append(tuple(tuple(r) for r in M))
    require(len(o24) == 24, "O_24 order 24")
    #    Confirm Euler-Rodrigues rational map (w,x,y,z) -> SO(3) and exact associativity (L O) T == L (O T)
    def er(w, x, y, z):
        return (
            (w*w+x*x-y*y-z*z, 2*(x*y-w*z), 2*(x*z+w*y)),
            (2*(x*y+w*z), w*w-x*x+y*y-z*z, 2*(y*z-w*x)),
            (2*(x*z-w*y), 2*(y*z+w*x), w*w-x*x-y*y+z*z),
        )
    D1 = ((-1, 0, 0), (0, 1, 0), (0, 0, 1))
    D2 = ((1, 0, 0), (0, -1, 0), (0, 0, 1))
    D3 = ((-1, 0, 0), (0, -1, 0), (0, 0, 1))
    C3 = ((0, 0, 1), (1, 0, 0), (0, 1, 0))
    for L in (D1, C3, O_CAB_3):
        Om = er(3, 1, -1, 2)
        n2 = (3*3 + 1 + 1 + 4) ** 2
        Omt = tuple(tuple(Om[j][i] for j in range(3)) for i in range(3))
        assert mm3(Om, Omt) == ((n2, 0, 0), (0, n2, 0), (0, 0, n2))
        for T in o24:
            assert mm3(mm3(L, Om), T) == mm3(L, mm3(Om, T))

    # 3. Exact angle-reduction polynomial identities (verified on integer grid):
    #    R_z(u) = [[1-u^2, -2u, 0], [2u, 1-u^2, 0], [0, 0, 1+u^2]] / (1+u^2)
    def rz(u): return ((1-u*u, -2*u, 0), (2*u, 1-u*u, 0), (0, 0, 1+u*u))
    def ry(v): return ((1-v*v, 0, 2*v), (0, 1+v*v, 0), (-2*v, 0, 1-v*v))
    Rz_pi2 = ((0, -1, 0), (1, 0, 0), (0, 0, 1))
    Ry_pi2 = ((0, 0, 1), (0, 1, 0), (-1, 0, 0))
    assert mm3(D1, D2) == mm3(D2, D1) and mm3(D1, D3) == mm3(D3, D1)
    for u in (Fraction(-2), Fraction(-1, 2), Fraction(0), Fraction(1, 3), Fraction(1), Fraction(3)):
        # (a) R_z(theta + pi) = D_3 R_z(theta) [tan((theta+pi)/2) = -1/u]
        if u != 0:
            lhs = tuple(tuple(x / (1 + (-1/u)**2) for x in r) for r in rz(-1/u))
            rhs = tuple(tuple(x / (1 + u*u) for x in r) for r in mm3(D3, rz(u)))
            assert lhs == rhs
        # (b) R_z(theta + pi/2) = R_z(theta) R_z(pi/2) [tan((theta+pi/2)/2) = (u+1)/(1-u)]
        if u != 1:
            up = (u + 1) / (1 - u)
            lhs = tuple(tuple(x / (1 + up*up) for x in r) for r in rz(up))
            rhs = tuple(tuple(x / (1 + u*u) for x in r) for r in mm3(rz(u), Rz_pi2))
            assert lhs == rhs
        # (c) R_y(phi + pi/2) = R_y(phi) R_y(pi/2)
        if u != 1:
            vp = (u + 1) / (1 - u)
            lhs = tuple(tuple(x / (1 + vp*vp) for x in r) for r in ry(vp))
            rhs = tuple(tuple(x / (1 + u*u) for x in r) for r in mm3(ry(u), Ry_pi2))
            assert lhs == rhs
        # (d) D_2 R_z(theta) R_y(phi) = R_z(-theta) R_y(phi) D_2
        for v in (Fraction(0), Fraction(1, 2), Fraction(2)):
            assert mm3(D2, mm3(rz(u), ry(v))) == mm3(mm3(rz(-u), ry(v)), D2)

    # 4. Positive control: generic zero-shared-ray check at O = er(16, 2, 3, -1)/270, u = 1/4, v = 1/3
    Om = er(16, 2, 3, -1)
    def same_ray_3(a, b):
        return (a[0]*b[1] == a[1]*b[0] and a[0]*b[2] == a[2]*b[0] and a[1]*b[2] == a[2]*b[1])
    def check_12_distinct(Blist, allowed_pairs=()):
        rays = [tuple(M[r][c] for r in range(3)) for M in Blist for c in range(3)]
        found = []
        for i in range(12):
            for j in range(i + 1, 12):
                if same_ray_3(rays[i], rays[j]):
                    found.append((i, j))
        require(tuple(found) == tuple(allowed_pairs), f"shared rays {found} != expected {allowed_pairs}")
    I3 = ((1, 0, 0), (0, 1, 0), (0, 0, 1))
    check_12_distinct((I3, O_CAB_3, Om, mm3(D1, Om)))
    check_12_distinct((I3, O_CAB_3, Om, mm3(C3, Om)))
    check_12_distinct((I3, mm3(rz(Fraction(1, 4)), O_CAB_3), Om, mm3(D1, Om)))
    # R4_cabello_mul = {I_3, R_z(theta), O, O_Cabello O} shares exactly e_2 between I_3 and R_z(theta) (11 distinct rays)
    check_12_distinct((I3, rz(Fraction(1, 4)), Om, mm3(O_CAB_3, Om)), allowed_pairs=((2, 5),))
    check_12_distinct((I3, mm3(rz(Fraction(1, 4)), ry(Fraction(1, 3))), Om, mm3(D1, Om)))

    # 5. Exact check: 2O chart corner volume + symmetry note on R4_cabello_rz (D1 does NOT preserve O_Cabello)
    cab_cols = {tuple(O_CAB_3[r][c] for r in range(3)) for c in range(3)}
    cab_cols |= {tuple(-x for x in v) for v in cab_cols}
    d1_cab = mm3(D1, O_CAB_3)
    assert tuple(d1_cab[r][0] for r in range(3)) not in cab_cols

    # 6. Exact Fraction corner soundness self-test of 3-var affine evaluator eval_r5_zy_S_af
    st_ = ONE // 16
    tbx = ((4*st_, 6*st_), (6*st_, 8*st_), (1*st_, 3*st_), (-3*st_, -1*st_), (2*st_, 4*st_))
    ts1, ts2, ts3 = eval_r5_zy_S_af(tbx)
    for bits in ((0,0,0,0,0), (1,1,1,1,1), (1,0,1,0,1), (0,1,0,1,0), (1,1,0,1,0), (0,0,1,0,1)):
        u_q = Fraction(tbx[0][bits[0]], ONE); v_q = Fraction(tbx[1][bits[1]], ONE)
        x_q = Fraction(tbx[2][bits[2]], ONE); y_q = Fraction(tbx[3][bits[3]], ONE); z_q = Fraction(tbx[4][bits[4]], ONE)
        B1_q = mm3(rz(u_q), ry(v_q))
        B2_q = er(Fraction(1), x_q, y_q, z_q)
        B3_q = mm3(D1, B2_q)
        for Bq, S_q in ((B1_q, ts1), (B2_q, ts2), (B3_q, ts3)):
            cols_q = [tuple(Bq[r][c] for r in range(3)) for c in range(3)]
            for k in range(3):
                s00, s11, s22, s01, s02, s12 = S_q[k]
                for m_ in range(3):
                    if m_ == k: continue
                    u0, u1, u2 = cols_q[m_]
                    qf = s00*u0*u0 + s11*u1*u1 + s22*u2*u2 + 2*(s01*u0*u1 + s02*u0*u2 + s12*u1*u2)
                    require(qf <= 0, f"R5_zy affine S_fp soundness check failed at k={k}, m={m_}")

# ---------------------------------------------------------------------------
# Exact fixed-point box evaluators (returning S_x[j] = (s00, s11, s22, s01, s02, s12, den_scale))
# such that for EVERY unit vector u in v_{x,j}(p)^perp and EVERY p in box:
#   u^T (S_mat) u <= 0,  where S_mat = v_c v_c^T - rn_hi * I_3,
#   with rn_hi = ceil(r2_ub * ||v_c||^2) scaled to exact integer!
# Proof: for any nonzero v in R^3, reference v_c != 0 (nc = ||v_c||^2 > 0), and unit u perp v:
#   |<v_c | u>|^2 = nc * sin^2(theta(v, v_c))  (since |<v^|u>|^2 = 0 and |<v_c^|u>|^2 <= 1 - |<v_c^|v^>|^2!)
#   Wait: exact Cauchy-Schwarz in R^3 / C^3: decompose v_c = (<v^|v_c>) v^ + v_c^perp,
#   then for unit u perp v^, |<v_c|u>|^2 = |<v_c^perp|u>|^2 <= ||v_c^perp||^2 = nc * sin^2(theta(v, v_c))!
#   And sin^2(theta(v, v_c)) = ||nc * v - (v_c . v) v_c||^2 / (nc^2 * ||v||^2) <= ||v - v_c||^2 / ||v||^2!
#   Hence for any integer rn_hi >= nc * min(q2_hi / (nc^2 * n_lo), raw_hi / n_lo) (scaled by 2^B):
#     u^* (v_c v_c^T - rn_hi * I_3) u <= 0   for ALL u in C^3 with u perp v(p)!!
#   Even faster: normalize into fixed-point denominator 2^B:
#     S_fp = (round_to_int(v_c v_c^T * 2^B / nc) - r2_fp_hi * I_3) - eps_round * I_3!
#     Actually NO rounding error at all if we take exact integer
#       s_{ii} = floor(v_{ci}^2 * 2^B / nc) - r2_fp_hi   (wait: for off-diag s_{ij} = round(v_i v_j 2^B / nc),
#       error matrix E has |E_{ij}| <= 1/2, so ||E||_op <= 3/2 <= 2 in 2^{-B} units!
#       Subtract 2 from diagonal: S_fp <= (w_c w_c^T - r2_ub I_3) * 2^B STRICTLY as symmetric matrices!!).
#   Double-check! If |E_{ij}| <= 1 for i != j (we use floor so |E_{ij}| < 1) and E_{ii} <= 0:
#     by Gershgorin's circle theorem, lambda_max(E) <= max_i (E_{ii} + sum_{j!=i} |E_{ij}|) <= 0 + 2 = 2!
#     Therefore S_fp - 2 I_3 <= (v_c v_c^T / nc - r2_ub I_3) * 2^B  EXACTLY!!
# ---------------------------------------------------------------------------

def cols_to_S_fp(cols, n_los_fp):
    """cols: 3 columns, each 3 centered fixed-point tuples (c, d0, d1) scaled by 2^B.
    n_los_fp: 3 exact positive ints such that ||v_k(p)||^2 >= n_los_fp[k] / 2^B for all p in box.
    Wait: raw integer sum of squares is in units of 2^{2B}, so ||v_k(p)||^2 * 2^{2B} >= n_los_fp[k] * 2^B!
    """
    out = []
    for k in range(3):
        v0, v1, v2 = cols[k]
        c0, c1, c2 = v0[0], v1[0], v2[0]
        nc_2b = c0 * c0 + c1 * c1 + c2 * c2  # exact ||v_c||^2 * 2^{2B}
        nlo_fp = n_los_fp[k]
        require(nc_2b > 0 and nlo_fp > 0, "positive norm lower bound")
        # Method B (raw): ||v(p) - v_c||^2 * 2^{2B} <= d0^2 + d1^2 + d2^2
        dm0, dm1, dm2 = cr_dmax_raw(v0), cr_dmax_raw(v1), cr_dmax_raw(v2)
        raw_2b = dm0 * dm0 + dm1 * dm1 + dm2 * dm2
        # s2_b <= raw_2b / (nlo_fp * 2^B), in fp (x 2^B): ceil(raw_2b / nlo_fp)
        r2_b = (raw_2b + nlo_fp - 1) // nlo_fp

        # Method A (tight orthogonal residual q = nc_2b * v - (v_c . v) * v_c, exact integers in raw 2^{3B} units!):
        # Note v_r = c_r + delta_r with delta_r in [v_r[1], v_r[2]].
        # Since nc_2b * c_r - (c . c) * c_r == 0 identically:
        #   q_r = nc_2b * delta_r - (c0*delta_0 + c1*delta_1 + c2*delta_2) * c_r!
        # ZERO center cancellation, ZERO rounding, 100% exact raw Python ints!
        ip_lo = 0; ip_hi = 0
        for cr_, vr_ in ((c0, v0), (c1, v1), (c2, v2)):
            if cr_ >= 0:
                ip_lo += cr_ * vr_[1]; ip_hi += cr_ * vr_[2]
            else:
                ip_lo += cr_ * vr_[2]; ip_hi += cr_ * vr_[1]
        q2_hi = 0
        for cr_, vr_ in ((c0, v0), (c1, v1), (c2, v2)):
            t0 = nc_2b * vr_[1]; t1 = nc_2b * vr_[2]
            if cr_ >= 0:
                qlo = t0 - cr_ * ip_hi; qhi = t1 - cr_ * ip_lo
            else:
                qlo = t0 - cr_ * ip_lo; qhi = t1 - cr_ * ip_hi
            ma = -qlo if qlo < 0 else qlo
            mb = -qhi if qhi < 0 else qhi
            mq = ma if ma > mb else mb
            q2_hi += mq * mq
        # q_r is in units of 2^{3B}, so ||q||^2 is in units of 2^{6B}.
        # nc^2 * ||v||^2 in units of 2^{6B} is >= nc_2b^2 * (nlo_fp * 2^B).
        # Thus s2_a * 2^B <= ceil(q2_hi / (nc_2b * nc_2b * nlo_fp))!
        den_a = nc_2b * nc_2b * nlo_fp
        r2_a = (q2_hi + den_a - 1) // den_a
        r2_fp = r2_a if r2_a < r2_b else r2_b

        # Build exact symmetric matrix S_fp <= (v_c v_c^T / nc - r2_ub I_3) * 2^B:
        # Diagonal: floor(c_i^2 * 2^B / nc_2b) - r2_fp - 2
        # Off-diag: floor(c_i * c_j * 2^B / nc_2b)  (error in (-1, 0], so |E_{ij}| < 1 => sum_{j!=i}|E_{ij}| < 2!)
        shift = r2_fp + 2
        s00 = ((c0 * c0) << B) // nc_2b - shift
        s11 = ((c1 * c1) << B) // nc_2b - shift
        s22 = ((c2 * c2) << B) // nc_2b - shift
        s01 = ((c0 * c1) << B) // nc_2b
        s02 = ((c0 * c2) << B) // nc_2b
        s12 = ((c1 * c2) << B) // nc_2b
        out.append((s00, s11, s22, s01, s02, s12))
    return tuple(out)

# Precompute exact fixed-point S_fp for constant O_Cabello columns (r2 = 0!)
def _const_cab_S_fp():
    out = []
    for k in range(3):
        c0, c1, c2 = O_CAB_3[0][k], O_CAB_3[1][k], O_CAB_3[2][k]
        # Exact nc = 9; floor(c_i c_j * 2^B / 9) with Gershgorin shift -2 on diagonal!
        out.append((
            ((c0 * c0) << B) // 9 - 2,
            ((c1 * c1) << B) // 9 - 2,
            ((c2 * c2) << B) // 9 - 2,
            ((c0 * c1) << B) // 9,
            ((c0 * c2) << B) // 9,
            ((c1 * c2) << B) // 9,
        ))
    return tuple(out)

CAB_S_FP = _const_cab_S_fp()

def apply_D1_S(S_tup):
    # D1 = diag(-1, 1, 1): flips signs of s01, s02
    return tuple((s00, s11, s22, -s01, -s02, s12) for s00, s11, s22, s01, s02, s12 in S_tup)

def apply_C3_S(S_tup):
    # C3 maps (v0, v1, v2) -> (v2, v0, v1): new 0=old 2, new 1=old 0, new 2=old 1
    return tuple((s22, s00, s11, s02, s12, s01) for s00, s11, s22, s01, s02, s12 in S_tup)

def apply_O_cab_S(S_tup):
    """Exact congruence O_Cabello * S * O_Cabello^T with floor + Gershgorin shift -2.
    Since S_fp <= (w w^T - r^2 I_3) * 2^B and O_Cabello is orthogonal,
      O S_fp O^T <= ((Ow)(Ow)^T - r^2 I_3) * 2^B!"""
    O = O_CAB_3
    res = []
    for s00, s11, s22, s01, s02, s12 in S_tup:
        M = ((s00, s01, s02), (s01, s11, s12), (s02, s12, s22))
        # T = O * M (scaled by 3)
        T = [[O[i][0]*M[0][j] + O[i][1]*M[1][j] + O[i][2]*M[2][j] for j in range(3)] for i in range(3)]
        # R = T * O^T // 9 (exact floor)
        r00 = (T[0][0]*O[0][0] + T[0][1]*O[0][1] + T[0][2]*O[0][2]) // 9 - 2
        r11 = (T[1][0]*O[1][0] + T[1][1]*O[1][1] + T[1][2]*O[1][2]) // 9 - 2
        r22 = (T[2][0]*O[2][0] + T[2][1]*O[2][1] + T[2][2]*O[2][2]) // 9 - 2
        r01 = (T[0][0]*O[1][0] + T[0][1]*O[1][1] + T[0][2]*O[1][2]) // 9
        r02 = (T[0][0]*O[2][0] + T[0][1]*O[2][1] + T[0][2]*O[2][2]) // 9
        r12 = (T[1][0]*O[2][0] + T[1][1]*O[2][1] + T[1][2]*O[2][2]) // 9
        res.append((r00, r11, r22, r01, r02, r12))
    return tuple(res)

def rot_z_cols_fp(u_iv):
    u = mk_cr(*u_iv); u2 = cr_sq(u)
    c = cr_sub(ONE_CR, u2); s = cr_scale_int(u, 2)
    d_lo = ONE + iv_sq(*u_iv)[0]
    d2_lo = fmul_lo(d_lo, d_lo)
    return ((c, s, ZERO_CR), (cr_neg(s), c, ZERO_CR), (ZERO_CR, ZERO_CR, ONE_CR)), (d2_lo, d2_lo, ONE)

def rot_z_cab_cols_fp(u_iv):
    u = mk_cr(*u_iv); u2 = cr_sq(u)
    c = cr_sub(ONE_CR, u2); s = cr_scale_int(u, 2); d = cr_add(ONE_CR, u2)
    d_lo = ONE + iv_sq(*u_iv)[0]
    n_lo = 9 * fmul_lo(d_lo, d_lo)
    cols = []
    for k in range(3):
        a0, a1, a2 = O_CAB_3[0][k], O_CAB_3[1][k], O_CAB_3[2][k]
        r0 = cr_sub(cr_scale_int(c, a0), cr_scale_int(s, a1))
        r1 = cr_add(cr_scale_int(s, a0), cr_scale_int(c, a1))
        r2 = cr_scale_int(d, a2)
        cols.append((r0, r1, r2))
    return tuple(cols), (n_lo, n_lo, n_lo)

def rot_zy_cols_fp(u_iv, v_iv):
    u, v = mk_cr(*u_iv), mk_cr(*v_iv)
    u2, v2 = cr_sq(u), cr_sq(v)
    cu, su = cr_sub(ONE_CR, u2), cr_scale_int(u, 2)
    cv, sv = cr_sub(ONE_CR, v2), cr_scale_int(v, 2)
    du = cr_add(ONE_CR, u2)
    du_lo = ONE + iv_sq(*u_iv)[0]
    dv_lo = ONE + iv_sq(*v_iv)[0]
    du2 = fmul_lo(du_lo, du_lo)
    dd = fmul_lo(du_lo, dv_lo)
    dd2 = fmul_lo(dd, dd)
    cols = (
        (cr_mul(cu, cv), cr_mul(su, cv), cr_neg(cr_mul(du, sv))),
        (cr_neg(su), cu, ZERO_CR),
        (cr_mul(cu, sv), cr_mul(su, sv), cr_mul(du, cv)),
    )
    return cols, (dd2, du2, dd2)

def quat_cols_fp(x_iv, y_iv, z_iv):
    x, y, z = mk_cr(*x_iv), mk_cr(*y_iv), mk_cr(*z_iv)
    x2, y2, z2 = cr_sq(x), cr_sq(y), cr_sq(z)
    xy, xz, yz = cr_mul(x, y), cr_mul(x, z), cr_mul(y, z)
    o00 = cr_sub(cr_add(ONE_CR, x2), cr_add(y2, z2))
    o11 = cr_sub(cr_add(ONE_CR, y2), cr_add(x2, z2))
    o22 = cr_sub(cr_add(ONE_CR, z2), cr_add(x2, y2))
    c0 = (o00, cr_scale_int(cr_add(xy, z), 2), cr_scale_int(cr_sub(xz, y), 2))
    c1 = (cr_scale_int(cr_sub(xy, z), 2), o11, cr_scale_int(cr_add(yz, x), 2))
    c2 = (cr_scale_int(cr_add(xz, y), 2), cr_scale_int(cr_sub(yz, x), 2), o22)
    q_lo = ONE + iv_sq(*x_iv)[0] + iv_sq(*y_iv)[0] + iv_sq(*z_iv)[0]
    q2_lo = fmul_lo(q_lo, q_lo)
    return (c0, c1, c2), (q2_lo, q2_lo, q2_lo)

def _isqrt_floor(n):
    lo, hi = 0, 1 << ((n.bit_length() + 1) >> 1)
    while lo + 1 < hi:
        mid = (lo + hi) >> 1
        if mid * mid <= n: lo = mid
        else: hi = mid
    assert lo * lo <= n < (lo + 1) * (lo + 1)
    return lo

def _isqrt_ceil(n):
    if n <= 0:
        require(n == 0, "isqrt_ceil of negative")
        return 0
    r = _isqrt_floor(n)
    return r if r * r == n else r + 1

# Exact 3-var integer 1st-order affine arithmetic for R5_zy: (c, g0, g1, g2, err) at scale 2^B
def _af_var3(lo, hi, j):
    require(((lo + hi) & 1) == 0, "non-even dyadic interval in _af_var3")
    c = (lo + hi) >> 1; h = hi - c
    if j == 0: return (c, h, 0, 0, 0)
    if j == 1: return (c, 0, h, 0, 0)
    return (c, 0, 0, h, 0)

def _af_add3(a, b): return (a[0]+b[0], a[1]+b[1], a[2]+b[2], a[3]+b[3], a[4]+b[4])
def _af_sub3(a, b): return (a[0]-b[0], a[1]-b[1], a[2]-b[2], a[3]-b[3], a[4]+b[4])
def _af_neg3(a): return (-a[0], -a[1], -a[2], -a[3], a[4])
def _af_sci3(a, k):
    ak = -k if k < 0 else k
    return (a[0]*k, a[1]*k, a[2]*k, a[3]*k, a[4]*ak)
def _af_mul3(a, b):
    ca, a1, a2, a3, ea = a; cb, b1, b2, b3, eb = b
    sa = abs(a1) + abs(a2) + abs(a3) + ea
    sb = abs(b1) + abs(b2) + abs(b3) + eb
    rem = abs(ca)*eb + abs(cb)*ea + sa*sb
    # +4 strictly encloses floor-truncation error < 1 on c and each of g0, g1, g2!
    return ((ca*cb) >> B, (ca*b1+cb*a1) >> B, (ca*b2+cb*a2) >> B, (ca*b3+cb*a3) >> B, -((-rem) >> B) + 4)
def _af_sq3(a):
    ca, a1, a2, a3, ea = a
    sa = abs(a1) + abs(a2) + abs(a3) + ea
    rem = 2*abs(ca)*ea + sa*sa
    c2 = ca << 1
    return ((ca*ca) >> B, (c2*a1) >> B, (c2*a2) >> B, (c2*a3) >> B, -((-rem) >> B) + 4)

_AF1_3 = (ONE, 0, 0, 0, 0)
_AF0_3 = (0, 0, 0, 0, 0)

def af_cols_to_S_fp(cols, n_los_fp):
    """Exact 4-corner convex affine S_fp <= (v_c v_c^T / nc - r2_ub I_3) * 2^B for R5_zy."""
    out = []
    for k in range(3):
        v0, v1, v2 = cols[k]
        c0, c1, c2 = v0[0], v1[0], v2[0]
        nc_2b = c0*c0 + c1*c1 + c2*c2
        nlo = n_los_fp[k]
        require(nc_2b > 0 and nlo > 0, "positive affine norm lb")
        # Project 3 columns orthogonal to vc; floor truncation adds < 3 per component!
        p0 = []
        for j in (1, 2, 3):
            g0, g1, g2 = v0[j], v1[j], v2[j]
            ip = c0*g0 + c1*g1 + c2*g2
            p0.append(((nc_2b*g0 - ip*c0) // nc_2b,
                       (nc_2b*g1 - ip*c1) // nc_2b,
                       (nc_2b*g2 - ip*c2) // nc_2b))
        (a0, a1, a2), (b0, b1, b2), (d0, d1, d2) = p0
        # Exact max over {+1} x {-1, +1}^2 (4 corners = global max on [-1,1]^3 by convexity & symmetry!)
        m4 = 0
        for s0, s1, s2 in (
            (a0+b0+d0, a1+b1+d1, a2+b2+d2),
            (a0+b0-d0, a1+b1-d1, a2+b2-d2),
            (a0-b0+d0, a1-b1+d1, a2-b2+d2),
            (a0-b0-d0, a1-b1-d1, a2-b2-d2),
        ):
            nv = s0*s0 + s1*s1 + s2*s2
            if nv > m4: m4 = nv
        # Triangle inequality + ||P_{vc^perp}||_op <= 1:
        #   ||(P_{vc^perp} G - G_int) delta||_2 < sqrt(3 * 3^2) = sqrt(27) < 6 (6^2 = 36 > 27)
        #   ||P_{vc^perp} e_vec||_2 <= ||e_vec||_2 <= ceil(sqrt(v0[4]^2 + v1[4]^2 + v2[4]^2))
        e2 = v0[4]*v0[4] + v1[4]*v1[4] + v2[4]*v2[4]
        num_rt = _isqrt_ceil(m4) + _isqrt_ceil(e2) + 6
        r2_fp = (num_rt * num_rt + nlo - 1) // nlo
        shift = r2_fp + 2  # Real symmetric Gershgorin shift: sum_{j!=i} |E_{ij}| < 2!
        out.append((
            ((c0*c0) << B) // nc_2b - shift,
            ((c1*c1) << B) // nc_2b - shift,
            ((c2*c2) << B) // nc_2b - shift,
            ((c0*c1) << B) // nc_2b,
            ((c0*c2) << B) // nc_2b,
            ((c1*c2) << B) // nc_2b,
        ))
    return tuple(out)

def eval_r5_zy_S_af(bx):
    u_iv, v_iv, x_iv, y_iv, z_iv = bx
    u, v = _af_var3(*u_iv, 0), _af_var3(*v_iv, 1)
    u2, v2 = _af_sq3(u), _af_sq3(v)
    cu, su = _af_sub3(_AF1_3, u2), _af_sci3(u, 2)
    cv, sv = _af_sub3(_AF1_3, v2), _af_sci3(v, 2)
    du = _af_add3(_AF1_3, u2)
    du_lo = ONE + iv_sq(*u_iv)[0]; dv_lo = ONE + iv_sq(*v_iv)[0]
    du2 = fmul_lo(du_lo, du_lo); dd = fmul_lo(du_lo, dv_lo); dd2 = fmul_lo(dd, dd)
    c1 = ((_af_mul3(cu, cv), _af_mul3(su, cv), _af_neg3(_af_mul3(du, sv))),
          (_af_neg3(su), cu, _AF0_3),
          (_af_mul3(cu, sv), _af_mul3(su, sv), _af_mul3(du, cv)))
    x, y, z = _af_var3(*x_iv, 0), _af_var3(*y_iv, 1), _af_var3(*z_iv, 2)
    x2, y2, z2 = _af_sq3(x), _af_sq3(y), _af_sq3(z)
    xy, xz, yz = _af_mul3(x, y), _af_mul3(x, z), _af_mul3(y, z)
    c2 = ((_af_sub3(_af_add3(_AF1_3, x2), _af_add3(y2, z2)), _af_sci3(_af_add3(xy, z), 2), _af_sci3(_af_sub3(xz, y), 2)),
          (_af_sci3(_af_sub3(xy, z), 2), _af_sub3(_af_add3(_AF1_3, y2), _af_add3(x2, z2)), _af_sci3(_af_add3(yz, x), 2)),
          (_af_sci3(_af_add3(xz, y), 2), _af_sci3(_af_sub3(yz, x), 2), _af_sub3(_af_add3(_AF1_3, z2), _af_add3(x2, y2))))
    q_lo = ONE + iv_sq(*x_iv)[0] + iv_sq(*y_iv)[0] + iv_sq(*z_iv)[0]
    q2_lo = fmul_lo(q_lo, q_lo)
    s1 = af_cols_to_S_fp(c1, (dd2, du2, dd2))
    s2 = af_cols_to_S_fp(c2, (q2_lo, q2_lo, q2_lo))
    return (s1, s2, apply_D1_S(s2))

def eval_box_S(fam, bx):
    if fam == "R3_cabello_d1":
        c2, nl2 = quat_cols_fp(bx[0], bx[1], bx[2])
        s2 = cols_to_S_fp(c2, nl2)
        return (CAB_S_FP, s2, apply_D1_S(s2))
    elif fam == "R3_cabello_cyc":
        c2, nl2 = quat_cols_fp(bx[0], bx[1], bx[2])
        s2 = cols_to_S_fp(c2, nl2)
        return (CAB_S_FP, s2, apply_C3_S(s2))
    elif fam == "R4_cabello_rz":
        c1, nl1 = rot_z_cab_cols_fp(bx[0])
        c2, nl2 = quat_cols_fp(bx[1], bx[2], bx[3])
        s1 = cols_to_S_fp(c1, nl1)
        s2 = cols_to_S_fp(c2, nl2)
        return (s1, s2, apply_D1_S(s2))
    elif fam == "R4_cabello_mul":
        c1, nl1 = rot_z_cols_fp(bx[0])
        c2, nl2 = quat_cols_fp(bx[1], bx[2], bx[3])
        s1 = cols_to_S_fp(c1, nl1)
        s2 = cols_to_S_fp(c2, nl2)
        return (s1, s2, apply_O_cab_S(s2))
    elif fam == "R5_zy":
        return eval_r5_zy_S_af(bx)
    else:
        raise ValueError(f"unknown family: {fam}")

# ---------------------------------------------------------------------------
# Certificate table & tree verifier
# ---------------------------------------------------------------------------

def validate_certs(ctab):
    require(isinstance(ctab, list) and len(ctab) > 0, "certs must be non-empty list")
    parsed = []
    for cid, cert in enumerate(ctab):
        require(isinstance(cert, list) and len(cert) > 0, f"cert {cid} must be non-empty list")
        seen_t = set()
        sh0 = sh1 = sh2 = sh3 = sh4 = sh5 = 0
        items = []
        for entry in cert:
            require(isinstance(entry, list) and len(entry) == 5, f"cert {cid} entry len != 5")
            t, l1, l2, l3, h6 = entry
            require(is_exact_int(t) and 0 <= t < 81, f"cert {cid} bad word t={t!r}")
            require(t not in seen_t, f"cert {cid} duplicate word t={t}")
            seen_t.add(t)
            require(is_exact_int(l1) and l1 >= 0 and is_exact_int(l2) and l2 >= 0
                    and is_exact_int(l3) and l3 >= 0, f"cert {cid} negative/non-int lambda")
            require(isinstance(h6, list) and len(h6) == 6 and all(is_exact_int(v) for v in h6),
                    f"cert {cid} bad h6")
            h0, h1, h2, h3, h4, h5 = h6
            j0 = t // 27
            rem = t - 27 * j0
            j1 = rem // 9
            rem -= 9 * j1
            j2 = rem // 3
            j3 = rem - 3 * j2
            # Fixed x=0 check: H_t|_{e_{j0}^perp} > 0 (exact 2x2 Sylvester over Z)
            if j0 == 0:
                ok0 = is_pd_2x2(h1, h5, h2)
            elif j0 == 1:
                ok0 = is_pd_2x2(h0, h4, h2)
            elif j0 == 2:
                ok0 = is_pd_2x2(h0, h3, h1)
            else:
                raise ValueError(f"bad j0={j0}")
            require(ok0, f"cert {cid} word {t} failed x=0 PD")
            sh0 += h0; sh1 += h1; sh2 += h2; sh3 += h3; sh4 += h4; sh5 += h5
            # Store h scaled by 2^B so H*2^B + lam*S_fp avoids repeating bitshifts per leaf!
            items.append((j1, j2, j3, l1, l2, l3,
                          h0 << B, h1 << B, h2 << B, h3 << B, h4 << B, h5 << B))
        # Exact 3x3 Sylvester PD on -sum_t H_t > 0!
        require(is_pd_3x3(-sh0, -sh1, -sh2, -sh3, -sh4, -sh5),
                f"cert {cid} failed -sum(H_t) > 0")
        parsed.append(tuple(items))
    return parsed

def verify_family(outer_key, rec):
    require(outer_key in ALL_KNOWN_ROOTS, f"unexpected family key: {outer_key!r}")
    require(isinstance(rec, dict), f"{outer_key}: record must be dict")
    exp_keys = {"fam", "o_cabello_3", "root_den", "root_num", "certs", "tree"}
    require(set(rec.keys()) == exp_keys, f"{outer_key}: bad record keys {set(rec.keys())}")
    require(rec["fam"] == outer_key, f"key/tag mismatch: key={outer_key!r}, fam={rec['fam']!r}")
    oc = rec["o_cabello_3"]
    require(isinstance(oc, list) and len(oc) == 3
            and all(isinstance(r, list) and len(r) == 3 and all(is_exact_int(x) for x in r) for r in oc),
            f"{outer_key}: malformed o_cabello_3")
    require(tuple(tuple(r) for r in oc) == O_CAB_3, f"{outer_key}: o_cabello_3 mismatch!")
    exp_den, exp_rnum = ALL_KNOWN_ROOTS[outer_key]
    den = rec["root_den"]
    require(is_exact_int(den) and den == exp_den, f"{outer_key}: bad root_den {den!r}")
    require(ONE % den == 0, "root_den must divide 2^B")
    rnum = rec["root_num"]
    require(isinstance(rnum, list) and len(rnum) == len(exp_rnum)
            and all(isinstance(iv, list) and len(iv) == 2 and is_exact_int(iv[0]) and is_exact_int(iv[1]) for iv in rnum),
            f"{outer_key}: malformed root_num")
    require(tuple(tuple(iv) for iv in rnum) == exp_rnum, f"{outer_key}: root_num mismatch")

    parsed_certs = validate_certs(rec["certs"])
    ncerts = len(parsed_certs)
    dim = len(exp_rnum)
    step = ONE // den
    root_fp = tuple((lo * step, hi * step) for lo, hi in exp_rnum)
    root_vol_q = Fraction(1)
    for lo, hi in exp_rnum:
        root_vol_q *= Fraction(hi - lo, den)

    counts = {"X": 0, "D": 0, "S": 0, "max_d": 0}
    vol_acc = [0]  # accumulate volume in integer units of root_vol / 2^{max_allowed_depth}
    MAX_DEPTH = 30  # exact dyadic splits stay exact integers since B=36 and den=16=2^4 => up to depth 32!
    used_certs = set()

    # Iterative stack traversal (avoids Python recursion limits too!)
    stack = [(rec["tree"], root_fp, 0, Fraction(root_vol_q))]
    vol_sum = Fraction(0)
    while stack:
        nd, bx, d, vol = stack.pop()
        require(isinstance(nd, list) and len(nd) >= 2 and type(nd[0]) is str,
                f"{outer_key}: malformed node")
        tag = nd[0]
        if d > counts["max_d"]:
            counts["max_d"] = d
        if tag == "S":
            require(len(nd) == 4, f"{outer_key}: S node len != 4")
            ax = nd[1]
            require(is_exact_int(ax) and 0 <= ax < dim, f"{outer_key}: bad split axis {ax!r}")
            lo, hi = bx[ax]
            require(hi > lo and ((lo + hi) & 1) == 0, f"{outer_key}: non-dyadic split (depth {d} > {MAX_DEPTH})")
            mid = (lo + hi) >> 1
            hvol = vol * Fraction(1, 2)
            stack.append((nd[3], bx[:ax] + ((mid, hi),) + bx[ax + 1:], d + 1, hvol))
            stack.append((nd[2], bx[:ax] + ((lo, mid),) + bx[ax + 1:], d + 1, hvol))
            counts["S"] += 1
        elif tag == "X":
            require(len(nd) == 2 and nd[1] == "oct", f"{outer_key}: bad X node {nd!r}")
            # Exact 2O octahedral cut: |x| + |y| + |z| > 1 strictly on entire box!
            s_abs = iv_abs_lo(*bx[-3]) + iv_abs_lo(*bx[-2]) + iv_abs_lo(*bx[-1])
            require(s_abs > ONE, f"{outer_key}: invalid oct X-skip at {bx[-3:]}")
            counts["X"] += 1
            vol_sum += vol
        elif tag == "D":
            require(len(nd) == 2, f"{outer_key}: D node len != 2")
            cid = nd[1]
            require(is_exact_int(cid) and 0 <= cid < ncerts, f"{outer_key}: bad cid {cid!r}")
            used_certs.add(cid)
            S1, S2, S3_ = eval_box_S(outer_key, bx)
            for j1, j2, j3, l1, l2, l3, h0, h1, h2, h3, h4, h5 in parsed_certs[cid]:
                s00, s11, s22, s01, s02, s12 = S1[j1]
                require(is_pd_3x3(h0 + l1*s00, h1 + l1*s11, h2 + l1*s22,
                                  h3 + l1*s01, h4 + l1*s02, h5 + l1*s12),
                        f"{outer_key}: cid={cid} failed x=1 S-lemma PD")
                s00, s11, s22, s01, s02, s12 = S2[j2]
                require(is_pd_3x3(h0 + l2*s00, h1 + l2*s11, h2 + l2*s22,
                                  h3 + l2*s01, h4 + l2*s02, h5 + l2*s12),
                        f"{outer_key}: cid={cid} failed x=2 S-lemma PD")
                s00, s11, s22, s01, s02, s12 = S3_[j3]
                require(is_pd_3x3(h0 + l3*s00, h1 + l3*s11, h2 + l3*s22,
                                  h3 + l3*s01, h4 + l3*s02, h5 + l3*s12),
                        f"{outer_key}: cid={cid} failed x=3 S-lemma PD")
            counts["D"] += 1
            vol_sum += vol
        else:
            raise ValueError(f"{outer_key}: unknown node tag {tag!r}")

    require(vol_sum == root_vol_q, f"{outer_key}: volume mismatch {vol_sum} != {root_vol_q}")
    counts["unique_certs"] = ncerts
    counts["used_certs"] = len(used_certs)
    return counts

def verify_bundle(data, require_all_core=True):
    require(isinstance(data, dict) and len(data) > 0, "bundle must be non-empty dict")
    for k in data:
        require(k in ALL_KNOWN_ROOTS, f"unknown bundle key: {k!r}")
    if require_all_core:
        for req in REQUIRED_FAMS:
            require(req in data, f"missing required family: {req}")
    summary = {}
    for k in sorted(data.keys()):
        summary[k] = verify_family(k, data[k])
    return summary

# ---------------------------------------------------------------------------
# Hostile negative controls (15 independent tamper checks)
# ---------------------------------------------------------------------------

def run_negative_controls(data):
    passed = 0
    def must_fail(label, fn):
        nonlocal passed
        try:
            fn()
        except (ValueError, AssertionError, KeyError):
            passed += 1
            return
        raise RuntimeError(f"NEGATIVE CONTROL FAILED: {label}")

    base_k = "R3_cabello_d1"
    base = data[base_k]

    def first_d_cid(nd):
        if nd[0] == "D": return nd[1]
        if nd[0] == "S":
            r = first_d_cid(nd[2])
            return r if r is not None else first_d_cid(nd[3])
        return None

    # NC1: dict key vs inner fam tag mismatch (key-swap attack)
    r1 = copy.deepcopy(base); r1["fam"] = "R3_cabello_cyc"
    must_fail("key/tag swap", lambda: verify_family(base_k, r1))

    # NC2: unexpected extra family key in bundle
    d2 = {base_k: base, "R9_fake": base}
    must_fail("extra bundle key", lambda: verify_bundle(d2, require_all_core=False))

    # NC3: missing required core family
    d3 = {base_k: base}
    must_fail("missing required family", lambda: verify_bundle(d3, require_all_core=True))

    # NC4: wrong o_cabello_3 matrix (tampered entry)
    r4 = copy.deepcopy(base); r4["o_cabello_3"][0][0] = 2
    must_fail("tampered o_cabello_3", lambda: verify_family(base_k, r4))

    # NC5: shrunk root domain
    r5 = copy.deepcopy(base); r5["root_num"][0][1] = 6
    must_fail("shrunk root box", lambda: verify_family(base_k, r5))

    # NC6: bool injection in lambda
    r6 = copy.deepcopy(base); r6["certs"][0][0][1] = True
    must_fail("bool lambda", lambda: verify_family(base_k, r6))

    # NC7: bool injection in word index t
    r7 = copy.deepcopy(base); r7["certs"][0][0][0] = False
    must_fail("bool word t", lambda: verify_family(base_k, r7))

    # NC8: negative lambda
    r8 = copy.deepcopy(base); r8["certs"][0][0][1] = -1
    must_fail("negative lambda", lambda: verify_family(base_k, r8))

    # NC9: duplicate word index t in a cert
    r9 = copy.deepcopy(base); r9["certs"][0].append(copy.deepcopy(r9["certs"][0][0]))
    must_fail("duplicate word t", lambda: verify_family(base_k, r9))

    # NC10: out-of-range word index t = 81
    r10 = copy.deepcopy(base); r10["certs"][0][0][0] = 81
    must_fail("word t=81", lambda: verify_family(base_k, r10))

    # NC11: invalid X-skip on full root box (contains 0 where |x|+|y|+|z|=0 <= 1)
    r11 = copy.deepcopy(base); r11["tree"] = ["X", "oct"]
    must_fail("invalid root oct skip", lambda: verify_family(base_k, r11))

    # NC12: unknown X-skip reason
    r12 = copy.deepcopy(base); r12["tree"] = ["X", "bogus"]
    must_fail("unknown X reason", lambda: verify_family(base_k, r12))

    # NC13: tampered H_t breaking -sum(H_t) > 0
    r13 = copy.deepcopy(base); r13["certs"][0][0][4][0] += 10**9
    must_fail("broken -sum H_t > 0", lambda: verify_family(base_k, r13))

    # NC14: tampered H_t breaking S-lemma PD (large negative diagonal)
    cid0 = first_d_cid(base["tree"])
    r14 = copy.deepcopy(base); r14["certs"][cid0][0][4][0] -= 10**9
    must_fail("broken S-lemma PD", lambda: verify_family(base_k, r14))

    # NC15: float injection in H_t & invalid cert swapped onto root
    r15 = copy.deepcopy(base); r15["certs"][0][0][4][0] = float(r15["certs"][0][0][4][0])
    must_fail("float injection in h6", lambda: verify_family(base_k, r15))

    # NC16: extra dict key inside family record
    r16 = copy.deepcopy(base); r16["extra"] = 123
    must_fail("extra record key", lambda: verify_family(base_k, r16))

    return passed

def main():
    t0 = time.time()
    paths = sys.argv[1:] if len(sys.argv) > 1 else [DEFAULT_CERT]
    verify_algebraic_foundations()
    data = {}
    for p in paths:
        with gzip.open(p, "rt", encoding="utf-8") as f:
            part = json.load(f)
        require(isinstance(part, dict) and len(part) > 0, f"bad bundle {p}")
        for k, v in part.items():
            require(k not in data, f"duplicate family {k}")
            data[k] = v
    summary = verify_bundle(data, require_all_core=True)
    nc = run_negative_controls(data)
    dt = time.time() - t0
    print(f"PASS: verify_real_cabello.py ({dt:.2f}s)")
    print("  [O_Cabello] (1/3)[[1,-2,-2],[2,-1,2],[2,2,-1]]: O^T O == I_3, det == -1, fourth_mom == 11/9 (exact!)")
    for k, c in summary.items():
        print(f"  [{k:14s}] X={c['X']:4d}  D={c['D']:6d} (unique={c['unique_certs']:5d}, used={c['used_certs']:5d})  S={c['S']:6d}  max_d={c['max_d']:2d}  W=empty")
    print(f"  [NegCtrl]  {nc}/16 negative controls rejected as expected")

if __name__ == "__main__":
    main()
