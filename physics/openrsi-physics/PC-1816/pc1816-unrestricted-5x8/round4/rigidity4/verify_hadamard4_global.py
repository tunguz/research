#!/usr/bin/env python3
"""Exact standalone verifier for the global rigidity theorem on the complete
4-parameter Haagerup complex Hadamard family (pure standard-library Python 3.9+,
assertions enabled, ZERO floating-point arithmetic in any bound or check!).

Theorem (Global rigidity of mutually unbiased extensions of a qutrit basis):
  Let A = (B_0, B_1, B_2, B_3) be ANY quadruple of orthonormal bases of C^3 such
  that B_1, B_2, B_3 are each mutually unbiased with respect to B_0
  (|<a, b>|^2 = 1/3 for all a in B_0, b in B_x, x = 1, 2, 3).
  By the elementary 3x3 Haagerup theorem (proved in REPORT.md in 5 lines), A is
  equivalent (under simultaneous unitary conjugation, basis relabeling, and ray
  phases) to a member of the 4-torus
    A(u) = (I, F_0, diag(1, e^{ia_1}, e^{ib_1}) F_0, diag(1, e^{ia_2}, e^{ib_2}) F_0),
  with u = (x_1, y_1, x_2, y_2) in [0, 1]^4,
       a_k = 2*pi*(x_k / 3),   b_k = 2*pi*(y_k - x_k / 3),
  using exact Z-shift periodicity B(a + 2*pi/3, b - 2*pi/3) = B(a, b).

  If W(A(u)) is nonempty (i.e., there exists ANY shared two-qutrit state, pure or
  mixed including rank-deficient marginals, where every Alice word is individually
  excludable by some finite complex Bob POVM), then u is one of the two exact
  Hesse MUB points (0, 1/3, 0, 2/3) or (0, 2/3, 0, 1/3) (mod Z^4), and G = I/3.
  Consequently, NO 4x10 or 4x11 perfect game exists in this entire family (the
  unique viable configuration is Hesse, which requires exact minimum 12).

Exact arithmetic components:
  1. pi bracketed by Machin's formula pi/4 = 4*atan(1/5) - atan(1/239) in Fraction
     with PI_HI - PI_LO < 10^{-17}.
  2. cos(2*pi*q), sin(2*pi*q) computed via quadrant reduction to |t| <= pi/4 and
     alternating degree-18 Taylor polynomials in exact Fraction, rounded to integer
     multiples of 1/SCALE (SCALE = 10^14) with proved total error |e^{i 2pi q} - z| <= 10^{-13}.
  3. 72-element GL(4, Z) exact equivalence group verified from 5 generators.
  4. ["S", gid] leaves checked by exact Fraction piecewise-linear interval arithmetic
     on the continuous Z^4-periodic triangle-wave potential Phi(u) with affine cancellation.
  5. ["H", hid, k] leaves checked strictly inside the Theorem B ball ||theta||_2 <= 7/100 rad
     (independently verified over Q(sqrt(3)) by verify_hesse_radius.py).
  6. ["D", items] leaves checked in exact arbitrary-precision integer Z[sqrt(3)]
     arithmetic using exact math.isqrt Gershgorin bounds on planes x = 2, 3, exact
     plane PSD on x = 0, 1, and exact Z[i] Sylvester's criterion on M = -sum H_w > 0.

Run:
  python3 -B verify_hadamard4_global.py [cert_hadamard4.json.gz]
"""
from collections import deque
from fractions import Fraction
import gzip
import json
import math
import os
import sys
import time

if not __debug__:
    raise RuntimeError("Run verify_hadamard4_global.py with assertions enabled (no -O).")


def require(cond, msg):
    if not cond:
        raise ValueError(msg)


# --- 1. Exact rational pi bracket via Machin's formula ---

def atan_inv_bounds(n, terms):
    """Exact (lo, hi) Fraction bracket for arctan(1/n) using alternating Taylor series.
    Requires integer n >= 2 and even terms >= 2."""
    assert n >= 2 and terms >= 2 and terms % 2 == 0
    s = Fraction(0)
    inv_n2 = Fraction(1, n * n)
    pw = Fraction(1, n)
    for k in range(terms):
        term = pw / (2 * k + 1)
        if k % 2 == 0:
            s += term
        else:
            s -= term
        pw *= inv_n2
    # Alternating series with strictly decreasing magnitudes:
    # after an even number of terms (last subtracted), s < atan(1/n) < s + next_term
    next_term = pw / (2 * terms + 1)
    return s, s + next_term


def compute_pi_bounds():
    a_lo, a_hi = atan_inv_bounds(5, 16)
    b_lo, b_hi = atan_inv_bounds(239, 6)
    pi_lo = 4 * (4 * a_lo - b_hi)
    pi_hi = 4 * (4 * a_hi - b_lo)
    assert pi_lo < pi_hi
    assert pi_hi - pi_lo < Fraction(1, 10**18)
    # Truncate to compact 10^18 denominators for fast arithmetic
    D = 10**18
    plo = Fraction(pi_lo.numerator * D // pi_lo.denominator, D)
    phi = Fraction((pi_hi.numerator * D + pi_hi.denominator - 1) // pi_hi.denominator, D)
    assert plo <= pi_lo < pi_hi <= phi
    assert phi - plo < Fraction(3, 10**18)
    return plo, phi


PI_LO, PI_HI = compute_pi_bounds()
TWO_PI_HI = 2 * PI_HI
PI_MID = (PI_LO + PI_HI) / 2
PI_ERR = (PI_HI - PI_LO) / 2  # < 1.5e-18

# Integer scaling for exact cos/sin and Gershgorin bounds
SCALE = 10**14
M_SCALE = 10**6
# Proved upper bound on |e^{i 2pi q} - (c_int + i s_int)/SCALE| for every q in Q:
#   |cos(t_mid) - c_int/SCALE| <= 1/(2*SCALE) + |rem_cos|
#   |cos(2pi q) - cos(t_mid)|  <= |2*q| * PI_ERR <= PI_ERR (after reduction |q| <= 1/8)
#   Total per component <= 5e-15 + 1e-17 + 1.5e-18 < 6e-15
#   Complex modulus <= sqrt(2) * 6e-15 < 10^{-14}! Use conservative 10^{-12} (1000x below 10^{-9} builder slack!).
TRIG_ERR = Fraction(1, 10**12)
# Exact factorials up to 20
FACT = [1]
for _i in range(1, 21):
    FACT.append(FACT[-1] * _i)

_TRIG_CACHE = {}


def cis_int(q):
    """Given exact Fraction q, return integer pair (c_int, s_int) such that
    |exp(2*pi*i*q) - (c_int + i*s_int) / SCALE| <= TRIG_ERR = 10^{-12} (EXACT!)."""
    # Reduce q mod 1 into [0, 1)
    q = q - math.floor(q)
    hit = _TRIG_CACHE.get(q)
    if hit is not None:
        return hit
    # Map q in [0, 1) into [0, 1/4) via exact quarter-turn rotation
    quad = int(q * 4)  # 0, 1, 2, 3
    if quad == 4:
        quad = 0
        q_r = Fraction(0)
    else:
        q_r = q - Fraction(quad, 4)
    # Shift into [-1/8, 1/8]
    if q_r > Fraction(1, 8):
        q_r -= Fraction(1, 4)
        quad = (quad + 1) % 4
    # Now |q_r| <= 1/8, so |t| = |2*pi*q_r| <= pi/4 < 4/5
    t = 2 * PI_MID * q_r
    assert abs(t) < Fraction(4, 5)
    t2 = t * t
    # cos(t) = sum_{k=0}^8 (-1)^k t^{2k} / (2k)! , remainder <= (4/5)^18 / 18! < 3e-18
    c_val = Fraction(0)
    pw = Fraction(1)
    for k in range(9):
        term = pw / FACT[2 * k]
        c_val = c_val + term if k % 2 == 0 else c_val - term
        pw *= t2
    # sin(t) = sum_{k=0}^8 (-1)^k t^{2k+1} / (2k+1)! , remainder <= (4/5)^19 / 19! < 2e-19
    s_val = Fraction(0)
    pw = t
    for k in range(9):
        term = pw / FACT[2 * k + 1]
        s_val = s_val + term if k % 2 == 0 else s_val - term
        pw *= t2
    # Apply exact quarter turn: i^quad * (c_val + i s_val)
    if quad == 1:
        c_val, s_val = -s_val, c_val
    elif quad == 2:
        c_val, s_val = -c_val, -s_val
    elif quad == 3:
        c_val, s_val = s_val, -c_val
    # Round to nearest integer multiple of 1/SCALE (error <= 1/(2*SCALE) = 5e-15)
    ci = (c_val.numerator * SCALE + c_val.denominator // 2) // c_val.denominator
    si = (s_val.numerator * SCALE + s_val.denominator // 2) // s_val.denominator
    res = (ci, si)
    _TRIG_CACHE[q] = res
    return res


def assert_taylor_remainders():
    """Verify the exact truncation error bounds asserted in cis_int."""
    assert Fraction(4, 5) ** 18 / FACT[18] < Fraction(1, 10**17)
    assert Fraction(4, 5) ** 19 / FACT[19] < Fraction(1, 10**18)
    assert PI_HI / 4 < Fraction(4, 5)
    # Per-component error <= 1/(2*SCALE) + 1e-17 + PI_ERR/4 < 6e-15; 2*(6e-15)^2 < (1e-12)^2
    comp = Fraction(1, 2 * SCALE) + Fraction(1, 10**17) + PI_ERR
    assert 2 * comp * comp <= TRIG_ERR * TRIG_ERR


# --- 2. Exact 72-element GL(4, Z) symmetry group ---

def mat4_mul(A, B):
    return tuple(
        tuple(sum(A[i][k] * B[k][j] for k in range(4)) for j in range(4))
        for i in range(4)
    )


def mat4_det(M):
    """Exact 4x4 integer determinant."""
    def det3(A):
        return (A[0][0] * (A[1][1] * A[2][2] - A[1][2] * A[2][1])
                - A[0][1] * (A[1][0] * A[2][2] - A[1][2] * A[2][0])
                + A[0][2] * (A[1][0] * A[2][1] - A[1][1] * A[2][0]))
    s = 0
    for c in range(4):
        sub = [[M[r][j] for j in range(4) if j != c] for r in range(1, 4)]
        s += (-1 if c % 2 else 1) * M[0][c] * det3(sub)
    return s


def build_symmetry_group():
    # Five elementary generators on u = (x1, y1, x2, y2) mod Z^4:
    #   a_k = 2*pi*(x_k/3), b_k = 2*pi*(y_k - x_k/3)
    # 1. Swap B_2 <-> B_3: (x1,y1,x2,y2) -> (x2,y2,x1,y1)
    g_swap23 = ((0, 0, 1, 0), (0, 0, 0, 1), (1, 0, 0, 0), (0, 1, 0, 0))
    # 2. Swap B_1 <-> B_2 via global diag(1, e^{-ia1}, e^{-ib1}): p1->-p1, p2->p2-p1
    g_swap12 = ((-1, 0, 0, 0), (0, -1, 0, 0), (-1, 0, 1, 0), (0, -1, 0, 1))
    # 3. Complex conjugation (a,b) -> (-a,-b)
    g_conj = ((-1, 0, 0, 0), (0, -1, 0, 0), (0, 0, -1, 0), (0, 0, 0, -1))
    # 4. Coordinate swap e_1 <-> e_2: (a,b) -> (b,a), so y'=y, x'=3y-x
    g_cswap = ((-1, 3, 0, 0), (0, 1, 0, 0), (0, 0, -1, 3), (0, 0, 0, 1))
    # 5. Cyclic coordinate shift X: (a,b) -> (-b, a-b), so x'=x-3y, y'=x-2y
    g_cshift = ((1, -3, 0, 0), (1, -2, 0, 0), (0, 0, 1, -3), (0, 0, 1, -2))
    gens = (g_swap23, g_swap12, g_conj, g_cswap, g_cshift)
    for g in gens:
        assert abs(mat4_det(g)) == 1
    I4 = ((1, 0, 0, 0), (0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1))
    seen = {tuple(x for row in I4 for x in row): I4}
    q = deque([I4])
    while q:
        M = q.popleft()
        for g in gens:
            N = mat4_mul(g, M)
            k = tuple(x for row in N for x in row)
            if k not in seen:
                seen[k] = N
                q.append(N)
                assert len(seen) <= 72
    assert len(seen) == 72
    keys = sorted(seen.keys())
    glist = [seen[k] for k in keys]
    id_idx = glist.index(I4)
    # Also verify exact Hesse orbit {(0,1/3,0,2/3), (0,2/3,0,1/3)} mod Z^4 has size 2
    h0 = (Fraction(0), Fraction(1, 3), Fraction(0), Fraction(2, 3))
    horb = set()
    for g in glist:
        v = tuple((sum(g[r][c] * h0[c] for c in range(4))) % 1 for r in range(4))
        horb.add(v)
    h1 = (Fraction(0), Fraction(2, 3), Fraction(0), Fraction(1, 3))
    assert horb == {h0, h1}
    return glist, id_idx, (h0, h1)


# --- 3. Exact Fraction symmetry pruning on triangle-wave potential Phi(u) ---

def tri_val(z):
    """Exact tri(z) = min(z mod 1, 1 - (z mod 1)) for Fraction z."""
    f = z - math.floor(z)
    return f if f <= Fraction(1, 2) else 1 - f


def tri_interval_exact(lo, hi):
    """Exact (min_val, max_val, affine) of tri(z) on closed interval [lo, hi] in Q.
    If [lo, hi] lies within a single closed half-unit interval [m/2, (m+1)/2],
    tri(z) is EXACTLY affine slope*z + const on ALL of [lo, hi]!"""
    two_lo = 2 * lo
    two_hi = 2 * hi
    m_lo = math.floor(two_lo)
    # Largest integer strictly less than two_hi (or m_lo if lo == hi)
    if lo == hi:
        m_hi = m_lo
    else:
        m_hi = math.ceil(two_hi) - 1
    if m_lo == m_hi:
        # Entire closed interval [lo, hi] subseteq [m_lo/2, (m_lo+1)/2]!
        if m_lo % 2 == 0:
            k = m_lo // 2
            return lo - k, hi - k, (1, -k)
        else:
            k = (m_lo - 1) // 2
            return (k + 1) - hi, (k + 1) - lo, (-1, k + 1)
    if hi - lo >= Fraction(1, 2):
        # Could still compute exact, safe universal bound [0, 1/2] is valid
        vals = [tri_val(lo), tri_val(hi)]
        for m in range(m_lo + 1, min(m_hi + 2, m_lo + 4)):
            if lo <= Fraction(m, 2) <= hi:
                vals.append(Fraction(0) if m % 2 == 0 else Fraction(1, 2))
        return min(vals), max(vals), None
    vals = [tri_val(lo), tri_val(hi)]
    for m in range(m_lo + 1, m_hi + 1):
        vals.append(Fraction(0) if m % 2 == 0 else Fraction(1, 2))
    return min(vals), max(vals), None


def verify_sym_prune(lo, hi, gid, glist, id_idx, phi_terms):
    """Exact proof that Phi(g(u)) < Phi(u) for ALL u in [lo, hi]."""
    require(isinstance(gid, int) and 0 <= gid < 72 and gid != id_idx, "invalid symmetry gid")
    g = glist[gid]
    # Exact interval image g([lo, hi])
    glo = [None] * 4
    ghi = [None] * 4
    for r in range(4):
        a = Fraction(0)
        b = Fraction(0)
        gr = g[r]
        for c in range(4):
            v = gr[c]
            if v > 0:
                a += v * lo[c]
                b += v * hi[c]
            elif v < 0:
                a += v * hi[c]
                b += v * lo[c]
        glo[r] = a
        ghi[r] = b
    aff = [Fraction(0)] * 4
    cst = Fraction(0)
    for w, j, s in phi_terms:
        b_mn, b_mx, b_aff = tri_interval_exact(lo[j] - s, hi[j] - s)
        g_mn, g_mx, g_aff = tri_interval_exact(glo[j] - s, ghi[j] - s)
        if b_aff is not None and g_aff is not None:
            gs, gc = g_aff
            bs, bc = b_aff
            gj = g[j]
            wgs = w * gs
            for c in range(4):
                if gj[c]:
                    aff[c] += wgs * gj[c]
            aff[j] -= w * bs
            cst += w * ((gc - gs * s) - (bc - bs * s))
        elif g_aff is not None:
            gs, gc = g_aff
            gj = g[j]
            wgs = w * gs
            for c in range(4):
                if gj[c]:
                    aff[c] += wgs * gj[c]
            cst += w * ((gc - gs * s) - b_mn)
        elif b_aff is not None:
            bs, bc = b_aff
            aff[j] -= w * bs
            cst += w * (g_mx - (bc - bs * s))
        else:
            cst += w * (g_mx - b_mn)
    mx = cst
    for c in range(4):
        ac = aff[c]
        if ac > 0:
            mx += ac * hi[c]
        elif ac < 0:
            mx += ac * lo[c]
    require(mx < 0, "symmetry prune inequality")
    # Independent direct-evaluation cross-check at the exact box midpoint!
    mid = [(lo[c] + hi[c]) / 2 for c in range(4)]
    gmid = [sum(g[r][c] * mid[c] for c in range(4)) for r in range(4)]
    phi_m = sum(w * tri_val(mid[j] - s) for w, j, s in phi_terms)
    phi_gm = sum(w * tri_val(gmid[j] - s) for w, j, s in phi_terms)
    assert phi_gm - phi_m <= mx < 0, "affine envelope violated at midpoint!"


# --- 4. Exact Fraction Hesse ball check (Theorem B: ||theta||_2 <= 7/100 rad) ---

R_BALL_SQ = Fraction(7, 100) ** 2
FOUR_PI_HI_SQ = 4 * PI_HI * PI_HI


def verify_hesse_prune(lo, hi, hid, k_shift, hesse_pts):
    """Verify entire closed box [lo, hi] lies in ||theta||_2 <= 7/100 rad around hesse_pts[hid] + k_shift."""
    require(hid in (0, 1), "invalid Hesse id")
    require(isinstance(k_shift, list) and len(k_shift) == 4 and all(type(x) is int for x in k_shift),
            "invalid integer shift")
    hp = hesse_pts[hid]
    d_lo = [lo[i] - (hp[i] + k_shift[i]) for i in range(4)]
    d_hi = [hi[i] - (hp[i] + k_shift[i]) for i in range(4)]
    # Convex separable quadratic (dx1/3)^2 + (dy1 - dx1/3)^2 + (dx2/3)^2 + (dy2 - dx2/3)^2
    # attains its maximum on [d_lo, d_hi] at a vertex!
    mx1 = Fraction(0)
    for dx in (d_lo[0], d_hi[0]):
        dx3 = dx / 3
        for dy in (d_lo[1], d_hi[1]):
            v = dx3 * dx3 + (dy - dx3) * (dy - dx3)
            if v > mx1:
                mx1 = v
    mx2 = Fraction(0)
    for dx in (d_lo[2], d_hi[2]):
        dx3 = dx / 3
        for dy in (d_lo[3], d_hi[3]):
            v = dx3 * dx3 + (dy - dx3) * (dy - dx3)
            if v > mx2:
                mx2 = v
    require(FOUR_PI_HI_SQ * (mx1 + mx2) <= R_BALL_SQ, "Hesse ball radius")


# --- 5. Exact integer Z[sqrt(3)] plane PSD & Sylvester checks ---

def z3_nonneg(a, b):
    """Exact check a + b * sqrt(3) >= 0 for arbitrary-precision Python ints a, b."""
    if a >= 0 and b >= 0:
        return True
    if a <= 0 and b <= 0:
        return a == 0 and b == 0
    aa = a * a
    bb3 = 3 * b * b
    return aa >= bb3 if a > 0 else bb3 >= aa


def psd_on_fourier_plane_int(h0, h1, h2, r01, i01, r02, i02, r12, i12, j, t_shift):
    """Exact check that 3x3 Hermitian H - t_shift*I (entries in Z[i]) is PSD on f_j^perp,
    where f_j = (1, w^j, w^{-j}), j in {0, 1, 2}, w = (-1 + i*sqrt(3))/2.

    Uses exact orthogonal basis of f_j^perp:
      u_0 = (1, -w^j, 0),            ||u_0||^2 = 2
      u_1 = (1,  w^j, -2*w^{-j}),    ||u_1||^2 = 6
    Multiplies u_0, u_1 forms by 2 to stay strictly in Z[sqrt(3)] (pure Python ints!):
      P = 2 * (u_0^* H u_0 - 2*t_shift)   in Z[sqrt(3)]
      Q = 2 * (u_1^* H u_1 - 6*t_shift)   in Z[sqrt(3)]
      R = 2 * (u_0^* H u_1) = (Rr_a + Rr_b*s3) + i*(Ri_a + Ri_b*s3)
    Check P >= 0, Q >= 0, and P*Q - (Rr^2 + Ri^2) >= 0 in exact Z[sqrt(3)]!
    """
    # Let 2*w^j = c + i*s*sqrt(3):
    #   j=0: (c, s) = ( 2,  0)
    #   j=1: (c, s) = (-1,  1)
    #   j=2: (c, s) = (-1, -1)
    # Note w^{-j} = conj(w^j) => 2*w^{-j} = c - i*s*sqrt(3), and w^{2j} = w^{-j}!
    if j == 0:
        # Pure integer fast path (s = 0): u_0 = (1, -1, 0), u_1 = (1, 1, -2)
        p = h0 + h1 - 2 * r01 - 2 * t_shift
        if p < 0:
            return False
        q = h0 + h1 + 4 * h2 + 2 * r01 - 4 * r02 - 4 * r12 - 6 * t_shift
        if q < 0:
            return False
        # u_0^* H u_1 = (h0 - h1) + (H01 - H10) - 2*H02 + 2*H12
        #             = (h0 - h1 - 2*r02 + 2*r12) + i*(2*i01 - 2*i02 + 2*i12)
        rr = h0 - h1 - 2 * r02 + 2 * r12
        ri = 2 * (i01 - i02 + i12)
        return p * q >= rr * rr + ri * ri

    s = 1 if j == 1 else -1  # c = -1, s = +-1; 2*w^j = -1 + i*s*s3, 2*w^{-j} = -1 - i*s*s3
    # 1. P = 2 * (h0 + h1 - 2*Re(H01 * w^j) - 2*t_shift)
    #    2*Re((r01 + i*i01)*(-1 + i*s*s3)) = 2*(-r01 - s*i01*s3)
    #    So P = (2*(h0 + h1 - 2*t_shift) + 2*r01) + (2*s*i01)*s3
    pa = 2 * (h0 + h1 - 2 * t_shift + r01)
    pb = 2 * s * i01
    if not z3_nonneg(pa, pb):
        return False

    # 2. Q = 2 * (u_1^* H u_1 - 6*t_shift), where u_1 = (1, w^j, -2*w^{-j}):
    #    u_1^* H u_1 = h0 + h1 + 4*h2
    #                  + 2*Re(H01 * w^j)
    #                  - 4*Re(H02 * w^{-j})
    #                  - 4*Re(H12 * w^{-2j})   [since (w^j)^* * (-2*w^{-j}) = -2*w^{-2j} = -2*w^j!]
    #    Multiply by 2 (using 2*w^j = -1 + i*s*s3, 2*w^{-j} = -1 - i*s*s3):
    #      4*Re(H01 * w^j) = 2*(-r01 - s*i01*s3)
    #     -8*Re(H02 * w^{-j}) = -4*(-r02 + s*i02*s3) = 4*r02 - 4*s*i02*s3
    #     -8*Re(H12 * w^j) = -4*(-r12 - s*i12*s3) = 4*r12 + 4*s*i12*s3
    qa = 2 * (h0 + h1 + 4 * h2 - 6 * t_shift - r01 + 2 * r02 + 2 * r12)
    qb = 2 * s * (-i01 - 2 * i02 + 2 * i12)
    if not z3_nonneg(qa, qb):
        return False

    # 3. R = 2 * u_0^* H u_1, where u_0^* = (1, -w^{-j}, 0), u_1 = (1, w^j, -2*w^{-j}):
    #    u_0^* H u_1 = h0 - h1
    #                  + H01 * w^j
    #                  - H10 * w^{-j}          [= -conj(H01 * w^j) => sum is 2*i*Im(H01 * w^j)!]
    #                  - 2 * H02 * w^{-j}
    #                  + 2 * H12 * w^{-2j}     [= +2 * H12 * w^j]
    #    Multiply by 2:
    #      2*(h0 - h1)
    #      + 2*i*Im((r01 + i*i01)*(-1 + i*s*s3)) = 2*i*(-i01 + s*r01*s3)
    #      - 2*(r02 + i*i02)*(-1 - i*s*s3)       = 2*(r02 - s*i02*s3) + 2*i*(i02 + s*r02*s3)
    #      + 2*(r12 + i*i12)*(-1 + i*s*s3)       = 2*(-r12 - s*i12*s3) + 2*i*(-i12 + s*r12*s3)
    rra = 2 * (h0 - h1 + r02 - r12)
    rrb = 2 * s * (-i02 - i12)
    ria = 2 * (-i01 + i02 - i12)
    rib = 2 * s * (r01 + r02 + r12)

    # Exact determinant in Z[sqrt(3)]: P*Q - (Rr^2 + Ri^2) >= 0
    da = (pa * qa + 3 * pb * qb) - (rra * rra + 3 * rrb * rrb + ria * ria + 3 * rib * rib)
    db = (pa * qb + pb * qa) - 2 * (rra * rrb + ria * rib)
    return z3_nonneg(da, db)


def psd_on_axis_plane_int(h0, h1, h2, r01, i01, r02, i02, r12, i12, a):
    if a == 0:
        return h1 >= 0 and h2 >= 0 and h1 * h2 >= r12 * r12 + i12 * i12
    if a == 1:
        return h0 >= 0 and h2 >= 0 and h0 * h2 >= r02 * r02 + i02 * i02
    return h0 >= 0 and h1 >= 0 and h0 * h1 >= r01 * r01 + i01 * i01


def strictly_pd_int(m0, m1, m2, r01, i01, r02, i02, r12, i12):
    """Exact Sylvester's criterion for 3x3 Hermitian M > 0 over Z[i]."""
    if m0 <= 0:
        return False
    n01 = r01 * r01 + i01 * i01
    p2 = m0 * m1 - n01
    if p2 <= 0:
        return False
    n02 = r02 * r02 + i02 * i02
    n12 = r12 * r12 + i12 * i12
    # det = m0*m1*m2 + 2*Re(M01 * M12 * conj(M02)) - m0*|M12|^2 - m1*|M02|^2 - m2*|M01|^2
    # M01*M12 = (r01*r12 - i01*i12) + i*(r01*i12 + i01*r12)
    tr_re = (r01 * r12 - i01 * i12) * r02 + (r01 * i12 + i01 * r12) * i02
    det = m0 * m1 * m2 + 2 * tr_re - m0 * n12 - m1 * n02 - m2 * n01
    return det > 0


def ceil_mul_scale(frac_val):
    """Smallest integer >= frac_val * SCALE."""
    num = frac_val.numerator * SCALE
    den = frac_val.denominator
    return (num + den - 1) // den


def isqrt_ceil_scaled(re_i, im_i):
    """Smallest integer m >= sqrt(re_i^2 + im_i^2) * M_SCALE."""
    n = (re_i * re_i + im_i * im_i) * (M_SCALE * M_SCALE)
    if n == 0:
        return 0
    return math.isqrt(n - 1) + 1


def verify_dual_prune(lo, hi, items):
    """Verify exact 2-plane-only Gershgorin robust dual certificate on closed box [lo, hi]."""
    require(isinstance(items, list) and len(items) >= 1, "empty dual list")
    mid = [(lo[i] + hi[i]) / 2 for i in range(4)]
    hw = [(hi[i] - lo[i]) / 2 for i in range(4)]

    # Exact center phases q (in turns, angle = 2*pi*q)
    qa1 = mid[0] / 3
    qb1 = mid[1] - qa1
    qba1 = qb1 - qa1
    qa2 = mid[2] / 3
    qb2 = mid[3] - qa2
    qba2 = qb2 - qa2

    ca1, sa1 = cis_int(qa1)
    cb1, sb1 = cis_int(qb1)
    cba1, sba1 = cis_int(qba1)
    ca2, sa2 = cis_int(qa2)
    cb2, sb2 = cis_int(qb2)
    cba2, sba2 = cis_int(qba2)

    # Exact upper bounds on phase variations + TRIG_ERR (scaled by SCALE)
    # Note |e^{i a} - (c_a + i s_a)/SCALE| <= |e^{ia} - e^{ia0}| + TRIG_ERR <= |a - a0| + TRIG_ERR
    h2a = ceil_mul_scale(TWO_PI_HI * (hw[0] / 3) + TRIG_ERR)
    h2b = ceil_mul_scale(TWO_PI_HI * (hw[1] + hw[0] / 3) + TRIG_ERR)
    h2ba = ceil_mul_scale(TWO_PI_HI * (hw[1] + hw[0] * Fraction(2, 3)) + TRIG_ERR)
    h3a = ceil_mul_scale(TWO_PI_HI * (hw[2] / 3) + TRIG_ERR)
    h3b = ceil_mul_scale(TWO_PI_HI * (hw[3] + hw[2] / 3) + TRIG_ERR)
    h3ba = ceil_mul_scale(TWO_PI_HI * (hw[3] + hw[2] * Fraction(2, 3)) + TRIG_ERR)

    s0 = s1 = s2 = sr01 = si01 = sr02 = si02 = sr12 = si12 = 0
    for rec in items:
        require(isinstance(rec, list) and len(rec) == 10 and all(type(x) is int for x in rec),
                "malformed dual record")
        wi, h0, h1, h2, r01, i01, r02, i02, r12, i12 = rec
        require(0 <= wi < 81, "word index out of range")
        w0 = wi // 27
        w1 = (wi // 9) % 3
        w2 = (wi // 3) % 3
        w3 = wi % 3

        # Planes 0 and 1 (unperturbed B_0 = I, B_1 = F_0)
        require(psd_on_axis_plane_int(h0, h1, h2, r01, i01, r02, i02, r12, i12, w0),
                "plane 0 PSD")
        require(psd_on_fourier_plane_int(h0, h1, h2, r01, i01, r02, i02, r12, i12, w1, 0),
                "plane 1 PSD")

        # Exact integer Gershgorin shifts t2, t3 (scaled by SCALE)
        m0 = isqrt_ceil_scaled(r01, i01)
        m1 = isqrt_ceil_scaled(r02, i02)
        m2 = isqrt_ceil_scaled(r12, i12)
        t2_raw = max(m0 * h2a + m1 * h2b, m0 * h2a + m2 * h2ba, m1 * h2b + m2 * h2ba)
        t2 = (t2_raw + M_SCALE - 1) // M_SCALE
        t3_raw = max(m0 * h3a + m1 * h3b, m0 * h3a + m2 * h3ba, m1 * h3b + m2 * h3ba)
        t3 = (t3_raw + M_SCALE - 1) // M_SCALE

        # Plane 2: H'_2 = D(a1, b1)^* H D(a1, b1) (approx scaled by SCALE) - t2*I >= 0 on f_{w2}^perp
        h0s = h0 * SCALE
        h1s = h1 * SCALE
        h2s = h2 * SCALE
        require(psd_on_fourier_plane_int(
            h0s, h1s, h2s,
            r01 * ca1 - i01 * sa1, r01 * sa1 + i01 * ca1,
            r02 * cb1 - i02 * sb1, r02 * sb1 + i02 * cb1,
            r12 * cba1 - i12 * sba1, r12 * sba1 + i12 * cba1,
            w2, t2,
        ), "plane 2 robust PSD")

        # Plane 3: H'_3 = D(a2, b2)^* H D(a2, b2) (approx scaled by SCALE) - t3*I >= 0 on f_{w3}^perp
        require(psd_on_fourier_plane_int(
            h0s, h1s, h2s,
            r01 * ca2 - i01 * sa2, r01 * sa2 + i01 * ca2,
            r02 * cb2 - i02 * sb2, r02 * sb2 + i02 * cb2,
            r12 * cba2 - i12 * sba2, r12 * sba2 + i12 * cba2,
            w3, t3,
        ), "plane 3 robust PSD")

        s0 -= h0; s1 -= h1; s2 -= h2
        sr01 -= r01; si01 -= i01
        sr02 -= r02; si02 -= i02
        sr12 -= r12; si12 -= i12

    require(strictly_pd_int(s0, s1, s2, sr01, si01, sr02, si02, sr12, si12), "Sylvester PD")


def verify_fourier_formula_selftest():
    """Cross-check psd_on_fourier_plane_int against known exact Eisenstein dual H_0!"""
    # H_0 = [[-1, -1, 0], [-1, 0, 0], [0, 0, 1]] is PSD on e_0^perp and (1,1,1)^perp (j=0),
    # and NOT PSD on (1, w, w^2)^perp (j=1)! Check directly:
    assert psd_on_axis_plane_int(-1, 0, 1, -1, 0, 0, 0, 0, 0, 0)
    assert psd_on_fourier_plane_int(-1, 0, 1, -1, 0, 0, 0, 0, 0, 0, 0)
    # On j=1: u_0 = (1, -w, 0), u_0^* H_0 u_0 = -1 + 0 - 2*Re(-w) = -1 - 1 = -2 < 0!
    assert not psd_on_fourier_plane_int(-1, 0, 1, -1, 0, 0, 0, 0, 0, 1, 0)
    assert not psd_on_fourier_plane_int(-1, 0, 1, -1, 0, 0, 0, 0, 0, 2, 0)
    # Conjugate H_0 by Z = diag(1, w, w^2): (0,1) entry becomes -w^2; test H = I >= t*I iff t <= 1
    assert psd_on_fourier_plane_int(1, 1, 1, 0, 0, 0, 0, 0, 0, 1, 1)
    assert not psd_on_fourier_plane_int(1, 1, 1, 0, 0, 0, 0, 0, 0, 1, 2)
    assert psd_on_fourier_plane_int(1, 1, 1, 0, 0, 0, 0, 0, 0, 2, 1)
    assert not psd_on_fourier_plane_int(1, 1, 1, 0, 0, 0, 0, 0, 0, 2, 2)
    # Rank-1 test: H = f_1 f_1^* (orthogonal to f_1^perp -> zero form on f_1^perp, NOT PSD for t=1!)
    # Approximate with diagonal + exact offdiag: for f_1 = (1, w, w^2), H = -I is never PSD
    assert not psd_on_fourier_plane_int(-1, -1, -1, 0, 0, 0, 0, 0, 0, 1, 0)
    # Test H = [[1, 1, 0], [1, 1, 0], [0, 0, 0]] (PSD everywhere!)
    for j in (0, 1, 2):
        assert psd_on_fourier_plane_int(1, 1, 0, 1, 0, 0, 0, 0, 0, j, 0)
        assert not psd_on_fourier_plane_int(1, 1, 0, 1, 0, 0, 0, 0, 0, j, 1)
    # Test non-zero imaginary part: v = (1, i, 1-i), H = v v^* (rank 1 PSD everywhere!)
    # v0=1, v1=i, v2=1-i => h=(1,1,2), H01=-i (0,-1), H02=1+i (1,1), H12=i*(1+i)=-1+i (-1,1)
    for j in (0, 1, 2):
        assert psd_on_fourier_plane_int(1, 1, 2, 0, -1, 1, 1, -1, 1, j, 0)
        assert not psd_on_fourier_plane_int(1, 1, 2, 0, -1, 1, 1, -1, 1, j, 1)


def expect_fail(fn, expected):
    try:
        fn()
    except ValueError as err:
        require(str(err) == expected, f"expected {expected!r}, got {str(err)!r}")
    else:
        raise AssertionError(f"negative control passed unexpectedly (expected {expected!r})")


def verify_certificate(path):
    t0 = time.time()
    assert_taylor_remainders()
    verify_fourier_formula_selftest()
    glist, id_idx, hesse_pts = build_symmetry_group()

    opener = gzip.open if path.endswith(".gz") else open
    with opener(path, "rt", encoding="utf-8") as f:
        data = json.load(f)

    require(data["r_ball"] == "7/100", "unexpected r_ball (must match Theorem B 7/100)")
    phi_terms = []
    for rec in data["phi_spec"]:
        w, j, p, q = rec
        require(all(type(x) is int for x in (w, j, p, q)) and w > 0 and 0 <= j < 4 and q > 0,
                "invalid phi_spec")
        phi_terms.append((w, j, Fraction(p, q)))

    # Iterative exact dyadic tree replay covering ALL of [0, 1]^4 (with exact volume sum == 1 check!)
    counts = {"B": 0, "S": 0, "H": 0, "D": 0, "words": 0}
    max_depth = 0
    total_vol = Fraction(0)
    sample_S = None
    sample_H = None
    sample_D = None

    # Each stack item: (node, p0, p1, p2, p3, d0, d1, d2, d3) representing [p_i / 2^{d_i}, (p_i+1) / 2^{d_i}]
    stack = [(data["tree"], 0, 0, 0, 0, 0, 0, 0, 0)]
    while stack:
        node, p0, p1, p2, p3, d0, d1, d2, d3 = stack.pop()
        tag = node[0]
        depth = d0 + d1 + d2 + d3
        if depth > max_depth:
            max_depth = depth
        if tag == "B":
            require(len(node) == 4, "malformed B node")
            ax = node[1]
            require(type(ax) is int and 0 <= ax < 4, "invalid split axis")
            counts["B"] += 1
            ps = [p0, p1, p2, p3]
            ds = [d0, d1, d2, d3]
            ds[ax] += 1
            ps_l = list(ps); ps_l[ax] = 2 * ps[ax]
            ps_r = list(ps); ps_r[ax] = 2 * ps[ax] + 1
            stack.append((node[3], ps_r[0], ps_r[1], ps_r[2], ps_r[3], ds[0], ds[1], ds[2], ds[3]))
            stack.append((node[2], ps_l[0], ps_l[1], ps_l[2], ps_l[3], ds[0], ds[1], ds[2], ds[3]))
        else:
            lo = (Fraction(p0, 1 << d0), Fraction(p1, 1 << d1), Fraction(p2, 1 << d2), Fraction(p3, 1 << d3))
            hi = (Fraction(p0 + 1, 1 << d0), Fraction(p1 + 1, 1 << d1), Fraction(p2 + 1, 1 << d2), Fraction(p3 + 1, 1 << d3))
            total_vol += Fraction(1, 1 << depth)
            if tag == "S":
                require(len(node) == 2, "malformed S node")
                verify_sym_prune(lo, hi, node[1], glist, id_idx, phi_terms)
                counts["S"] += 1
                if sample_S is None:
                    sample_S = (lo, hi, node[1])
            elif tag == "H":
                require(len(node) == 3, "malformed H node")
                verify_hesse_prune(lo, hi, node[1], node[2], hesse_pts)
                counts["H"] += 1
                if sample_H is None:
                    sample_H = (lo, hi, node[1], node[2])
            elif tag == "D":
                require(len(node) == 2, "malformed D node")
                verify_dual_prune(lo, hi, node[1])
                counts["D"] += 1
                counts["words"] += len(node[1])
                if sample_D is None and len(node[1]) >= 2:
                    sample_D = (lo, hi, node[1])
            else:
                raise ValueError(f"unknown node tag {tag!r}")

    require(total_vol == Fraction(1), "exact unit volume coverage")
    require(counts["H"] >= 1, "Hesse orbit minimizer must land in an H leaf")

    # Positive control: verify ALL 4 boundary representatives of the unique Phi-minimizing
    # Hesse point (x1 in {0,1}, x2 in {0,1}) in [0,1]^4 land in H leaves!
    def phi_eval(pt):
        return sum(w * tri_val(pt[j] - s) for w, j, s in phi_terms)
    h_min = min(hesse_pts, key=phi_eval)
    for bx1 in (Fraction(0), Fraction(1)):
        for bx2 in (Fraction(0), Fraction(1)):
            rep = (bx1, h_min[1], bx2, h_min[3])
            cur = data["tree"]
            l_pt = [Fraction(0)] * 4
            r_pt = [Fraction(1)] * 4
            while cur[0] == "B":
                ax = cur[1]
                md = (l_pt[ax] + r_pt[ax]) / 2
                if rep[ax] < md or (rep[ax] == md and rep[ax] == 0):
                    r_pt[ax] = md; cur = cur[2]
                else:
                    l_pt[ax] = md; cur = cur[3]
            require(cur[0] == "H", "Phi-minimizing Hesse point not in H leaf")

    # Negative controls (6 mutations)
    if sample_S is not None:
        lo_s, hi_s, _ = sample_S
        expect_fail(lambda: verify_sym_prune(lo_s, hi_s, id_idx, glist, id_idx, phi_terms),
                    "invalid symmetry gid")
        # Root box [0,1]^4 cannot be symmetry-pruned
        z4 = (Fraction(0),) * 4
        o4 = (Fraction(1),) * 4
        non_id = 0 if id_idx != 0 else 1
        expect_fail(lambda: verify_sym_prune(z4, o4, non_id, glist, id_idx, phi_terms),
                    "symmetry prune inequality")
    if sample_H is not None:
        lo_h, hi_h, hid, ks = sample_H
        shifted_lo = (lo_h[0] + Fraction(1, 2),) + lo_h[1:]
        shifted_hi = (hi_h[0] + Fraction(1, 2),) + hi_h[1:]
        expect_fail(lambda: verify_hesse_prune(shifted_lo, shifted_hi, hid, ks, hesse_pts),
                    "Hesse ball radius")
    if sample_D is not None:
        lo_d, hi_d, items_d = sample_D
        # Drop an item -> Sylvester PD fails (try dropping each until one fails)
        dropped_failed = False
        for k in range(len(items_d)):
            try:
                verify_dual_prune(lo_d, hi_d, items_d[:k] + items_d[k+1:])
            except ValueError as err:
                if str(err) == "Sylvester PD":
                    dropped_failed = True
                    break
        require(dropped_failed, "negative control drop dual")
        # Subtract large multiple of I from first dual -> plane 0 PSD fails
        bad_rec = list(items_d[0])
        bad_rec[1] -= 10**9; bad_rec[2] -= 10**9; bad_rec[3] -= 10**9
        expect_fail(lambda: verify_dual_prune(lo_d, hi_d, [bad_rec] + items_d[1:]), "plane 0 PSD")
        # Inflate box drastically -> plane 2 robust PSD fails
        big_lo = (Fraction(0),) * 4
        big_hi = (Fraction(1),) * 4
        expect_fail(lambda: verify_dual_prune(big_lo, big_hi, items_d), "plane 2 robust PSD")

    elapsed = time.time() - t0
    print(f"PASS: Exact global rigidity on the complete Haagerup 4-torus [0,1]^4 verified in {elapsed:.2f}s!")
    print(f"  - Exact volume covered: {total_vol} (max depth {max_depth}).")
    print(f"  - Nodes: B={counts['B']}, S={counts['S']} (GL(4,Z) sym), H={counts['H']} (Theorem B ball r<=7/100), "
          f"D={counts['D']} (avg {counts['words']/max(1,counts['D']):.2f} words/leaf, {counts['words']} dual checks).")
    print(f"  - Unique cached exact cos/sin evaluations: {len(_TRIG_CACHE)}.")
    print(f"  - All negative controls rejected with exact expected reasons.")


if __name__ == "__main__":
    default_cert = os.path.join(os.path.dirname(os.path.abspath(__file__)), "cert_hadamard4.json.gz")
    verify_certificate(sys.argv[1] if len(sys.argv) > 1 else default_cert)
