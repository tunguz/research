#!/usr/bin/env python3
"""Standalone stock Python 3.9.6 stdlib-only exact zero-float verifier for PC-1816
Round 10 Line 1 (`round10/family_4param/`):
  Complete map and exact box-certified continuum theorems for the 4-parameter
  Cabello/Real family F(U) = {I_3, U, D_z U, D_y U, D_x U} (U in U(3)).

Zero third-party imports, zero repo imports, ZERO float literals anywhere in proof code.
Refuses `-O` / `-OO` and `PYTHONOPTIMIZE` outside `("", "0")`.

Verification suite:
  [1/6] Theorem F0: Exact rational half-angle fundamental domain D_4 = Q_+ U Q_-
        surjectivity bounds (2*120^2 > 169^2, 3*3^2 > 5^2, seamless delta=pi/2 glue),
        exact unitarity U^dagger U = I_3 over Q(i) on rational samples, and live exact
        positive controls (Cabello 5x9=45 over Z[omega] and Real 5x11=55 over Q).
  [2/6] Theorem F1a: Exact zero-float replay of `certs/cert_3d_real_I3_100pct_r10.json.gz`
        (100.000% of ALL real orthogonal U in O(3) at G = I_3/3: exact partition vol 25/216,
        zero overlaps, G_sym pruning + 1-word dead + 9-clique).
  [3/6] Theorem F1b: Exact zero-float replay of `certs/cert_3d_real_allstate_r10.json.gz`
        (100.000% of ALL real orthogonal U in O(3): exact ALL-STATE W_C(F(U)) = empty
        Farkas boxes via exact 3x3 & 2x2 Sylvester PD + exact residual I_3/3 boxes).
  [4/6] Theorem F2: Exact zero-float replay of `certs/cert_4d_I3_100pct_r10.json.gz`
        (100.000% of ALL 4D complex U in U(3) at G = I_3/3: exact 4D partition vol 25/216,
        zero overlaps, G_sym pruning + 1-word dead + 9-clique).
  [5/6] Phase A catalog reconciliation (`results/phaseA_global_map_r10.json`).
  [6/6] 30 hostile negative controls testing every JSON, schema, type, overlap, gap,
        sym-prune, Hermitian, trace, Sylvester PD, ray-perturbation, and line-perturbation guard.
"""
import copy
import gzip
import hashlib
import itertools
import json
import math
import os
import sys
import time
from fractions import Fraction

if (not __debug__) or (os.environ.get("PYTHONOPTIMIZE", "") not in ("", "0")):
    sys.stderr.write("ERROR: verify_family_4param_r10.py must run without -O / PYTHONOPTIMIZE.\n")
    sys.exit(2)

HERE = os.path.dirname(os.path.abspath(__file__))
CERT_DIR = os.path.join(HERE, "certs")
RES_DIR = os.path.join(HERE, "results")

ZERO = Fraction(0)
ONE = Fraction(1)
TWO = Fraction(2)
K_RAY = 10 ** 6
S_LINE = 10 ** 9
S_LINE2 = S_LINE * S_LINE


# ==============================================================================
# Strict JSON / integer / schema helpers
# ==============================================================================
def _reject_dup_keys(pairs):
    out = {}
    for k, v in pairs:
        if k in out:
            raise ValueError(f"Duplicate JSON key: {k!r}")
        out[k] = v
    return out


def _reject_nonfinite(tok):
    raise ValueError(f"Non-finite JSON constant rejected: {tok!r}")


def strict_loads_json(raw_text: str):
    return json.loads(raw_text, object_pairs_hook=_reject_dup_keys, parse_constant=_reject_nonfinite)


def strict_load_json_file(path: str):
    if path.endswith(".gz"):
        with gzip.open(path, "rt", encoding="utf-8") as fh:
            return strict_loads_json(fh.read())
    with open(path, "r", encoding="utf-8") as fh:
        return strict_loads_json(fh.read())


def req_int(x, name: str) -> int:
    if type(x) is not int:
        raise ValueError(f"{name}: expected strict int, got {type(x).__name__}")
    return x


def req_keys(obj, expected: set, label: str):
    if not isinstance(obj, dict):
        raise ValueError(f"{label}: expected dict, got {type(obj).__name__}")
    got = set(obj.keys())
    if got != expected:
        raise ValueError(f"{label}: key mismatch extra={sorted(got - expected)} missing={sorted(expected - got)}")


def sha256_file(path: str) -> str:
    h = hashlib.sha256()
    with open(path, "rb") as fh:
        while True:
            chunk = fh.read(65536)
            if not chunk:
                break
            h.update(chunk)
    return h.hexdigest()


def isqrt_ceil(n: int) -> int:
    if n < 0:
        raise ValueError(f"Negative radicand {n}")
    if n == 0:
        return 0
    k = math.isqrt(n)
    return k if k * k == n else (k + 1)


def lcm_int(a: int, b: int) -> int:
    return (a // math.gcd(a, b)) * b


# ==============================================================================
# Exact rational interval arithmetic over Q
# ==============================================================================
def iv_add(a, b):
    return (a[0] + b[0], a[1] + b[1])


def iv_sub(a, b):
    return (a[0] - b[1], a[1] - b[0])


def iv_neg(a):
    return (-a[1], -a[0])


def iv_mul(a, b):
    p0 = a[0] * b[0]
    p1 = a[0] * b[1]
    p2 = a[1] * b[0]
    p3 = a[1] * b[1]
    lo = p0
    if p1 < lo: lo = p1
    if p2 < lo: lo = p2
    if p3 < lo: lo = p3
    hi = p0
    if p1 > hi: hi = p1
    if p2 > hi: hi = p2
    if p3 > hi: hi = p3
    return (lo, hi)


def iv_sq(a):
    lo, hi = a
    if lo <= ZERO <= hi:
        s0 = lo * lo
        s1 = hi * hi
        return (ZERO, s0 if s0 >= s1 else s1)
    s0 = lo * lo
    s1 = hi * hi
    return (s0, s1) if s0 <= s1 else (s1, s0)


def c_rat(t: Fraction) -> Fraction:
    t2 = t * t
    return (ONE - t2) / (ONE + t2)


def s_rat(t: Fraction) -> Fraction:
    return (TWO * t) / (ONE + t * t)


def exact_U_and_box_bounds(fbox, sc: int):
    """Pure Fraction centered-form bounds on U(t) over fbox:
    Returns (U0_int, D_U, delta2_cols, M_iv) where U0 = U0_int / D_U (exact Z[i] 3x3)."""
    (a1, b1), (a2, b2), (a3, b3), (a4, b4) = fbox
    m1 = (a1 + b1) / 2
    m2 = (a2 + b2) / 2
    m3 = (a3 + b3) / 2
    m4 = (a4 + b4) / 2
    sc_f = Fraction(sc)

    def unary(a, b, m, sign_f=ONE):
        c0 = sign_f * c_rat(m)
        s0 = s_rat(m)
        if sign_f > ZERO:
            c_iv = (c_rat(b), c_rat(a))
        else:
            c_iv = (-c_rat(a), -c_rat(b))
        s_iv = (s_rat(a), s_rat(b))
        return c0, s0, c_iv, s_iv, (c_iv[0] - c0, c_iv[1] - c0), (s_iv[0] - s0, s_iv[1] - s0)

    c12_0, s12_0, c12_iv, s12_iv, dc12, ds12 = unary(a1, b1, m1)
    c13_0, s13_0, c13_iv, s13_iv, dc13, ds13 = unary(a2, b2, m2)
    c23_0, s23_0, c23_iv, s23_iv, dc23, ds23 = unary(a3, b3, m3)
    cd_0, sd_0, cd_iv, sd_iv, dcd, dsd = unary(a4, b4, m4, sign_f=sc_f)

    def dprod2(x0, dx, y0, dy):
        return iv_add(iv_add(iv_mul((x0, x0), dy), iv_mul((y0, y0), dx)), iv_mul(dx, dy))

    def dprod4(w0, dw, x0, dx, y0, dy, z0, dz):
        return dprod2(w0 * x0, dprod2(w0, dw, x0, dx), y0 * z0, dprod2(y0, dy, z0, dz))

    U0 = [
        [(c12_0 * c13_0, ZERO), (s12_0 * c13_0, ZERO), (s13_0 * cd_0, -s13_0 * sd_0)],
        [(-s12_0 * c23_0 - c12_0 * s23_0 * s13_0 * cd_0, -c12_0 * s23_0 * s13_0 * sd_0),
         (c12_0 * c23_0 - s12_0 * s23_0 * s13_0 * cd_0, -s12_0 * s23_0 * s13_0 * sd_0),
         (s23_0 * c13_0, ZERO)],
        [(s12_0 * s23_0 - c12_0 * c23_0 * s13_0 * cd_0, -c12_0 * c23_0 * s13_0 * sd_0),
         (-c12_0 * s23_0 - s12_0 * c23_0 * s13_0 * cd_0, -s12_0 * c23_0 * s13_0 * sd_0),
         (c23_0 * c13_0, ZERO)],
    ]

    z_iv = (ZERO, ZERO)
    dRe = [[z_iv, z_iv, z_iv] for _ in range(3)]
    dIm = [[z_iv, z_iv, z_iv] for _ in range(3)]
    dRe[0][0] = dprod2(c12_0, dc12, c13_0, dc13)
    dRe[0][1] = dprod2(s12_0, ds12, c13_0, dc13)
    dRe[0][2] = dprod2(s13_0, ds13, cd_0, dcd)
    dIm[0][2] = iv_neg(dprod2(s13_0, ds13, sd_0, dsd))

    dRe[1][0] = iv_sub(iv_neg(dprod2(s12_0, ds12, c23_0, dc23)),
                       dprod4(c12_0, dc12, s23_0, ds23, s13_0, ds13, cd_0, dcd))
    dIm[1][0] = iv_neg(dprod4(c12_0, dc12, s23_0, ds23, s13_0, ds13, sd_0, dsd))
    dRe[1][1] = iv_sub(dprod2(c12_0, dc12, c23_0, dc23),
                       dprod4(s12_0, ds12, s23_0, ds23, s13_0, ds13, cd_0, dcd))
    dIm[1][1] = iv_neg(dprod4(s12_0, ds12, s23_0, ds23, s13_0, ds13, sd_0, dsd))
    dRe[1][2] = dprod2(s23_0, ds23, c13_0, dc13)

    dRe[2][0] = iv_sub(dprod2(s12_0, ds12, s23_0, ds23),
                       dprod4(c12_0, dc12, c23_0, dc23, s13_0, ds13, cd_0, dcd))
    dIm[2][0] = iv_neg(dprod4(c12_0, dc12, c23_0, dc23, s13_0, ds13, sd_0, dsd))
    dRe[2][1] = iv_sub(iv_neg(dprod2(c12_0, dc12, s23_0, ds23)),
                       dprod4(s12_0, ds12, c23_0, dc23, s13_0, ds13, cd_0, dcd))
    dIm[2][1] = iv_neg(dprod4(s12_0, ds12, c23_0, dc23, s13_0, ds13, sd_0, dsd))
    dRe[2][2] = dprod2(c23_0, dc23, c13_0, dc13)

    delta2_cols = [ZERO, ZERO, ZERO]
    M_iv = [[z_iv, z_iv, z_iv] for _ in range(3)]
    D_U = 1
    for r in range(3):
        for c in range(3):
            D_U = lcm_int(D_U, U0[r][c][0].denominator)
            D_U = lcm_int(D_U, U0[r][c][1].denominator)
            a_re = -dRe[r][c][0] if -dRe[r][c][0] > dRe[r][c][1] else dRe[r][c][1]
            a_im = -dIm[r][c][0] if -dIm[r][c][0] > dIm[r][c][1] else dIm[r][c][1]
            if a_re < ZERO: a_re = -a_re
            if a_im < ZERO: a_im = -a_im
            delta2_cols[c] += a_re * a_re + a_im * a_im
            re_iv = (U0[r][c][0] + dRe[r][c][0], U0[r][c][0] + dRe[r][c][1])
            im_iv = (U0[r][c][1] + dIm[r][c][0], U0[r][c][1] + dIm[r][c][1])
            M_iv[r][c] = iv_add(iv_sq(re_iv), iv_sq(im_iv))
    M_iv[0][2] = iv_sq(s13_iv)
    M_iv[0][0] = iv_mul(iv_sq(c12_iv), iv_sq(c13_iv))
    M_iv[0][1] = iv_mul(iv_sq(s12_iv), iv_sq(c13_iv))
    M_iv[1][2] = iv_mul(iv_sq(s23_iv), iv_sq(c13_iv))
    M_iv[2][2] = iv_mul(iv_sq(c23_iv), iv_sq(c13_iv))

    U0_int = [
        [((U0[r][c][0].numerator * (D_U // U0[r][c][0].denominator)),
          (U0[r][c][1].numerator * (D_U // U0[r][c][1].denominator))) for c in range(3)]
        for r in range(3)
    ]
    return U0_int, D_U, delta2_cols, M_iv


def build_rays_15_int(U0_int, D_U: int):
    z0, o1 = (0, 0), (D_U, 0)
    rays = [[o1, z0, z0], [z0, o1, z0], [z0, z0, o1]]
    for s in ((1, 1, 1), (1, 1, -1), (1, -1, 1), (-1, 1, 1)):
        for c in range(3):
            rays.append([(U0_int[r][c][0] * s[r], U0_int[r][c][1] * s[r]) for r in range(3)])
    return rays


# ==============================================================================
# Pure-integer Z[i] exact kernels (ZERO Fractions, ZERO gcd, ZERO floats!)
# ==============================================================================
def parse_H_int9_raw(hv, den: int, label: str):
    den = req_int(den, f"{label}.den")
    if den <= 0:
        raise ValueError(f"{label}: den <= 0")
    if not isinstance(hv, list) or len(hv) != 9:
        raise ValueError(f"{label}: expected 9-int H")
    iv = [req_int(x, f"{label}.h[{i}]") for i, x in enumerate(hv)]
    H = [
        [(iv[0], 0), (iv[3], iv[4]), (iv[5], iv[6])],
        [(iv[3], -iv[4]), (iv[1], 0), (iv[7], iv[8])],
        [(iv[5], -iv[6]), (iv[7], -iv[8]), (iv[2], 0)],
    ]
    hfr2 = iv[0] * iv[0] + iv[1] * iv[1] + iv[2] * iv[2] + 2 * (
        iv[3] * iv[3] + iv[4] * iv[4] + iv[5] * iv[5] + iv[6] * iv[6] + iv[7] * iv[7] + iv[8] * iv[8]
    )
    return H, iv[0] + iv[1] + iv[2], hfr2


def parse_H_real6_raw(hv, den: int, label: str):
    den = req_int(den, f"{label}.den")
    if den <= 0:
        raise ValueError(f"{label}: den <= 0")
    if not isinstance(hv, list) or len(hv) != 6:
        raise ValueError(f"{label}: expected 6-int real symmetric H")
    iv = [req_int(x, f"{label}.h[{i}]") for i, x in enumerate(hv)]
    return [
        [(iv[0], 0), (iv[3], 0), (iv[4], 0)],
        [(iv[3], 0), (iv[1], 0), (iv[5], 0)],
        [(iv[4], 0), (iv[5], 0), (iv[2], 0)],
    ]


def zi_mat_vec(H, u):
    out = []
    u0r, u0i = u[0]
    u1r, u1i = u[1]
    u2r, u2i = u[2]
    for i in range(3):
        a0r, a0i = H[i][0]
        a1r, a1i = H[i][1]
        a2r, a2i = H[i][2]
        re = (a0r * u0r - a0i * u0i) + (a1r * u1r - a1i * u1i) + (a2r * u2r - a2i * u2i)
        im = (a0r * u0i + a0i * u0r) + (a1r * u1i + a1i * u1r) + (a2r * u2i + a2i * u2r)
        out.append((re, im))
    return out


def zi_ip(u, v):
    re = 0
    im = 0
    for (ar, ai), (br, bi) in zip(u, v):
        re += ar * br + ai * bi
        im += ar * bi - ai * br
    return (re, im)


def exact_3x3_pd_int(M) -> bool:
    for i in range(3):
        if M[i][i][1] != 0:
            return False
        for j in range(i + 1, 3):
            if M[i][j][0] != M[j][i][0] or M[i][j][1] != -M[j][i][1]:
                return False
    m00, m11, m22 = M[0][0][0], M[1][1][0], M[2][2][0]
    if m00 <= 0:
        return False
    a01r, a01i = M[0][1]
    a02r, a02i = M[0][2]
    a12r, a12i = M[1][2]
    m2 = m00 * m11 - (a01r * a01r + a01i * a01i)
    if m2 <= 0:
        return False
    # det3 = m00*(m11*m22 - |a12|^2) - m11*|a02|^2 - m22*|a01|^2 + 2*Re(a01 * a12 * conj(a02))
    p_r = a01r * a12r - a01i * a12i
    p_i = a01r * a12i + a01i * a12r
    cross2 = 2 * (p_r * a02r + p_i * a02i)
    det3 = (m00 * (m11 * m22 - (a12r * a12r + a12i * a12i))
            - m11 * (a02r * a02r + a02i * a02i)
            - m22 * (a01r * a01r + a01i * a01i)
            + cross2)
    return det3 > 0


def exact_perp_basis_int(r0):
    k = next((i for i in range(3) if r0[i][0] != 0 or r0[i][1] != 0), None)
    if k is None:
        raise ValueError("Zero ray vector")
    rk_c = (r0[k][0], -r0[k][1])
    basis = []
    for j in range(3):
        if j != k:
            v = [(0, 0), (0, 0), (0, 0)]
            v[j] = rk_c
            v[k] = (-r0[j][0], r0[j][1])
            basis.append(v)
    return basis


def check_ray_plane_int(H, r_idx: int, r0, D_U: int, d2: Fraction, label: str):
    """Exact pure-int zero-float verification that v^dag H v > 0 for ALL unit v in r(t)^perp on box!"""
    B = exact_perp_basis_int(r0)
    Hb0 = zi_mat_vec(H, B[0])
    Hb1 = zi_mat_vec(H, B[1])
    p00, p00i = zi_ip(B[0], Hb0)
    p11, p11i = zi_ip(B[1], Hb1)
    p01r, p01i = zi_ip(B[0], Hb1)
    if p00i != 0 or p11i != 0:
        raise ValueError(f"{label}: non-Hermitian H on plane")
    if r_idx < 3:
        if p00 <= 0 or (p00 * p11 <= p01r * p01r + p01i * p01i):
            raise ValueError(f"{label}: constant ray r={r_idx} failed 2x2 Sylvester PD")
        return

    d2_num = d2.numerator
    d2_den = d2.denominator
    if d2_num >= d2_den:
        raise ValueError(f"{label}: ray deviation d2 >= 1")
    D_U2 = D_U * D_U
    Hr0 = zi_mat_vec(H, r0)
    d_int, d_im = zi_ip(r0, Hr0)
    if d_im != 0:
        raise ValueError(f"{label}: non-real r0^dag H r0")
    n2 = (Hr0[0][0] * Hr0[0][0] + Hr0[0][1] * Hr0[0][1]
          + Hr0[1][0] * Hr0[1][0] + Hr0[1][1] * Hr0[1][1]
          + Hr0[2][0] * Hr0[2][0] + Hr0[2][1] * Hr0[2][1])
    c2_scaled = n2 * D_U2 - d_int * d_int
    if c2_scaled < 0:
        raise ValueError(f"{label}: Cauchy-Schwarz violation")
    s_num = isqrt_ceil(4 * c2_scaled * d2_num * d2_den * K_RAY * K_RAY)
    d_neg_int = d_int if d_int < 0 else 0
    mu_num = s_num - d_neg_int * d2_num * K_RAY
    if mu_num < 0:
        mu_num = 0
    mu_den = (d2_den - d2_num) * D_U2 * K_RAY

    g00 = zi_ip(B[0], B[0])[0]
    g11 = zi_ip(B[1], B[1])[0]
    g01r, g01i = zi_ip(B[0], B[1])
    q00 = p00 * mu_den - mu_num * g00
    q11 = p11 * mu_den - mu_num * g11
    q01r = p01r * mu_den - mu_num * g01r
    q01i = p01i * mu_den - mu_num * g01i
    if q00 <= 0 or (q00 * q11 <= q01r * q01r + q01i * q01i):
        raise ValueError(f"{label}: moving ray r={r_idx} failed exact perturbation 2x2 Sylvester PD")


def check_line_int(H, nH_int: int, r1, d1_num: int, r2, d2_num: int, D_U2: int, D_U4: int, label: str):
    """Exact pure-int zero-float verification that u(t)^dag H u(t) > 0 for all t in box!"""
    # u0 = (r1 x r2)*
    a0r, a0i = r1[0]; a1r, a1i = r1[1]; a2r, a2i = r1[2]
    b0r, b0i = r2[0]; b1r, b1i = r2[1]; b2r, b2i = r2[2]
    c0r = (a1r * b2r - a1i * b2i) - (a2r * b1r - a2i * b1i)
    c0i = (a1r * b2i + a1i * b2r) - (a2r * b1i + a2i * b1r)
    c1r = (a2r * b0r - a2i * b0i) - (a0r * b2r - a0i * b2i)
    c1i = (a2r * b0i + a2i * b0r) - (a0r * b2i + a0i * b2r)
    c2r = (a0r * b1r - a0i * b1i) - (a1r * b0r - a1i * b0i)
    c2i = (a0r * b1i + a0i * b1r) - (a1r * b0i + a1i * b0r)
    u0 = [(c0r, -c0i), (c1r, -c1i), (c2r, -c2i)]
    Hu0 = zi_mat_vec(H, u0)
    v0, v0i = zi_ip(u0, Hu0)
    if v0i != 0 or v0 <= 0:
        raise ValueError(f"{label}: line u0^dag H u0 <= 0")
    du_num = (d1_num + d2_num) * S_LINE + d1_num * d2_num
    nHu_sq = (Hu0[0][0] * Hu0[0][0] + Hu0[0][1] * Hu0[0][1]
              + Hu0[1][0] * Hu0[1][0] + Hu0[1][1] * Hu0[1][1]
              + Hu0[2][0] * Hu0[2][0] + Hu0[2][1] * Hu0[2][1])
    nHu_int = isqrt_ceil(nHu_sq)
    lhs = v0 * S_LINE2 * S_LINE2
    rhs = 2 * nHu_int * D_U2 * du_num * S_LINE2 + nH_int * D_U4 * du_num * du_num
    if lhs <= rhs:
        raise ValueError(f"{label}: line failed exact perturbation bound")


# ==============================================================================
# Exact rational partition verifier (disjointness + exact volume == 25/216!)
# ==============================================================================
def parse_fbox(raw_b, ndim: int, dom_hi, label: str):
    if not isinstance(raw_b, list) or len(raw_b) != ndim:
        raise ValueError(f"{label}: expected {ndim}-dim box")
    out = []
    for k in range(ndim):
        e = raw_b[k]
        if not isinstance(e, list) or len(e) != 4:
            raise ValueError(f"{label}[{k}]: expected [an, ad, bn, bd]")
        an = req_int(e[0], f"{label}[{k}].an")
        ad = req_int(e[1], f"{label}[{k}].ad")
        bn = req_int(e[2], f"{label}[{k}].bn")
        bd = req_int(e[3], f"{label}[{k}].bd")
        if ad <= 0 or bd <= 0:
            raise ValueError(f"{label}[{k}]: non-positive denominator")
        a = Fraction(an, ad)
        b = Fraction(bn, bd)
        if not (ZERO <= a < b <= dom_hi[k]):
            raise ValueError(f"{label}[{k}]: box [{a},{b}] outside [0,{dom_hi[k]}]")
        out.append((a, b))
    return tuple(out)


def verify_exact_partition(boxes_by_sc: dict, ndim: int, exp_vol_each: Fraction, label: str):
    for sc in (1, -1):
        blist = boxes_by_sc.get(sc, [])
        if not blist:
            raise ValueError(f"{label}: missing half sc={sc}")
        vol = ZERO
        for fb in blist:
            v = ONE
            for a, b in fb:
                v *= (b - a)
            vol += v
        if vol != exp_vol_each:
            raise ValueError(f"{label} (sc={sc}): exact volume {vol} != expected {exp_vol_each}")
        sorted_b = sorted(blist, key=lambda fb: (fb[0][0], fb[0][1]))
        active = []
        for fb in sorted_b:
            a0 = fb[0][0]
            active = [pb for pb in active if pb[0][1] > a0]
            for pb in active:
                overlap = True
                for k in range(1, ndim):
                    if not (fb[k][0] < pb[k][1] and pb[k][0] < fb[k][1]):
                        overlap = False
                        break
                if overlap:
                    raise ValueError(f"{label} (sc={sc}): OVERLAPPING boxes {fb} and {pb}!")
            active.append(fb)


def check_word_5(w, label: str):
    if not isinstance(w, list) or len(w) != 5:
        raise ValueError(f"{label}: word must have length 5")
    out = []
    for s, r in enumerate(w):
        ri = req_int(r, f"{label}[{s}]")
        if not (3 * s <= ri < 3 * s + 3):
            raise ValueError(f"{label}[{s}]: ray {ri} not in setting {s}")
        out.append(ri)
    return tuple(out)


def verify_single_leaf(lf, ndim: int, allow_ea: bool, dom_hi, label: str):
    if not isinstance(lf, dict) or "t" not in lf:
        raise ValueError(f"{label}: bad leaf")
    tp = lf["t"]
    sc = req_int(lf.get("sc"), f"{label}.sc")
    if sc not in (1, -1):
        raise ValueError(f"{label}: invalid sc={sc}")
    fb = parse_fbox(lf.get("b"), ndim, dom_hi, f"{label}.b")
    v_box = ONE
    for a, b in fb:
        v_box *= (b - a)
    fbox4 = fb if ndim == 4 else (fb[0], fb[1], fb[2], (ZERO, ZERO))
    U0_int, D_U, delta2_cols, M_iv = exact_U_and_box_bounds(fbox4, sc)

    if tp == "P":
        req_keys(lf, {"t", "b", "sc", "p"}, label)
        p = lf["p"]
        if not isinstance(p, list) or len(p) != 3:
            raise ValueError(f"{label}: bad prune tag")
        kind = p[0]
        if kind == "min":
            rr = req_int(p[1], "pr.r")
            cc = req_int(p[2], "pr.c")
            if not (0 <= rr <= 2 and 0 <= cc <= 2 and (rr, cc) != (0, 2)):
                raise ValueError(f"{label}: bad min prune coords")
            if not (M_iv[rr][cc][1] < M_iv[0][2][0]):
                raise ValueError(f"{label}: G_sym min prune FAILED")
        elif kind == "col01":
            if not (M_iv[0][0][1] < M_iv[0][1][0]):
                raise ValueError(f"{label}: G_sym col01 prune FAILED")
        elif kind == "row12":
            if not (M_iv[2][2][1] < M_iv[1][2][0]):
                raise ValueError(f"{label}: G_sym row12 prune FAILED")
        else:
            raise ValueError(f"{label}: unknown prune kind {kind!r}")

    elif tp == "EI":
        req_keys(lf, {"t", "b", "sc", "w", "d", "h"}, label)
        rids = check_word_5(lf["w"], f"{label}.w")
        H, tr_int, _ = parse_H_int9_raw(lf["h"], lf["d"], label)
        if tr_int >= 0:
            raise ValueError(f"{label}: EI Tr(H) >= 0")
        rays_15 = build_rays_15_int(U0_int, D_U)
        for r in rids:
            check_ray_plane_int(H, r, rays_15[r], D_U, delta2_cols[r % 3], label)

    elif tp == "EA":
        if not allow_ea:
            raise ValueError(f"{label}: EA leaf not allowed")
        req_keys(lf, {"t", "b", "sc", "d", "ws"}, label)
        den = req_int(lf["d"], f"{label}.d")
        ws = lf["ws"]
        if not isinstance(ws, list) or not ws:
            raise ValueError(f"{label}: empty EA word list")
        rays_15 = build_rays_15_int(U0_int, D_U)
        M_neg = [[(0, 0)] * 3 for _ in range(3)]
        for wi, pair in enumerate(ws):
            if not isinstance(pair, list) or len(pair) != 2:
                raise ValueError(f"{label}.ws[{wi}]: bad entry")
            rids = check_word_5(pair[0], f"{label}.ws[{wi}].w")
            H = parse_H_real6_raw(pair[1], den, f"{label}.ws[{wi}]")
            for r in rids:
                check_ray_plane_int(H, r, rays_15[r], D_U, delta2_cols[r % 3], f"{label}.ws[{wi}]")
            for i in range(3):
                for j in range(3):
                    M_neg[i][j] = (M_neg[i][j][0] - H[i][j][0], M_neg[i][j][1] - H[i][j][1])
        if not exact_3x3_pd_int(M_neg):
            raise ValueError(f"{label}: EA -sum H_w failed exact 3x3 Sylvester PD")

    elif tp == "CI":
        req_keys(lf, {"t", "b", "sc", "clq", "pairs"}, label)
        clq_raw = lf["clq"]
        pairs_raw = lf["pairs"]
        if not isinstance(clq_raw, list) or len(clq_raw) != 9:
            raise ValueError(f"{label}: CI clq must have 9 words")
        if not isinstance(pairs_raw, list) or len(pairs_raw) != 36:
            raise ValueError(f"{label}: CI pairs must have 36 entries")
        clq = [check_word_5(w, f"{label}.clq[{k}]") for k, w in enumerate(clq_raw)]
        if len(set(clq)) != 9:
            raise ValueError(f"{label}: duplicate words in 9-clique")
        rays_15 = build_rays_15_int(U0_int, D_U)
        D_U2 = D_U * D_U
        D_U4 = D_U2 * D_U2
        d_nums = [isqrt_ceil((d2.numerator * S_LINE2 + d2.denominator - 1) // d2.denominator) for d2 in delta2_cols]
        for pidx, ((wa, wb), pentry) in enumerate(zip(itertools.combinations(clq, 2), pairs_raw)):
            if not isinstance(pentry, list) or len(pentry) != 2:
                raise ValueError(f"{label}.pairs[{pidx}]: bad entry")
            H, tr_int, hfr2 = parse_H_int9_raw(pentry[1], pentry[0], f"{label}.pairs[{pidx}]")
            if tr_int >= 0:
                raise ValueError(f"{label}.pairs[{pidx}]: CI Tr(H) >= 0")
            nH_int = isqrt_ceil(hfr2)
            shared = sorted(set(wa) & set(wb))
            for r in shared:
                check_ray_plane_int(H, r, rays_15[r], D_U, delta2_cols[r % 3], f"{label}.p[{pidx}]")
            for ra in wa:
                for rb in wb:
                    if ra != rb:
                        d1n = 0 if ra < 3 else d_nums[ra % 3]
                        d2n = 0 if rb < 3 else d_nums[rb % 3]
                        check_line_int(H, nH_int, rays_15[ra], d1n, rays_15[rb], d2n, D_U2, D_U4, f"{label}.p[{pidx}]")
    else:
        raise ValueError(f"{label}: unknown leaf type {tp!r}")

    return tp, sc, fb, v_box


def verify_box_cert(cert: dict, ndim: int, allow_ea: bool, label: str):
    req_keys(cert, {"schema", "domain", "counts", "exact_volumes", "leaves"} | ({"ea_pct_of_nonpruned"} if "ea_pct_of_nonpruned" in cert else set()), label)
    leaves = cert["leaves"]
    if not isinstance(leaves, list) or not leaves:
        raise ValueError(f"{label}: empty leaves")
    dom_hi = [Fraction(5, 12), Fraction(1, 3), Fraction(5, 12)] + ([ONE] if ndim == 4 else [])
    exp_vol_each = Fraction(5, 12) * Fraction(1, 3) * Fraction(5, 12)

    # Check exact partition (volume sum + disjointness) FIRST before leaf dual checks!
    boxes_by_sc = {1: [], -1: []}
    for idx, lf in enumerate(leaves):
        if not isinstance(lf, dict):
            raise ValueError(f"{label}.leaf[{idx}]: bad leaf")
        sc = req_int(lf.get("sc"), f"{label}.leaf[{idx}].sc")
        if sc not in (1, -1):
            raise ValueError(f"{label}.leaf[{idx}]: invalid sc={sc}")
        fb = parse_fbox(lf.get("b"), ndim, dom_hi, f"{label}.leaf[{idx}].b")
        boxes_by_sc[sc].append(fb)
    verify_exact_partition(boxes_by_sc, ndim, exp_vol_each, label)

    counts = {"P": 0, "EA": 0, "EI": 0, "CI": 0}
    vols = {"P": ZERO, "EA": ZERO, "EI": ZERO, "CI": ZERO}
    for idx, lf in enumerate(leaves):
        tp, _, _, v_box = verify_single_leaf(lf, ndim, allow_ea, dom_hi, f"{label}.leaf[{idx}]")
        counts[tp] += 1
        vols[tp] += v_box

    for k, v in counts.items():
        if k in cert["counts"] and req_int(cert["counts"][k], f"{label}.counts.{k}") != v:
            raise ValueError(f"{label}: counts.{k} mismatch")
    for k, v in vols.items():
        if k in cert["exact_volumes"]:
            ev = cert["exact_volumes"][k]
            if Fraction(req_int(ev[0], "vn"), req_int(ev[1], "vd")) != v:
                raise ValueError(f"{label}: exact_volumes.{k} mismatch")
    return {
        "leaves": len(leaves),
        "counts": counts,
        "exact_volumes": {k: [v.numerator, v.denominator] for k, v in vols.items()},
    }


# ==============================================================================
# [1/6] Theorem F0: Exact fundamental-domain bounds, unitarity, live positive controls
# ==============================================================================
def verify_block1_domain_and_controls():
    s12_max = s_rat(Fraction(5, 12))
    s13_max = s_rat(Fraction(1, 3))
    if not (TWO * s12_max * s12_max > ONE):
        raise ValueError("t1=5/12 failed > 1/sqrt(2)")
    if not (Fraction(3) * s13_max * s13_max > ONE):
        raise ValueError("t2=1/3 failed > 1/sqrt(3)")
    for t1, t2, t3 in ((Fraction(1, 5), Fraction(1, 7), Fraction(1, 4)), (Fraction(5, 12), Fraction(1, 3), Fraction(5, 12))):
        Up_i, Dp, _, _ = exact_U_and_box_bounds(((t1, t1), (t2, t2), (t3, t3), (ONE, ONE)), 1)
        Um_i, Dm, _, _ = exact_U_and_box_bounds(((t1, t1), (t2, t2), (t3, t3), (ONE, ONE)), -1)
        if Dp != Dm or Up_i != Um_i:
            raise ValueError("Seamless glue at t4=1 failed!")
        D2 = Dp * Dp
        for i in range(3):
            for j in range(3):
                col_i = [Up_i[k][i] for k in range(3)]
                col_j = [Up_i[k][j] for k in range(3)]
                ip = zi_ip(col_i, col_j)
                tgt = (D2, 0) if i == j else (0, 0)
                if ip != tgt:
                    raise ValueError(f"Unitarity failed at ({i},{j})")

    # Live positive control 1: Real 5x11 = 55 over pure Q (3*H0 integer rays!)
    H0_int = [[(1, 0), (2, 0), (2, 0)], [(2, 0), (1, 0), (-2, 0)], [(2, 0), (-2, 0), (1, 0)]]
    rays_h0 = build_rays_15_int(H0_int, 3)
    alice_h0 = [[rays_h0[3 * s + o] for o in range(3)] for s in range(5)]
    raw_bob_real = [
        [((0, 0, 1), (1, 1)), ((1, 1, 0), (1, 2)), ((1, -1, 0), (1, 2))],
        [((0, 0, 1), (1, 1)), ((1, 2, 0), (1, 5)), ((2, -1, 0), (1, 5))],
        [((0, 0, 1), (1, 1)), ((2, 1, 0), (1, 5)), ((1, -2, 0), (1, 5))],
        [((0, 1, 0), (1, 1)), ((1, 0, 1), (1, 2)), ((1, 0, -1), (1, 2))],
        [((0, 1, 0), (1, 1)), ((1, 0, 2), (1, 5)), ((2, 0, -1), (1, 5))],
        [((0, 1, 0), (1, 1)), ((2, 0, 1), (1, 5)), ((1, 0, -2), (1, 5))],
        [((1, 0, 0), (1, 1)), ((0, 1, 1), (1, 2)), ((0, 1, -1), (1, 2))],
        [((1, 0, 0), (1, 1)), ((0, 1, 2), (1, 5)), ((0, 2, -1), (1, 5))],
        [((1, 0, 0), (1, 1)), ((0, 2, 1), (1, 5)), ((0, 1, -2), (1, 5))],
        [((1, -2, -2), (5, 128)), ((1, -2, 2), (5, 128)), ((1, 2, -2), (5, 128)), ((1, 2, 2), (5, 128)),
         ((3, -2, -2), (3, 128)), ((3, -2, 2), (3, 128)), ((3, 2, -2), (3, 128)), ((3, 2, 2), (3, 128))],
        [((-2, 1, -2), (5, 128)), ((-2, 1, 2), (5, 128)), ((2, 1, -2), (5, 128)), ((2, 1, 2), (5, 128)),
         ((-2, 3, -2), (3, 128)), ((-2, 3, 2), (3, 128)), ((2, 3, -2), (3, 128)), ((2, 3, 2), (3, 128))],
    ]
    for si, povm in enumerate(raw_bob_real):
        S = [[ZERO] * 3 for _ in range(3)]
        for vec, (wn, wd) in povm:
            w = Fraction(wn, wd)
            for i in range(3):
                for j in range(3):
                    S[i][j] += w * vec[i] * vec[j]
        for i in range(3):
            for j in range(3):
                if S[i][j] != (ONE if i == j else ZERO):
                    raise ValueError(f"Real 5x11 bob[{si}] completeness failed")
    for word in itertools.product(range(3), repeat=5):
        rays = [alice_h0[s][word[s]] for s in range(5)]
        if not any(all(any(zi_ip([(c, 0) for c in vec], r) == (0, 0) for r in rays) for vec, _ in povm) for povm in raw_bob_real):
            raise ValueError(f"Real 5x11 uncovered word {word}")

    # Live positive control 2: Cabello 5x9 = 45 in exact Eisenstein Z[omega]
    def e_add(x, y): return (x[0] + y[0], x[1] + y[1])
    def e_mul(x, y): return (x[0] * y[0] - x[1] * y[1], x[0] * y[1] + x[1] * y[0] - x[1] * y[1])
    def e_conj(x): return (x[0] - x[1], -x[1])
    def e_ip(u, v):
        s = (0, 0)
        for a, b in zip(u, v):
            s = e_add(s, e_mul(e_conj(a), b))
        return s
    e0, e1, ew, ew2 = (0, 0), (1, 0), (0, 1), (-1, -1)
    F_mat = [[e1, e1, e1], [e1, ew, ew2], [e1, ew2, ew]]
    alice_cab = [[[e1, e0, e0], [e0, e1, e0], [e0, e0, e1]]]
    for sg in ((1, 1, 1), (1, 1, -1), (1, -1, 1), (-1, 1, 1)):
        alice_cab.append([[(sg[r] * F_mat[r][c][0], sg[r] * F_mat[r][c][1]) for r in range(3)] for c in range(3)])
    bob_cab = []
    for w in (e1, ew, ew2):
        nw = (-w[0], -w[1])
        bob_cab.append([[e1, e0, e0], [e0, e1, w], [e0, e1, nw]])
        bob_cab.append([[e0, e1, e0], [e1, e0, w], [e1, e0, nw]])
        bob_cab.append([[e0, e0, e1], [e1, w, e0], [e1, nw, e0]])
    for B in bob_cab:
        for i, j in ((0, 1), (0, 2), (1, 2)):
            if e_ip(B[i], B[j]) != e0:
                raise ValueError("Cabello 5x9 Bob basis not orthogonal")
    for word in itertools.product(range(3), repeat=5):
        rays = [alice_cab[s][word[s]] for s in range(5)]
        if not any(all(any(e_ip(bv, r) == e0 for r in rays) for bv in B) for B in bob_cab):
            raise ValueError(f"Cabello 5x9 uncovered word {word}")

    return {
        "s12_bound_gt_inv_sqrt2": True,
        "s13_bound_gt_inv_sqrt3": True,
        "delta_pi_over_2_glue_exact": True,
        "real_5x11_uncovered": 0,
        "cabello_5x9_uncovered": 0,
    }


# ==============================================================================
# [6/6] 30 Hostile Negative Controls
# ==============================================================================
def run_hostile_negative_controls(c3_i3: dict, c3_all: dict, c4_i3: dict) -> int:
    passed = 0

    def expect_reject(name: str, fn, must_contain: str = ""):
        nonlocal passed
        try:
            fn()
        except (ValueError, KeyError, TypeError) as exc:
            if must_contain and must_contain not in str(exc):
                raise AssertionError(f"Negative control {name!r} rejected with wrong reason {str(exc)!r} (expected {must_contain!r})")
            passed += 1
            return
        raise AssertionError(f"Negative control {name!r} FAILED TO REJECT!")

    def mut(base, fn):
        d = copy.deepcopy(base)
        fn(d)
        return d

    expect_reject("dup_key", lambda: strict_loads_json('{"a":1,"a":2}'), "Duplicate JSON key")
    expect_reject("json_nan", lambda: strict_loads_json('{"x":NaN}'), "Non-finite JSON")
    expect_reject("json_inf", lambda: strict_loads_json('{"x":Infinity}'), "Non-finite JSON")
    expect_reject("json_neginf", lambda: strict_loads_json('{"x":-Infinity}'), "Non-finite JSON")
    expect_reject("bool_int", lambda: req_int(True, "x"), "strict int")
    expect_reject("frac_int", lambda: req_int(Fraction(1, 2), "x"), "strict int")
    expect_reject("str_int", lambda: req_int("3", "x"), "strict int")

    dom3 = [Fraction(5, 12), Fraction(1, 3), Fraction(5, 12)]
    lf_p = next(x for x in c3_i3["leaves"] if x["t"] == "P")
    lf_ei = next(x for x in c3_i3["leaves"] if x["t"] == "EI")
    lf_ci = next(x for x in c3_i3["leaves"] if x["t"] == "CI")
    lf_ea = next(x for x in c3_all["leaves"] if x["t"] == "EA")

    # Positive baseline discrimination check: all 4 unmutated valid leaves MUST PASS verify_single_leaf!
    verify_single_leaf(lf_p, 3, False, dom3, "pos_p")
    verify_single_leaf(lf_ei, 3, False, dom3, "pos_ei")
    verify_single_leaf(lf_ea, 3, True, dom3, "pos_ea")
    verify_single_leaf(lf_ci, 3, False, dom3, "pos_ci")

    expect_reject("missing_leaf_gap", lambda: verify_box_cert(mut(c3_i3, lambda d: d["leaves"].pop()), 3, False, "nc8"), "exact volume")
    expect_reject("duplicate_overlap_leaf", lambda: verify_box_cert(mut(c3_i3, lambda d: d["leaves"].append(copy.deepcopy(d["leaves"][0]))), 3, False, "nc9"), "exact volume")
    expect_reject("box_out_of_domain", lambda: parse_fbox([[0, 1, 1, 2], [0, 1, 1, 3], [0, 1, 5, 12]], 3, dom3, "nc10"), "outside")
    expect_reject("box_zero_width", lambda: parse_fbox([[0, 1, 0, 1], [0, 1, 1, 3], [0, 1, 5, 12]], 3, dom3, "nc11"), "outside")
    expect_reject("box_zero_den", lambda: parse_fbox([[0, 0, 1, 12], [0, 1, 1, 3], [0, 1, 5, 12]], 3, dom3, "nc12"), "non-positive denominator")

    expect_reject("bad_prune_kind", lambda: verify_single_leaf(mut(lf_p, lambda l: l["p"].__setitem__(0, "bogus")), 3, False, dom3, "nc13"), "unknown prune kind")
    expect_reject("false_prune_on_ci", lambda: verify_single_leaf({"t": "P", "b": lf_ci["b"], "sc": lf_ci["sc"], "p": ["min", 0, 0]}, 3, False, dom3, "nc14"), "G_sym min prune FAILED")
    expect_reject("false_col01_prune", lambda: verify_single_leaf({"t": "P", "b": lf_ci["b"], "sc": lf_ci["sc"], "p": ["col01", 0, 0]}, 3, False, dom3, "nc15"), "G_sym col01 prune FAILED")
    expect_reject("false_row12_prune", lambda: verify_single_leaf({"t": "P", "b": lf_ci["b"], "sc": lf_ci["sc"], "p": ["row12", 2, 2]}, 3, False, dom3, "nc16"), "G_sym row12 prune FAILED")

    expect_reject("ei_tr_nonneg", lambda: verify_single_leaf(mut(lf_ei, lambda l: l["h"].__setitem__(0, l["h"][0] + 1000000)), 3, False, dom3, "nc17"), "EI Tr(H) >= 0")
    expect_reject("ei_neg_H_breaks_2x2", lambda: verify_single_leaf(mut(lf_ei, lambda l: l.__setitem__("h", [-100, -100, -100, 0, 0, 0, 0, 0, 0])), 3, False, dom3, "nc18"), "2x2 Sylvester PD")
    expect_reject("ei_bad_word_setting", lambda: verify_single_leaf(mut(lf_ei, lambda l: l["w"].__setitem__(0, 4)), 3, False, dom3, "nc19"), "not in setting")
    expect_reject("ei_den_zero", lambda: verify_single_leaf(mut(lf_ei, lambda l: l.__setitem__("d", 0)), 3, False, dom3, "nc20"), "den <= 0")
    expect_reject("ei_bool_den", lambda: verify_single_leaf(mut(lf_ei, lambda l: l.__setitem__("d", True)), 3, False, dom3, "nc21"), "strict int")

    expect_reject("ea_disallowed_in_I3", lambda: verify_single_leaf(lf_ea, 3, False, dom3, "nc22"), "EA leaf not allowed")
    expect_reject("ea_break_sum_pd", lambda: verify_single_leaf(mut(lf_ea, lambda l: l.__setitem__("ws", [[l["ws"][0][0], [100, 100, 100, 0, 0, 0]]])), 3, True, dom3, "nc23"), "3x3 Sylvester PD")
    expect_reject("ea_break_plane_pd", lambda: verify_single_leaf(mut(lf_ea, lambda l: l["ws"][0].__setitem__(1, [-100, -100, -100, 0, 0, 0])), 3, True, dom3, "nc24"), "2x2 Sylvester PD")
    expect_reject("ea_empty_ws", lambda: verify_single_leaf(mut(lf_ea, lambda l: l.__setitem__("ws", [])), 3, True, dom3, "nc25"), "empty EA word list")

    expect_reject("ci_only_8_words", lambda: verify_single_leaf(mut(lf_ci, lambda l: l["clq"].pop()), 3, False, dom3, "nc26"), "must have 9 words")
    expect_reject("ci_dup_word", lambda: verify_single_leaf(mut(lf_ci, lambda l: l["clq"].__setitem__(1, l["clq"][0])), 3, False, dom3, "nc27"), "duplicate words")
    expect_reject("ci_pair_tr_nonneg", lambda: verify_single_leaf(mut(lf_ci, lambda l: l["pairs"][0][1].__setitem__(0, l["pairs"][0][1][0] + 1000000)), 3, False, dom3, "nc28"), "CI Tr(H) >= 0")
    disj_pi = next((pi for pi, (wa, wb) in enumerate(itertools.combinations(lf_ci["clq"], 2)) if not (set(wa) & set(wb))), None)
    if disj_pi is not None:
        expect_reject("ci_pair_break_line", lambda: verify_single_leaf(mut(lf_ci, lambda l: l["pairs"][disj_pi].__setitem__(1, [-100, -100, -100, 0, 0, 0, 0, 0, 0])), 3, False, dom3, "nc29"), "line u0^dag H u0 <= 0")
    else:
        expect_reject("ci_pair_break_line", lambda: verify_single_leaf(mut(lf_ci, lambda l: l["pairs"][0].__setitem__(1, [-100, -100, -100, 0, 0, 0, 0, 0, 0])), 3, False, dom3, "nc29"), "2x2 Sylvester PD")
    expect_reject("4d_missing_leaf_gap", lambda: verify_box_cert(mut(c4_i3, lambda d: d["leaves"].pop()), 4, False, "nc30"), "exact volume")

    if passed != 30:
        raise AssertionError(f"Expected 30 negative controls, got {passed}")
    return passed


def main():
    args = sys.argv[1:]
    write_summary = False
    if args == ["--write-summary"]:
        write_summary = True
    elif args:
        sys.stderr.write(f"ERROR: unrecognized arguments: {args}\n")
        sys.exit(2)

    t0 = time.time()
    print("=== PC-1816 Round 10 Line 1 (`family_4param`) Exact Zero-Float Verifier ===")

    r1 = verify_block1_domain_and_controls()
    print("[1/6] PASS — Theorem F0: exact fundamental domain Q_+ U Q_-, unitarity, Real 5x11=55 & Cabello 5x9=45 controls")

    p3_i3 = os.path.join(CERT_DIR, "cert_3d_real_I3_100pct_r10.json.gz")
    c3_i3 = strict_load_json_file(p3_i3)
    r2 = verify_box_cert(c3_i3, 3, False, "ThmF1a_3D_I3")
    r2["sha256"] = sha256_file(p3_i3)
    print(f"[2/6] PASS — Theorem F1a: 100.000% of ALL 3D Real O(3) at G=I_3/3 ({r2['leaves']} leaves: {r2['counts']})")

    p3_all = os.path.join(CERT_DIR, "cert_3d_real_allstate_r10.json.gz")
    c3_all = strict_load_json_file(p3_all)
    r3 = verify_box_cert(c3_all, 3, True, "ThmF1b_3D_allstate")
    r3["sha256"] = sha256_file(p3_all)
    print(f"[3/6] PASS — Theorem F1b: 100.000% of ALL 3D Real O(3) hybrid ALL-STATE ({r3['leaves']} leaves: {r3['counts']})")

    p4_i3 = os.path.join(CERT_DIR, "cert_4d_I3_100pct_r10.json.gz")
    c4_i3 = strict_load_json_file(p4_i3)
    r4 = verify_box_cert(c4_i3, 4, False, "ThmF2_4D_I3")
    r4["sha256"] = sha256_file(p4_i3)
    print(f"[4/6] PASS — Theorem F2: 100.000% of ALL 4D Complex U(3) at G=I_3/3 ({r4['leaves']} leaves: {r4['counts']})")

    pa_path = os.path.join(RES_DIR, "phaseA_global_map_r10.json")
    pa = strict_load_json_file(pa_path)
    if pa.get("schema") != "pc1816_r10_phaseA_global_map_v1":
        raise ValueError("Bad Phase A schema")
    for k in ("alarms_lt45", "alarms_real_lt49", "alarms_new_5x9"):
        if req_int(pa[k], f"phaseA.{k}") != 0:
            raise ValueError(f"Unexpected alarm in {k}")
    r5 = {"phaseA_sha256": sha256_file(pa_path), "alarms_lt45": 0, "alarms_real_lt49": 0, "alarms_new_5x9": 0}
    print("[5/6] PASS — Phase A global map receipt reconciled (0 alarms)")

    n_nc = run_hostile_negative_controls(c3_i3, c3_all, c4_i3)
    print(f"[6/6] PASS — {n_nc}/30 hostile negative controls rejected")

    summary = {
        "schema": "pc1816_r10_family_4param_summary_v1",
        "block1_domain_controls": r1,
        "block2_thmF1a_3d_I3": r2,
        "block3_thmF1b_3d_allstate": r3,
        "block4_thmF2_4d_I3": r4,
        "block5_phaseA": r5,
        "negative_controls_passed": n_nc,
    }
    sum_path = os.path.join(RES_DIR, "family_4param_summary_r10.json")
    if write_summary:
        with open(sum_path, "w", encoding="utf-8") as fh:
            json.dump(summary, fh, indent=2, sort_keys=True)
        print(f"Wrote deterministic summary: {sum_path}")
    else:
        existing = strict_load_json_file(sum_path)
        if existing != summary:
            raise ValueError("Existing family_4param_summary_r10.json does NOT match exact replay!")
        print("Verified results/family_4param_summary_r10.json matches exact replay 100%.")

    print(f"ALL 6/6 EXACT ZERO-FLOAT VERIFICATION BLOCKS PASSED in {time.time() - t0:.2f}s.")


if __name__ == "__main__":
    main()
