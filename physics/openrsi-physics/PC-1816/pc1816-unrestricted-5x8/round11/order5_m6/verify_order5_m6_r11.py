#!/usr/bin/env python3
"""Standalone zero-float exact verifier for Round 11 Line 3 (round11/order5_m6/).

Strict Python 3.9.6 stdlib only, zero shared/repo imports, zero float literals,
zero float() calls, refuses -O / PYTHONOPTIMIZE=1 / extra CLI args.

Verifies:
  [1/5] Pure-integer algebraic enclosures (sqrt(3), sqrt(5), zeta_5^k, omega^k),
        exact G_24 fundamental domains for H_5_0 and H_5_1 (exact vol 25/216;
        25/432 per sign sc in {+1,-1}), and exact 8-variable Z-polynomial identity
        for Thm S2 (I_3/3 in W_C(H_5_0(U)) => U ~ F_3; no real O(3) solution).
  [2/5] Cert 1 (H_5_0(F_3)) & Cert 2 (H_5_1(F_3)): exact ALL-STATE Q25 C_5-symmetric
        triple+quad Farkas certs proving min_POVM(G) >= 8 OVER ALL STATES G in W_C and all
        arbitrary finite complex Bob POVMs, BOTH at exact U = F_3 AND on explicit 4D open
        neighborhood boxes (rho = 1/100000) containing F_3!
        (Combined with Thm S2 in [1/5], closes 100.000% of ALL 4D complex U(3) for H_5_0 at I_3/3!)
  [3/5] Cert 3 (H_5_0(U_{Qi,2021})): exact Z[i] unitarity, exact I_3/3 not in W_C,
        and exact 12-clique (66/66 pairs) at non-maximal state G_0 = diag(3/10, 3/10, 4/10).
  [4/5] Cert 4 (H_5_0 3D real O(3)): exact 3D box disjointness + exact vol 25/216
        (25/432 per sign sc in {+1,-1}) + 100.000% global O(3) closure with 0 CI leaves
        (P + EA all-state W_C=empty + EI I_3/3 not in W_C; exact rational vol fractions).
  [5/5] Decimal reconciliation of Phase A scan (1,658 configs + 6 NM opts, 0 alarms)
        & summary JSON + 38 non-vacuous hostile negative controls with positive baselines.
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
from decimal import Decimal
from fractions import Fraction

if (not __debug__) or os.environ.get("PYTHONOPTIMIZE"):
    raise SystemExit("FATAL: Refusing optimized mode (-O or PYTHONOPTIMIZE set)")
if len(sys.argv) != 1:
    raise SystemExit("FATAL: Unexpected CLI arguments (expected zero arguments)")

HERE = os.path.dirname(os.path.abspath(__file__))
CERTS_DIR = os.path.join(HERE, "certs")
RESULTS_DIR = os.path.join(HERE, "results")

H50_ELEMS = ((0, 0, 0), (0, 0, 1), (0, 0, 2), (0, 0, 3), (0, 0, 4))
H51_ELEMS = ((0, 0, 0), (0, 1, 2), (0, 2, 4), (0, 3, 1), (0, 4, 3))

D_ALG = 10 ** 12


# ==============================================================================
# Strict JSON & integer validation helpers (zero floats in exact certificates!)
# ==============================================================================
def _reject_dup_keys(pairs):
    out = {}
    for k, v in pairs:
        if k in out:
            raise ValueError("Duplicate JSON key: " + str(k))
        out[k] = v
    return out


def _reject_bad_const(val):
    raise ValueError("Forbidden JSON constant: " + str(val))


def _reject_float(s):
    raise ValueError("Forbidden float literal in exact JSON: " + str(s))


def load_exact_json_gz(path):
    with gzip.open(path, "rt", encoding="utf-8") as f:
        return json.loads(
            f.read(),
            object_pairs_hook=_reject_dup_keys,
            parse_constant=_reject_bad_const,
            parse_float=_reject_float,
        )


def load_decimal_json(path):
    with open(path, "r", encoding="utf-8") as f:
        return json.loads(
            f.read(),
            object_pairs_hook=_reject_dup_keys,
            parse_constant=_reject_bad_const,
            parse_float=Decimal,
        )


def req_int(x, label="int"):
    if type(x) is not int:
        raise ValueError("Expected strict int for " + label + ", got " + type(x).__name__)
    return x


def req_word6(w, label="word"):
    if type(w) is not list or len(w) != 6:
        raise ValueError("Invalid 6-letter word for " + label)
    out = []
    for x in w:
        xi = req_int(x, label)
        if xi < 0 or xi > 2:
            raise ValueError("Word outcome out of {0,1,2} in " + label)
        out.append(xi)
    return tuple(out)


def req_herm9(p, label="H"):
    if type(p) is not list or len(p) != 9:
        raise ValueError("Invalid packed 3x3 Hermitian (expected 9 ints) for " + label)
    return [req_int(x, label) for x in p]


def sha256_file(path):
    h = hashlib.sha256()
    with open(path, "rb") as f:
        while True:
            chunk = f.read(65536)
            if not chunk:
                break
            h.update(chunk)
    return h.hexdigest()


# ==============================================================================
# Pure-integer rational interval & algebraic enclosures (ZERO floats!)
# ==============================================================================
def isqrt_floor(n):
    return math.isqrt(n)


def isqrt_ceil(n):
    if n <= 0:
        return 0
    r = math.isqrt(n)
    return r if r * r == n else r + 1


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
    return (min(p0, p1, p2, p3), max(p0, p1, p2, p3))


def civ_sub(a, b):
    return (iv_sub(a[0], b[0]), iv_sub(a[1], b[1]))


def civ_mul(a, b):
    re = iv_sub(iv_mul(a[0], b[0]), iv_mul(a[1], b[1]))
    im = iv_add(iv_mul(a[0], b[1]), iv_mul(a[1], b[0]))
    return (re, im)


def build_and_verify_alg_enclosures():
    D = D_ALG
    s5_lo = isqrt_floor(5 * D * D)
    s5_hi = s5_lo + 1
    if not (s5_lo * s5_lo < 5 * D * D < s5_hi * s5_hi):
        raise ValueError("Algebraic enclosure failed for sqrt(5)")

    c1_lo = (s5_lo - D) // 4
    c1_hi = (s5_hi - D + 3) // 4
    if not (4 * c1_lo <= s5_lo - D and 4 * c1_hi >= s5_hi - D):
        raise ValueError("Algebraic enclosure failed for cos(2pi/5)")

    s1_lo = isqrt_floor((5 * D * D + D * s5_lo) // 8)
    s1_hi = isqrt_ceil((5 * D * D + D * s5_hi + 7) // 8)
    if not (8 * s1_lo * s1_lo <= 5 * D * D + D * s5_lo and 8 * s1_hi * s1_hi >= 5 * D * D + D * s5_hi):
        raise ValueError("Algebraic enclosure failed for sin(2pi/5)")

    c2_lo = -((s5_hi + D + 3) // 4)
    c2_hi = -((s5_lo + D) // 4)
    if not (4 * c2_lo <= -(s5_hi + D) and 4 * c2_hi >= -(s5_lo + D)):
        raise ValueError("Algebraic enclosure failed for cos(4pi/5)")

    s2_lo = isqrt_floor((5 * D * D - D * s5_hi) // 8)
    s2_hi = isqrt_ceil((5 * D * D - D * s5_lo + 7) // 8)
    if not (8 * s2_lo * s2_lo <= 5 * D * D - D * s5_hi and 8 * s2_hi * s2_hi >= 5 * D * D - D * s5_lo):
        raise ValueError("Algebraic enclosure failed for sin(4pi/5)")

    s3_lo = isqrt_floor(3 * D * D)
    s3_hi = s3_lo + 1
    if not (s3_lo * s3_lo < 3 * D * D < s3_hi * s3_hi):
        raise ValueError("Algebraic enclosure failed for sqrt(3)")

    # Cross-check exact unit-circle & 5th-root algebraic identities inside intervals!
    def q(lo, hi):
        return (Fraction(lo, D), Fraction(hi, D))

    one = (Fraction(1), Fraction(1))
    zero = (Fraction(0), Fraction(0))
    z5 = [
        (one, zero),
        (q(c1_lo, c1_hi), q(s1_lo, s1_hi)),
        (q(c2_lo, c2_hi), q(s2_lo, s2_hi)),
        (q(c2_lo, c2_hi), q(-s2_hi, -s2_lo)),
        (q(c1_lo, c1_hi), q(-s1_hi, -s1_lo)),
    ]
    # Check sum_{k=0}^4 z5^k contains 0 and |z5^k|^2 contains 1!
    s_re = zero
    s_im = zero
    for k in range(5):
        s_re = iv_add(s_re, z5[k][0])
        s_im = iv_add(s_im, z5[k][1])
        n2 = iv_add(iv_mul(z5[k][0], z5[k][0]), iv_mul(z5[k][1], z5[k][1]))
        if not (n2[0] <= 1 <= n2[1]):
            raise ValueError("z5^k norm enclosure does not contain 1")
    if not (s_re[0] <= 0 <= s_re[1] and s_im[0] <= 0 <= s_im[1]):
        raise ValueError("sum z5^k enclosure does not contain 0")

    w_re = (Fraction(-1, 2), Fraction(-1, 2))
    w_im = (Fraction(s3_lo, 2 * D), Fraction(s3_hi, 2 * D))
    w3 = [
        (one, zero),
        (w_re, w_im),
        (w_re, iv_neg(w_im)),
    ]
    inv_s3 = (Fraction(D, s3_hi), Fraction(D, s3_lo))
    if not (inv_s3[0] * inv_s3[0] < Fraction(1, 3) < inv_s3[1] * inv_s3[1]):
        raise ValueError("1/sqrt(3) enclosure failed")

    return {"z5": z5, "w3": w3, "inv_s3": inv_s3}


ALG = build_and_verify_alg_enclosures()


# ==============================================================================
# Exact half-angle parameterization & perturbed-cone Z[i] verification kernel
# ==============================================================================
def iv_cs_half(lo, hi):
    if lo < 0 or hi > 1 or lo > hi:
        raise ValueError("Half-angle interval out of [0, 1]")
    c_iv = (Fraction(1 - hi * hi, 1 + hi * hi), Fraction(1 - lo * lo, 1 + lo * lo))
    s_iv = (Fraction(2 * lo, 1 + lo * lo), Fraction(2 * hi, 1 + hi * hi))
    return c_iv, s_iv


def u_box_intervals(fam, t1_iv, t2_iv, t3_iv, t4_iv, sc):
    if fam not in ("H_5_0", "H_5_1"):
        raise ValueError("Unknown family: " + str(fam))
    if sc not in (1, -1):
        raise ValueError("Invalid sc sign: " + str(sc))
    c1, s1 = iv_cs_half(t1_iv[0], t1_iv[1])
    c2, s2 = iv_cs_half(t2_iv[0], t2_iv[1])
    c3, s3 = iv_cs_half(t3_iv[0], t3_iv[1])
    c4, s4 = iv_cs_half(t4_iv[0], t4_iv[1])
    cd = c4 if sc == 1 else iv_neg(c4)
    sd = s4
    z0 = (Fraction(0), Fraction(0))

    def rc(iv):
        return (iv, z0)

    e = (cd, sd)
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
        return [V[2], V[1], V[0]]
    return [V[1], V[0], V[2]]


def u_point_f3_intervals(fam):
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


def round_frac_nearest_int(fr):
    """Exact integer rounding of a Fraction (ZERO floats!)."""
    n = fr.numerator
    d = fr.denominator
    if n >= 0:
        return (2 * n + d) // (2 * d)
    return -((2 * (-n) + d) // (2 * d))


def bases_intervals_and_centers(fam, U_iv, D_ctr):
    elems = H50_ELEMS if fam == "H_5_0" else H51_ELEMS
    z5 = ALG["z5"]
    e_vecs = (
        ((D_ctr, 0), (0, 0), (0, 0)),
        ((0, 0), (D_ctr, 0), (0, 0)),
        ((0, 0), (0, 0), (D_ctr, 0)),
    )
    ctrs = [e_vecs]
    etas = [[Fraction(0), Fraction(0), Fraction(0)]]
    S_B = 10 ** 9
    for e in elems:
        ph = (z5[e[0]], z5[e[1]], z5[e[2]])
        B_c = []
        B_eta = []
        for col in range(3):
            r_iv = [civ_mul(ph[row], U_iv[row][col]) for row in range(3)]
            r0_int = []
            d_sq = Fraction(0)
            n0_sq = Fraction(0)
            for row in range(3):
                re_mid = (r_iv[row][0][0] + r_iv[row][0][1]) / 2
                im_mid = (r_iv[row][1][0] + r_iv[row][1][1]) / 2
                re_i = round_frac_nearest_int(re_mid * D_ctr)
                im_i = round_frac_nearest_int(im_mid * D_ctr)
                r0_int.append((re_i, im_i))
                re_q = Fraction(re_i, D_ctr)
                im_q = Fraction(im_i, D_ctr)
                dr = max(abs(r_iv[row][0][0] - re_q), abs(r_iv[row][0][1] - re_q))
                di = max(abs(r_iv[row][1][0] - im_q), abs(r_iv[row][1][1] - im_q))
                d_sq += dr * dr + di * di
                n0_sq += re_q * re_q + im_q * im_q
            num_sc = (d_sq.numerator * S_B * S_B + d_sq.denominator - 1) // d_sq.denominator
            d_ub = Fraction(isqrt_ceil(num_sc), S_B)
            eta = d_ub + abs(Fraction(1) - n0_sq)
            B_c.append(tuple(r0_int))
            B_eta.append(eta)
        ctrs.append(tuple(B_c))
        etas.append(B_eta)
    return ctrs, etas


def zi_add(a, b):
    return (a[0] + b[0], a[1] + b[1])


def zi_sub(a, b):
    return (a[0] - b[0], a[1] - b[1])


def zi_neg(a):
    return (-a[0], -a[1])


def zi_conj(a):
    return (a[0], -a[1])


def zi_mul(a, b):
    return (a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0])


def zi_norm2(a):
    return a[0] * a[0] + a[1] * a[1]


def zi_vec_dot(u, v):
    s0 = 0
    s1 = 0
    for uk, vk in zip(u, v):
        s0 += uk[0] * vk[0] + uk[1] * vk[1]
        s1 += uk[0] * vk[1] - uk[1] * vk[0]
    return (s0, s1)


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
    axes = (((1, 0), (0, 0), (0, 0)), ((0, 0), (1, 0), (0, 0)), ((0, 0), (0, 0), (1, 0)))
    cands = [zi_cross_conj(r0, ax) for ax in axes]
    best = None
    for i, j in ((0, 1), (0, 2), (1, 2)):
        cr = zi_cross_conj(cands[i], cands[j])
        n2 = sum(zi_norm2(x) for x in cr)
        if n2 > 0 and (best is None or n2 > best[0]):
            best = (n2, (cands[i], cands[j]))
    if best is None:
        raise ValueError("Degenerate zero ray in zi_perp_basis_from_ray")
    return best[1]


def unpack_herm_zi(p):
    return [
        [(p[0], 0), (p[3], p[4]), (p[5], p[6])],
        [(p[3], -p[4]), (p[1], 0), (p[7], p[8])],
        [(p[5], -p[6]), (p[7], -p[8]), (p[2], 0)],
    ]


def zi_is_pd_3x3(H):
    h00 = H[0][0][0]
    if h00 <= 0:
        return False
    h11 = H[1][1][0]
    h22 = H[2][2][0]
    d2 = h00 * h11 - zi_norm2(H[0][1])
    if d2 <= 0:
        return False
    c = zi_mul(zi_mul(H[0][1], H[1][2]), zi_conj(H[0][2]))
    d3 = (
        h00 * (h11 * h22 - zi_norm2(H[1][2]))
        - zi_norm2(H[0][1]) * h22
        - zi_norm2(H[0][2]) * h11
        + 2 * c[0]
    )
    return d3 > 0


def verify_plane_perturbed_zi(H, r0, eta):
    if eta >= 1:
        return False
    n0_sq = sum(zi_norm2(x) for x in r0)
    if n0_sq <= 0:
        return False
    Hr0 = zi_mat_vec(H, r0)
    q0_num = zi_vec_dot(r0, Hr0)[0]
    Hr0_sq = sum(zi_norm2(x) for x in Hr0)
    gam_sq_num = Hr0_sq * n0_sq - q0_num * q0_num
    if gam_sq_num < 0:
        gam_sq_num = 0
    gam_ub = Fraction(isqrt_ceil(gam_sq_num), n0_sq)
    neg_q0 = Fraction(-q0_num, n0_sq) if q0_num < 0 else Fraction(0)
    if eta == 0:
        mu_req = Fraction(0)
    else:
        mu_req = (2 * eta * gam_ub + eta * eta * neg_q0) / (Fraction(1) - eta * eta)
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
    n1_sq = sum(zi_norm2(x) for x in r1_0)
    n2_sq = sum(zi_norm2(x) for x in r2_0)
    u0 = zi_cross_conj(r1_0, r2_0)
    Hu0 = zi_mat_vec(H, u0)
    q_num = zi_vec_dot(u0, Hu0)[0]
    if q_num <= 0:
        return False
    d_u = eta1 + eta2 + eta1 * eta2
    if d_u == 0:
        return True
    N12_sq = n1_sq * n2_sq
    N12_lb = isqrt_floor(N12_sq)
    if N12_lb <= 0:
        return False
    Hu0_ub = isqrt_ceil(sum(zi_norm2(x) for x in Hu0))
    H_frob_sq = (
        H[0][0][0] ** 2 + H[1][1][0] ** 2 + H[2][2][0] ** 2
        + 2 * (zi_norm2(H[0][1]) + zi_norm2(H[0][2]) + zi_norm2(H[1][2]))
    )
    H_frob_ub = isqrt_ceil(H_frob_sq)
    lhs = Fraction(q_num, N12_sq)
    rhs = 2 * d_u * Fraction(Hu0_ub, N12_lb) + d_u * d_u * Fraction(H_frob_ub)
    return lhs > rhs


# ==============================================================================
# [1/6] Exact G_24 symmetry domains & Thm S2 Z-polynomial identity
# ==============================================================================
def verify_g24_and_thm_s2():
    # 1) Verify exact subgroup stabilizers & conjugation closure of H_5_0 and H_5_1 in S_3
    def project_h(elems):
        return frozenset(((e[0] - e[0]) % 5, (e[1] - e[0]) % 5, (e[2] - e[0]) % 5) for e in elems)

    def perm_h(elems, perm):
        return project_h([tuple(e[perm[i]] for i in range(3)) for e in elems])

    def conj_h(elems):
        return project_h([tuple((-x) % 5 for x in e) for e in elems])

    h50_p = project_h(H50_ELEMS)
    h51_p = project_h(H51_ELEMS)
    if conj_h(H50_ELEMS) != h50_p or conj_h(H51_ELEMS) != h51_p:
        raise ValueError("Order-5 subgroup not closed under complex conjugation")
    stab50 = [p for p in itertools.permutations(range(3)) if perm_h(H50_ELEMS, p) == h50_p]
    stab51 = [p for p in itertools.permutations(range(3)) if perm_h(H51_ELEMS, p) == h51_p]
    if stab50 != [(0, 1, 2), (1, 0, 2)]:
        raise ValueError("Unexpected row stabilizer for H_5_0: " + str(stab50))
    if stab51 != [(0, 1, 2), (2, 1, 0)]:
        raise ValueError("Unexpected row stabilizer for H_5_1: " + str(stab51))
    # |G_sym| = |S_3^col| * |Stab_row| * |Z_2^conj| = 6 * 2 * 2 = 24
    if 6 * len(stab50) * 2 != 24 or 6 * len(stab51) * 2 != 24:
        raise ValueError("Expected |G_sym| = 24")

    # 2) Verify exact rational half-angle over-coverage of canonical fundamental domain!
    # Need s(t1_max) >= 1/sqrt(2), s(t2_max) >= 1/sqrt(3), s(t3_max) >= 1/sqrt(2), c(t2_max) > 0!
    c1_m, s1_m = iv_cs_half(Fraction(5, 12), Fraction(5, 12))
    c2_m, s2_m = iv_cs_half(Fraction(1, 3), Fraction(1, 3))
    if not (2 * s1_m[0] * s1_m[0] > 1):
        raise ValueError("t1_max = 5/12 fails sin > 1/sqrt(2)")
    if not (3 * s2_m[0] * s2_m[0] > 1 and c2_m[0] > 0):
        raise ValueError("t2_max = 1/3 fails sin > 1/sqrt(3)")
    vol3 = Fraction(5, 12) * Fraction(1, 3) * Fraction(5, 12) * 2
    if vol3 != Fraction(25, 216):
        raise ValueError("3D domain volume mismatch")

    # 3) Exact multivariate integer polynomial proof of Thm S2 (1-axis H_5_0 at G = I_3/3):
    # Variables: 0:ar, 1:ai, 2:br, 3:bi, 4:cr, 5:ci, 6:w0r, 7:w0i, 8:w1r, 9:w1i, 10:zr, 11:zi
    # With z = zeta_5^k satisfying zr^2 + zi^2 = 1 and w in (diag(1,1,z) v)^perp:
    #   z_bar * (conj(c) * w2) = -(conj(a) * w0 + conj(b) * w1)
    #   => |c|^2 |w2|^2 = |z_bar * conj(c) * w2|^2 = |conj(a) w0 + conj(b) w1|^2
    # Check exact polynomial identity over Z[ar, ai, br, bi, w0r, w0i, w1r, w1i]:
    #   |conj(a) w0 + conj(b) w1|^2 - (|a|^2 |w0|^2 + 2 Re(a conj(b) conj(w0) w1)) == |b|^2 |w1|^2!
    def p_add(A, B):
        out = dict(A)
        for m, c in B.items():
            nv = out.get(m, 0) + c
            if nv == 0:
                out.pop(m, None)
            else:
                out[m] = nv
        return out

    def p_sub(A, B):
        return p_add(A, {m: -c for m, c in B.items()})

    def p_mul(A, B):
        out = {}
        for m1, c1 in A.items():
            for m2, c2 in B.items():
                m = tuple(m1[k] + m2[k] for k in range(8))
                nv = out.get(m, 0) + c1 * c2
                if nv == 0:
                    out.pop(m, None)
                else:
                    out[m] = nv
        return out

    def p_var(idx):
        m = [0] * 8
        m[idx] = 1
        return {tuple(m): 1}

    ar, ai, br, bi, w0r, w0i, w1r, w1i = [p_var(k) for k in range(8)]
    # s = conj(a)*w0 + conj(b)*w1
    s_re = p_add(p_add(p_mul(ar, w0r), p_mul(ai, w0i)), p_add(p_mul(br, w1r), p_mul(bi, w1i)))
    s_im = p_add(p_sub(p_mul(ar, w0i), p_mul(ai, w0r)), p_sub(p_mul(br, w1i), p_mul(bi, w1r)))
    s_norm2 = p_add(p_mul(s_re, s_re), p_mul(s_im, s_im))
    a_n2 = p_add(p_mul(ar, ar), p_mul(ai, ai))
    b_n2 = p_add(p_mul(br, br), p_mul(bi, bi))
    w0_n2 = p_add(p_mul(w0r, w0r), p_mul(w0i, w0i))
    w1_n2 = p_add(p_mul(w1r, w1r), p_mul(w1i, w1i))
    # ab_conj = a * conj(b) = (ar*br + ai*bi) + i (ai*br - ar*bi)
    ab_re = p_add(p_mul(ar, br), p_mul(ai, bi))
    ab_im = p_sub(p_mul(ai, br), p_mul(ar, bi))
    # w0c_w1 = conj(w0) * w1 = (w0r*w1r + w0i*w1i) + i (w0r*w1i - w0i*w1r)
    ww_re = p_add(p_mul(w0r, w1r), p_mul(w0i, w1i))
    ww_im = p_sub(p_mul(w0r, w1i), p_mul(w0i, w1r))
    re_cross = p_sub(p_mul(ab_re, ww_re), p_mul(ab_im, ww_im))
    two_re_cross = {m: 2 * c for m, c in re_cross.items()}
    lhs = p_sub(s_norm2, p_add(p_mul(a_n2, w0_n2), two_re_cross))
    rhs = p_mul(b_n2, w1_n2)
    if p_sub(lhs, rhs) != {}:
        raise ValueError("Thm S2 exact Z-polynomial identity failed!")
    return {"G_sym_order": 24, "vol_3d": "25/216", "thm_s2_poly_verified": True}


# ==============================================================================
# [2/6] Exact ALL-STATE F_3 & 4D-box verifier (Q15 / Q25 C_5-symmetric)
# ==============================================================================
def verify_noncoplanar_rays_on_box(ctrs, etas, coplanar_set):
    """Exact zero-float verification that EVERY ray triple NOT in coplanar_set has |det(r1,r2,r3)| > 0
    across the entire perturbation ball (ctrs, etas)!
    Using det(r1, r2, r3) = r1^dag (r2 x r3)^*:
      |det(r_hat1, r_hat2, r_hat3)| = |r1_0^dag (r2_0 x r3_0)^*| / (||r1_0|| ||r2_0|| ||r3_0||)
      and |det(r1,r2,r3) - det(r_hat1,r_hat2,r_hat3)| <= e1 + e2 + e3 + e1*e2 + e1*e3 + e2*e3 + e1*e2*e3!
    """
    rays = [ctrs[b][a] for b in range(6) for a in range(3)]
    es = [etas[b][a] for b in range(6) for a in range(3)]
    n2s = [sum(zi_norm2(x) for x in r) for r in rays]
    n_ubs = [isqrt_ceil(n2) for n2 in n2s]
    min_margin = None
    for i1, i2, i3 in itertools.combinations(range(18), 3):
        if (i1, i2, i3) in coplanar_set:
            continue
        cr = zi_cross_conj(rays[i2], rays[i3])
        dt = zi_vec_dot(rays[i1], cr)
        det_lb = Fraction(isqrt_floor(zi_norm2(dt)), n_ubs[i1] * n_ubs[i2] * n_ubs[i3])
        e1, e2, e3 = es[i1], es[i2], es[i3]
        err = e1 + e2 + e3 + e1 * e2 + e1 * e3 + e2 * e3 + e1 * e2 * e3
        margin = det_lb - err
        if margin <= 0:
            raise ValueError("Non-coplanar triple became potentially coplanar: " + str((i1, i2, i3)))
        if min_margin is None or margin < min_margin:
            min_margin = margin
    return min_margin


def triple_gens_exact(w_a, w_b, w_c, coplanar_set):
    planes = []
    line_pairs = []
    seen_lp = set()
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
                    if key not in seen_lp:
                        seen_lp.add(key)
                        line_pairs.append((key[0][0], key[0][1], key[1][0], key[1][1]))
                elif ra_id == rc_id:
                    key = tuple(sorted(((ba, w_a[ba]), (bb, w_b[bb]))))
                    if key not in seen_lp:
                        seen_lp.add(key)
                        line_pairs.append((key[0][0], key[0][1], key[1][0], key[1][1]))
                elif rb_id == rc_id:
                    key = tuple(sorted(((ba, w_a[ba]), (bb, w_b[bb]))))
                    if key not in seen_lp:
                        seen_lp.add(key)
                        line_pairs.append((key[0][0], key[0][1], key[1][0], key[1][1]))
                else:
                    if tuple(sorted((ra_id, rb_id, rc_id))) in coplanar_set:
                        key = tuple(sorted(((ba, w_a[ba]), (bb, w_b[bb]))))
                        if key not in seen_lp:
                            seen_lp.add(key)
                            line_pairs.append((key[0][0], key[0][1], key[1][0], key[1][1]))
    return sorted(set(planes)), line_pairs


def quad_gens_exact(w0, w1, w2, w3, coplanar_set):
    planes = []
    line_pairs = []
    seen_lp = set()
    for b0 in range(6):
        id0 = 3 * b0 + w0[b0]
        for b1 in range(6):
            id1 = 3 * b1 + w1[b1]
            for b2 in range(6):
                id2 = 3 * b2 + w2[b2]
                if len({id0, id1, id2}) == 3 and tuple(sorted((id0, id1, id2))) not in coplanar_set:
                    continue
                for b3 in range(6):
                    id3 = 3 * b3 + w3[b3]
                    uniq = sorted({id0, id1, id2, id3})
                    if len(uniq) == 1:
                        planes.append((b0, w0[b0]))
                    elif len(uniq) == 2:
                        p1, p2 = divmod(uniq[0], 3), divmod(uniq[1], 3)
                        key = (p1, p2)
                        if key not in seen_lp:
                            seen_lp.add(key)
                            line_pairs.append((p1[0], p1[1], p2[0], p2[1]))
                    else:
                        u0, u1 = uniq[0], uniq[1]
                        if all(tuple(sorted((u0, u1, uk))) in coplanar_set for uk in uniq[2:]):
                            p1, p2 = divmod(u0, 3), divmod(u1, 3)
                            key = (p1, p2)
                            if key not in seen_lp:
                                seen_lp.add(key)
                                line_pairs.append((p1[0], p1[1], p2[0], p2[1]))
    return sorted(set(planes)), line_pairs


def verify_single_triple_bundle(bnd, Q_words, coplanar_set, ctrs_list, etas_list):
    tri = bnd.get("triple")
    if type(tri) is not list or len(tri) != 3:
        raise ValueError("Malformed triple indices in bundle")
    a, b, c = req_int(tri[0], "tri0"), req_int(tri[1], "tri1"), req_int(tri[2], "tri2")
    N = len(Q_words)
    if not (0 <= a < b < c < N):
        raise ValueError("Invalid sorted triple indices: " + str((a, b, c)))
    p_tri = req_herm9(bnd.get("H_tri"), "H_tri")
    H_t = unpack_herm_zi(p_tri)
    planes, line_pairs = triple_gens_exact(Q_words[a], Q_words[b], Q_words[c], coplanar_set)
    w_cuts = bnd.get("w_cuts")
    if type(w_cuts) is not list:
        raise ValueError("Missing w_cuts list in triple bundle")
    parsed_cuts = []
    sumH = [[H_t[r][col] for col in range(3)] for r in range(3)]
    for item in w_cuts:
        if type(item) is not list or len(item) != 2:
            raise ValueError("Malformed w_cut item")
        wt = req_word6(item[0], "w_cut_word")
        pc = req_herm9(item[1], "w_cut_H")
        Hc = unpack_herm_zi(pc)
        parsed_cuts.append((wt, Hc))
        for r in range(3):
            for col in range(3):
                sumH[r][col] = zi_add(sumH[r][col], Hc[r][col])
    if not zi_is_pd_3x3([[zi_neg(sumH[r][col]) for col in range(3)] for r in range(3)]):
        raise ValueError("Triple bundle -(H_tri + sum C_k) not strictly PD for " + str((a, b, c)))
    for ctrs, etas in zip(ctrs_list, etas_list):
        for bi, ai in planes:
            if not verify_plane_perturbed_zi(H_t, ctrs[bi][ai], etas[bi][ai]):
                raise ValueError("Triple bundle H_tri plane PD failed for " + str((a, b, c)))
        for b1, a1, b2, a2 in line_pairs:
            if not verify_line_perturbed_zi(H_t, ctrs[b1][a1], etas[b1][a1], ctrs[b2][a2], etas[b2][a2]):
                raise ValueError("Triple bundle H_tri line PD failed for " + str((a, b, c)))
        for wt, Hc in parsed_cuts:
            for bi, ai in enumerate(wt):
                if not verify_plane_perturbed_zi(Hc, ctrs[bi][ai], etas[bi][ai]):
                    raise ValueError("Triple bundle w_cut plane PD failed for " + str((a, b, c)))
    return (a, b, c)


def verify_single_quad_bundle(qbnd, Q_words, coplanar_set, ctrs_list, etas_list):
    q = qbnd.get("quad")
    if type(q) is not list or len(q) != 4:
        raise ValueError("Malformed quad indices in bundle")
    q0, q1, q2, q3 = [req_int(x, "q") for x in q]
    N = len(Q_words)
    if not (0 <= q0 < q1 < q2 < q3 < N):
        raise ValueError("Invalid sorted quad indices: " + str((q0, q1, q2, q3)))
    p_q = req_herm9(qbnd.get("H_quad"), "H_quad")
    H_q = unpack_herm_zi(p_q)
    planes, line_pairs = quad_gens_exact(Q_words[q0], Q_words[q1], Q_words[q2], Q_words[q3], coplanar_set)
    w_cuts = qbnd.get("w_cuts")
    if type(w_cuts) is not list:
        raise ValueError("Missing w_cuts list in quad bundle")
    parsed_cuts = []
    sumH = [[H_q[r][col] for col in range(3)] for r in range(3)]
    for item in w_cuts:
        if type(item) is not list or len(item) != 2:
            raise ValueError("Malformed quad w_cut item")
        wt = req_word6(item[0], "quad_w_cut_word")
        pc = req_herm9(item[1], "quad_w_cut_H")
        Hc = unpack_herm_zi(pc)
        parsed_cuts.append((wt, Hc))
        for r in range(3):
            for col in range(3):
                sumH[r][col] = zi_add(sumH[r][col], Hc[r][col])
    if not zi_is_pd_3x3([[zi_neg(sumH[r][col]) for col in range(3)] for r in range(3)]):
        raise ValueError("Quad bundle -(H_quad + sum C_k) not strictly PD for " + str((q0, q1, q2, q3)))
    for ctrs, etas in zip(ctrs_list, etas_list):
        for bi, ai in planes:
            if not verify_plane_perturbed_zi(H_q, ctrs[bi][ai], etas[bi][ai]):
                raise ValueError("Quad bundle H_quad plane PD failed for " + str((q0, q1, q2, q3)))
        for b1, a1, b2, a2 in line_pairs:
            if not verify_line_perturbed_zi(H_q, ctrs[b1][a1], etas[b1][a1], ctrs[b2][a2], etas[b2][a2]):
                raise ValueError("Quad bundle H_quad line PD failed for " + str((q0, q1, q2, q3)))
        for wt, Hc in parsed_cuts:
            for bi, ai in enumerate(wt):
                if not verify_plane_perturbed_zi(Hc, ctrs[bi][ai], etas[bi][ai]):
                    raise ValueError("Quad bundle w_cut plane PD failed for " + str((q0, q1, q2, q3)))
    return (q0, q1, q2, q3)


def verify_f3_allstate_cert(cert, expected_fam):
    if cert.get("fam") != expected_fam:
        raise ValueError("Family mismatch in F3 all-state cert")
    n_groups = req_int(cert.get("n_groups"), "n_groups")
    Q_size = req_int(cert.get("Q_size"), "Q_size")
    if Q_size != 5 * n_groups or n_groups < 3:
        raise ValueError("Invalid Q_size / n_groups")
    seeds = cert.get("Q_seeds")
    if type(seeds) is not list or len(seeds) != n_groups:
        raise ValueError("Invalid Q_seeds")
    # Reconstruct Q_words from C_5 seeds and verify exact match & uniqueness!
    reconstructed = []
    for item in seeds:
        if type(item) is not list or len(item) != 2:
            raise ValueError("Malformed seed entry")
        w0 = req_int(item[0], "seed_w0")
        if w0 < 0 or w0 > 2:
            raise ValueError("seed_w0 out of range")
        s5 = item[1]
        if type(s5) is not list or len(s5) != 5:
            raise ValueError("Malformed 5-tuple seed")
        s5t = tuple(req_int(x, "seed_sym") for x in s5)
        if any(x < 0 or x > 2 for x in s5t):
            raise ValueError("Seed symbol out of {0,1,2}")
        for sh in range(5):
            reconstructed.append((w0,) + s5t[sh:] + s5t[:sh])
    Q_words = [req_word6(w, "Q_word") for w in cert.get("Q_words", [])]
    if Q_words != reconstructed:
        raise ValueError("Q_words does not match C_5-orbit reconstruction from Q_seeds")
    if len(set(Q_words)) != Q_size:
        raise ValueError("Duplicate words in Q_words")

    coplanar_set = set()
    for t in cert.get("coplanar_triples", []):
        if type(t) is not list or len(t) != 3:
            raise ValueError("Malformed coplanar triple")
        tt = tuple(req_int(x, "coplanar_ray") for x in t)
        if not (0 <= tt[0] < tt[1] < tt[2] < 18):
            raise ValueError("Invalid coplanar ray indices")
        coplanar_set.add(tt)

    # Build exact centers & radii at F_3 AND on the 4D open neighborhood box (BOTH sc = +1, -1)!
    U_f3_iv = u_point_f3_intervals(expected_fam)
    ctrs_f3, etas_f3 = bases_intervals_and_centers(expected_fam, U_f3_iv, D_ctr=100000)
    ctrs_list = [ctrs_f3]
    etas_list = [etas_f3]

    box_meta = cert.get("allstate_4d_box", {})
    c_num = box_meta.get("center_num")
    c_den = req_int(box_meta.get("center_den"), "center_den")
    r_num = req_int(box_meta.get("rho_num"), "rho_num")
    r_den = req_int(box_meta.get("rho_den"), "rho_den")
    if c_den <= 0 or r_den <= 0 or r_num < 0:
        raise ValueError("Invalid 4D box rational parameters")
    if type(c_num) is not list or len(c_num) != 3:
        raise ValueError("Invalid center_num")
    t1_c = Fraction(req_int(c_num[0], "c0"), c_den)
    t2_c = Fraction(req_int(c_num[1], "c1"), c_den)
    t3_c = Fraction(req_int(c_num[2], "c2"), c_den)
    rho = Fraction(r_num, r_den)
    if rho > 0:
        # Verify exact algebraic F_3 half-angles lie STRICTLY inside box:
        # t1* = t3* = sqrt(2) - 1 <=> (t + 1)^2 = 2
        # t2* = sqrt(3) - sqrt(2) <=> (t^2 - 5)^2 = 24 and 0 < t < 1
        lo1, hi1 = t1_c - rho, t1_c + rho
        lo2, hi2 = t2_c - rho, t2_c + rho
        lo3, hi3 = t3_c - rho, t3_c + rho
        if not (lo1 > 0 and (lo1 + 1) ** 2 < 2 < (hi1 + 1) ** 2):
            raise ValueError("4D box does not strictly contain F_3 t1 = sqrt(2)-1")
        if not (lo3 > 0 and (lo3 + 1) ** 2 < 2 < (hi3 + 1) ** 2):
            raise ValueError("4D box does not strictly contain F_3 t3 = sqrt(2)-1")
        # For t2* = sqrt(3) - sqrt(2): since t -> (5 - t^2)^2 - 24 is decreasing on (0, 1):
        # Need sqrt(3)-sqrt(2) > lo2 <=> 5 - lo2^2 > 2*sqrt(6) <=> (5 - lo2^2)^2 > 24 (and lo2 > 0)
        # Need sqrt(3)-sqrt(2) < hi2 <=> 5 - hi2^2 < 2*sqrt(6) <=> (5 - hi2^2)^2 < 24 (and hi2 < 1)
        if not (lo2 > 0 and hi2 < 1 and (5 - lo2 * lo2) ** 2 > 24 and (5 - hi2 * hi2) ** 2 < 24):
            raise ValueError("4D box does not strictly contain F_3 t2 = sqrt(3)-sqrt(2)")
        for sc in (1, -1):
            U_biv = u_box_intervals(
                expected_fam, (lo1, hi1), (lo2, hi2), (lo3, hi3), (Fraction(1) - rho, Fraction(1)), sc
            )
            cb, eb = bases_intervals_and_centers(expected_fam, U_biv, D_ctr=100000)
            ctrs_list.append(cb)
            etas_list.append(eb)

    # Verify non-coplanar triples stay strictly non-coplanar at F_3 AND across BOTH 4D boxes!
    for ctrs, etas in zip(ctrs_list, etas_list):
        verify_noncoplanar_rays_on_box(ctrs, etas, coplanar_set)

    # Verify every C_5 triple orbit is either certified or explicitly listed in surviving_orbits!
    def c5s(pos, sh):
        grp, off = divmod(pos, 5)
        return grp * 5 + (off + sh) % 5

    all_orbs = sorted({
        min(tuple(sorted((c5s(a, sh), c5s(b, sh), c5s(c, sh)))) for sh in range(5))
        for a, b, c in itertools.combinations(range(Q_size), 3)
    })
    certified_orbs = set()
    for bnd in cert.get("orb_bundles", []):
        trip = verify_single_triple_bundle(bnd, Q_words, coplanar_set, ctrs_list, etas_list)
        if trip in certified_orbs:
            raise ValueError("Duplicate triple orbit bundle: " + str(trip))
        certified_orbs.add(trip)

    surv_orbs = set()
    for t in cert.get("surviving_orbits", []):
        if type(t) is not list or len(t) != 3:
            raise ValueError("Malformed surviving orbit")
        tt = tuple(req_int(x, "surv") for x in t)
        surv_orbs.add(tt)

    if certified_orbs & surv_orbs:
        raise ValueError("Overlap between certified and surviving triple orbits")
    if sorted(certified_orbs | surv_orbs) != all_orbs:
        raise ValueError("Certified + surviving triple orbits do not cover all C_5 triple orbits!")

    # Expand surviving triples under C_5 and verify EVERY surviving quad orbit is certified!
    surv_set = set()
    for a, b, c in surv_orbs:
        for sh in range(5):
            surv_set.add(tuple(sorted((c5s(a, sh), c5s(b, sh), c5s(c, sh)))))

    verts = sorted({v for t in surv_set for v in t})
    req_quad_orbs = set()
    for q in itertools.combinations(verts, 4):
        if (
            (q[0], q[1], q[2]) in surv_set
            and (q[0], q[1], q[3]) in surv_set
            and (q[0], q[2], q[3]) in surv_set
            and (q[1], q[2], q[3]) in surv_set
        ):
            rep = min(
                tuple(sorted((c5s(q[0], sh), c5s(q[1], sh), c5s(q[2], sh), c5s(q[3], sh))))
                for sh in range(5)
            )
            req_quad_orbs.add(rep)

    cert_quad_orbs = set()
    for qbnd in cert.get("quad_bundles", []):
        q = verify_single_quad_bundle(qbnd, Q_words, coplanar_set, ctrs_list, etas_list)
        cert_quad_orbs.add(q)
    if not req_quad_orbs.issubset(cert_quad_orbs):
        raise ValueError("Uncertified surviving quad orbit(s): " + str(sorted(req_quad_orbs - cert_quad_orbs)))

    # Final exact integer pigeonhole bound: zero quads survive, every POVM covers <= 3 words (<= 2 outside A)!
    A = len(verts)
    max_cov7 = max(min(3 * t, A) + 2 * (7 - t) for t in range(8))
    if max_cov7 >= Q_size:
        raise ValueError("Pigeonhole bound failed: max_cov7 >= Q_size")
    return {
        "fam": expected_fam,
        "Q_size": Q_size,
        "n_certified_triple_orbits": len(certified_orbs),
        "n_surviving_triple_orbits": len(surv_orbs),
        "n_certified_quad_orbits": len(cert_quad_orbs),
        "support_A": A,
        "max_cov_by_7": max_cov7,
        "rho_4d_box": str(rho),
    }


# ==============================================================================
# [3/6] Exact Non-Maximal-Only Witness H_5_0(U_{Qi,2021})
# ==============================================================================
def verify_nonmax_witness_cert(cert):
    if cert.get("fam") != "H_5_0":
        raise ValueError("Expected fam H_5_0 in nonmax witness")
    U_den = req_int(cert.get("U_den"), "U_den")
    if U_den <= 0:
        raise ValueError("U_den must be positive")
    U_raw = cert.get("U_int")
    if type(U_raw) is not list or len(U_raw) != 3:
        raise ValueError("Invalid U_int matrix")
    U_int = []
    for row in U_raw:
        if type(row) is not list or len(row) != 3:
            raise ValueError("Invalid U_int row")
        r_out = []
        for entry in row:
            if type(entry) is not list or len(entry) != 2:
                raise ValueError("Invalid U_int Z[i] entry")
            r_out.append((req_int(entry[0], "U_re"), req_int(entry[1], "U_im")))
        U_int.append(r_out)

    # Exact unitarity check: U_int^dag @ U_int == U_den^2 * I_3!
    d2 = U_den * U_den
    for i in range(3):
        for j in range(3):
            s = (0, 0)
            for k in range(3):
                s = zi_add(s, zi_mul(zi_conj(U_int[k][i]), U_int[k][j]))
            exp = (d2, 0) if i == j else (0, 0)
            if s != exp:
                raise ValueError("Non-unitary U_int at entry " + str((i, j)))

    U_iv = [
        [
            ((Fraction(U_int[r][c][0], U_den), Fraction(U_int[r][c][0], U_den)),
             (Fraction(U_int[r][c][1], U_den), Fraction(U_int[r][c][1], U_den)))
            for c in range(3)
        ]
        for r in range(3)
    ]
    ctrs, etas = bases_intervals_and_centers("H_5_0", U_iv, D_ctr=100000)

    # 1) Verify exact I_3/3 not in W_C via no_I3_H!
    w_noI = req_word6(cert.get("no_I3_word"), "no_I3_word")
    p_noI = req_herm9(cert.get("no_I3_H"), "no_I3_H")
    if p_noI[0] + p_noI[1] + p_noI[2] >= 0:
        raise ValueError("no_I3_H trace is not strictly negative (does not separate I_3/3)")
    # Note: exact 1-axis dual H^{(0,0)} is PSD (rank-1 / degenerate) on e_0^perp and (D_k v)^perp!
    # Verify exact algebraic identity directly on exact U_int columns AND exact 2x2 PSD!
    H_noI = unpack_herm_zi(p_noI)
    # Check exact PSD on e_{w_noI[0]}^perp (exact integer!)
    # And exact PSD on (D_k u_0)^perp using exact 1-axis identity:
    # For H_noI = diag(-|a0|^2, 0, |c0|^2) + offdiag(-a0*conj(b0)) on column col=w_noI[1],
    # verify H_noI matches the exact formula for (U_int[0][col], U_int[1][col], U_int[2][col])!
    if w_noI != (0, 0, 0, 0, 0, 0):
        raise ValueError("Expected no_I3_word == (0,0,0,0,0,0) for exact 1-axis witness")
    a0, b0, c0 = U_int[0][0], U_int[1][0], U_int[2][0]
    aa = zi_norm2(a0)
    cc_n = zi_norm2(c0)
    ab = zi_mul(a0, zi_conj(b0))
    exp_H = [-aa, 0, cc_n, -ab[0], -ab[1], 0, 0, 0, 0]
    if p_noI != exp_H:
        raise ValueError("no_I3_H does not match exact Thm S2 1-axis PSD dual H^{(0,0)}")
    if not (cc_n < aa and H_noI[2][2][0] == cc_n):
        raise ValueError("no_I3_H fails |c0|^2 < |a0|^2")

    # 2) Verify exact 12-clique (66/66 pairs) at G_0 = diag(g0, g1, g2) / G0_den!
    g_diag = cert.get("G0_diag")
    g_den = req_int(cert.get("G0_den"), "G0_den")
    if type(g_diag) is not list or len(g_diag) != 3:
        raise ValueError("Invalid G0_diag")
    g0, g1, g2 = [req_int(x, "G0_diag") for x in g_diag]
    if g0 <= 0 or g1 <= 0 or g2 <= 0 or (g0 + g1 + g2) != g_den:
        raise ValueError("Invalid diagonal density matrix G_0")

    words = [req_word6(w, "clq_word") for w in cert.get("clique_words", [])]
    k = len(words)
    if k < 8 or len(set(words)) != k:
        raise ValueError("Clique must have >= 8 distinct words")
    seps = cert.get("clique_seps")
    if type(seps) is not list or len(seps) != k * (k - 1) // 2:
        raise ValueError("Incomplete pair separator list in clique")
    seen_pairs = set()
    for item in seps:
        if type(item) is not list or len(item) != 3:
            raise ValueError("Malformed clique pair item")
        i = req_int(item[0], "pair_i")
        j = req_int(item[1], "pair_j")
        if not (0 <= i < j < k) or (i, j) in seen_pairs:
            raise ValueError("Invalid or duplicate clique pair: " + str((i, j)))
        seen_pairs.add((i, j))
        p = req_herm9(item[2], "pair_H")
        if g0 * p[0] + g1 * p[1] + g2 * p[2] >= 0:
            raise ValueError("Clique pair separator has Tr(H G_0) >= 0 for " + str((i, j)))
        H = unpack_herm_zi(p)
        w1, w2 = words[i], words[j]
        for b1 in range(6):
            for b2 in range(6):
                if b1 == b2 and w1[b1] == w2[b2]:
                    if not verify_plane_perturbed_zi(H, ctrs[b1][w1[b1]], etas[b1][w1[b1]]):
                        raise ValueError("Clique pair plane PD failed for " + str((i, j)))
                else:
                    if not verify_line_perturbed_zi(
                        H, ctrs[b1][w1[b1]], etas[b1][w1[b1]], ctrs[b2][w2[b2]], etas[b2][w2[b2]]
                    ):
                        raise ValueError("Clique pair line PD failed for " + str((i, j)))
    return {
        "U_label": cert.get("U_label"),
        "U_den": U_den,
        "Tr_H_noI": cc_n - aa,
        "clique_size": k,
        "n_pairs": len(seen_pairs),
    }


# ==============================================================================
# [4/6] & [5/6] Exact 3D Real O(3) Box-Closure Verifier (Single-Leaf + Full)
# ==============================================================================
def unpack_box3(box):
    if type(box) is not list or len(box) != 4:
        raise ValueError("Malformed 3D box (expected 4 elements)")
    ivs = []
    bounds = (Fraction(5, 12), Fraction(1, 3), Fraction(5, 12))
    for k in range(3):
        b = box[k]
        if type(b) is not list or len(b) != 4:
            raise ValueError("Malformed box coordinate " + str(k))
        n0, d0, n1, d1 = [req_int(x, "box_rat") for x in b]
        if d0 <= 0 or d1 <= 0:
            raise ValueError("Non-positive box denominator")
        lo, hi = Fraction(n0, d0), Fraction(n1, d1)
        if not (0 <= lo < hi <= bounds[k]):
            raise ValueError("Box coordinate out of domain bounds")
        ivs.append((lo, hi))
    sc = req_int(box[3], "box_sc")
    if sc not in (1, -1):
        raise ValueError("Box sc not in {+1, -1}")
    return ivs[0], ivs[1], ivs[2], sc


def verify_boxes_disjoint_and_vol(boxes, expected_vol):
    """Exact zero-float verification that boxes are pairwise interior-disjoint and sum to expected_vol!
    Since every box is a sub-box of Q_+^(3) U Q_-^(3) = [0, 5/12] x [0, 1/3] x [0, 5/12] x {+1, -1}
    (which has volume 25/216), pairwise disjointness + volume sum == 25/216 proves exact 100.000% tiling!
    """
    tot_vol = Fraction(0)
    by_sc = {1: [], -1: []}
    for t1, t2, t3, sc in boxes:
        tot_vol += (t1[1] - t1[0]) * (t2[1] - t2[0]) * (t3[1] - t3[0])
        by_sc[sc].append((t1, t2, t3))
    if tot_vol != expected_vol:
        raise ValueError("Volume sum mismatch: got " + str(tot_vol) + ", expected " + str(expected_vol))
    # Exact sweep-line along t1 on each sheet sc in {+1, -1}!
    for sc in (1, -1):
        arr = sorted(by_sc[sc], key=lambda x: (x[0][0], x[0][1], x[1][0], x[2][0]))
        active = []
        for b in arr:
            t1_lo = b[0][0]
            active = [a for a in active if a[0][1] > t1_lo]
            for a in active:
                if a[1][0] < b[1][1] and b[1][0] < a[1][1] and a[2][0] < b[2][1] and b[2][0] < a[2][1]:
                    raise ValueError("Overlapping 3D boxes detected on sheet sc=" + str(sc))
            active.append(b)
    return tot_vol


def verify_single_leaf_3d(fam, leaf, allow_ei=True):
    """Standalone exact zero-float verifier for ONE 3D O(3) leaf of type P, EA, or EI!"""
    tp = leaf.get("type")
    t1_iv, t2_iv, t3_iv, sc = unpack_box3(leaf.get("box"))
    t4_iv = (Fraction(0), Fraction(0))
    U_iv = u_box_intervals(fam, t1_iv, t2_iv, t3_iv, t4_iv, sc)

    if tp == "P":
        reason = leaf.get("reason")

        def m_iv(r, c):
            re, im = U_iv[r][c]

            def sq_iv(iv):
                if iv[0] >= 0:
                    return (iv[0] * iv[0], iv[1] * iv[1])
                if iv[1] <= 0:
                    return (iv[1] * iv[1], iv[0] * iv[0])
                return (Fraction(0), max(iv[0] * iv[0], iv[1] * iv[1]))

            return iv_add(sq_iv(re), sq_iv(im))

        if fam == "H_5_0":
            valid_preds = {
                "M20<M21": (m_iv(2, 0), m_iv(2, 1)),
                "M21<M22": (m_iv(2, 1), m_iv(2, 2)),
                "M20<M22": (m_iv(2, 0), m_iv(2, 2)),
                "M02<M12": (m_iv(0, 2), m_iv(1, 2)),
            }
        elif fam == "H_5_1":
            valid_preds = {
                "M10<M11": (m_iv(1, 0), m_iv(1, 1)),
                "M11<M12": (m_iv(1, 1), m_iv(1, 2)),
                "M10<M12": (m_iv(1, 0), m_iv(1, 2)),
                "M22<M02": (m_iv(2, 2), m_iv(0, 2)),
            }
        else:
            raise ValueError("Unknown family for P leaf")
        if reason not in valid_preds:
            raise ValueError("Illegal or non-G_24 pruning predicate for " + fam + ": " + str(reason))
        a_iv, b_iv = valid_preds[reason]
        if not (a_iv[1] < b_iv[0]):
            raise ValueError("P leaf pruning inequality does not hold across box: " + str(reason))
        return "P"

    ctrs, etas = bases_intervals_and_centers(fam, U_iv, D_ctr=10000)

    if tp == "EA":
        cuts = leaf.get("cuts")
        if type(cuts) is not list or len(cuts) == 0:
            raise ValueError("EA leaf missing non-empty cuts list")
        sumH = [[(0, 0) for _ in range(3)] for _ in range(3)]
        for item in cuts:
            if type(item) is not list or len(item) != 2:
                raise ValueError("Malformed EA cut item")
            wt = req_word6(item[0], "EA_word")
            pc = req_herm9(item[1], "EA_H")
            Hc = unpack_herm_zi(pc)
            for bi, ai in enumerate(wt):
                if not verify_plane_perturbed_zi(Hc, ctrs[bi][ai], etas[bi][ai]):
                    raise ValueError("EA cut failed perturbed-plane PD check")
            for r in range(3):
                for col in range(3):
                    sumH[r][col] = zi_add(sumH[r][col], Hc[r][col])
        if not zi_is_pd_3x3([[zi_neg(sumH[r][col]) for col in range(3)] for r in range(3)]):
            raise ValueError("EA leaf -(sum C_k) is not strictly PD")
        return "EA"

    if tp == "EI":
        if not allow_ei:
            raise ValueError("Leaf type EI forbidden in all-state-only cert")
        wt = req_word6(leaf.get("word"), "EI_word")
        p = req_herm9(leaf.get("H"), "EI_H")
        if p[0] + p[1] + p[2] >= 0:
            raise ValueError("EI leaf Tr(H) >= 0 (does not separate I_3/3)")
        H = unpack_herm_zi(p)
        for bi, ai in enumerate(wt):
            if not verify_plane_perturbed_zi(H, ctrs[bi][ai], etas[bi][ai]):
                raise ValueError("EI leaf failed perturbed-plane PD check")
        return "EI"

    raise ValueError("Forbidden or unknown 3D leaf type: " + str(tp))


def verify_3d_real_cert(cert, expected_fam, allow_ei):
    if cert.get("fam") != expected_fam:
        raise ValueError("Family mismatch in 3D real cert")
    dv = cert.get("domain_vol")
    if dv != [25, 216]:
        raise ValueError("Unexpected domain_vol in 3D real cert")
    leaves = cert.get("leaves")
    if type(leaves) is not list or len(leaves) != req_int(cert.get("n_leaves"), "n_leaves"):
        raise ValueError("n_leaves mismatch")
    boxes = [unpack_box3(lf.get("box")) for lf in leaves]
    verify_boxes_disjoint_and_vol(boxes, Fraction(25, 216))
    counts = {}
    vols = {}
    for lf, bx in zip(leaves, boxes):
        tp = verify_single_leaf_3d(expected_fam, lf, allow_ei=allow_ei)
        counts[tp] = counts.get(tp, 0) + 1
        v = (bx[0][1] - bx[0][0]) * (bx[1][1] - bx[1][0]) * (bx[2][1] - bx[2][0])
        vols[tp] = vols.get(tp, Fraction(0)) + v
    return {
        "fam": expected_fam,
        "n_leaves": len(leaves),
        "counts": counts,
        "vols": {k: str(v) for k, v in sorted(vols.items())},
    }


# ==============================================================================
# [5/5] Hostile negative controls (38 tests with positive baselines!)
# ==============================================================================
def run_negative_controls(c_h50_f3, c_h51_f3, c_nonmax, c_h50_3d):
    # Positive baselines first (proving controls are non-vacuous!)
    lf_P_50 = next(lf for lf in c_h50_3d["leaves"] if lf["type"] == "P")
    lf_EA_50 = next(lf for lf in c_h50_3d["leaves"] if lf["type"] == "EA")
    lf_EI_50 = next(lf for lf in c_h50_3d["leaves"] if lf["type"] == "EI")

    if verify_single_leaf_3d("H_5_0", lf_P_50, allow_ei=False) != "P":
        raise AssertionError("Positive baseline P_50 failed")
    if verify_single_leaf_3d("H_5_0", lf_EA_50, allow_ei=False) != "EA":
        raise AssertionError("Positive baseline EA_50 failed")
    if verify_single_leaf_3d("H_5_0", lf_EI_50, allow_ei=True) != "EI":
        raise AssertionError("Positive baseline EI_50 failed")

    U_f3_50 = u_point_f3_intervals("H_5_0")
    c_f3_50, e_f3_50 = bases_intervals_and_centers("H_5_0", U_f3_50, D_ctr=100000)
    Q50 = [tuple(w) for w in c_h50_f3["Q_words"]]
    cop50 = {tuple(t) for t in c_h50_f3["coplanar_triples"]}
    bnd50 = next(b for b in c_h50_f3["orb_bundles"] if len(b["w_cuts"]) > 0)
    verify_single_triple_bundle(bnd50, Q50, cop50, [c_f3_50], [e_f3_50])

    U_f3_51 = u_point_f3_intervals("H_5_1")
    c_f3_51, e_f3_51 = bases_intervals_and_centers("H_5_1", U_f3_51, D_ctr=100000)
    Q51 = [tuple(w) for w in c_h51_f3["Q_words"]]
    cop51 = {tuple(t) for t in c_h51_f3["coplanar_triples"]}
    qbnd51 = c_h51_f3["quad_bundles"][0]
    verify_single_quad_bundle(qbnd51, Q51, cop51, [c_f3_51], [e_f3_51])

    passed = 0

    def must_fail(name, fn, must_contain):
        nonlocal passed
        try:
            fn()
        except ValueError as exc:
            msg = str(exc)
            if must_contain not in msg:
                raise AssertionError(
                    "Control " + name + " failed with wrong reason: got '" + msg + "', expected '" + must_contain + "'"
                )
            passed += 1
            return
        raise AssertionError("Control " + name + " unexpectedly PASSED!")

    def _mut(obj, fn):
        cp = copy.deepcopy(obj)
        fn(cp)
        return cp

    # --- Strict JSON / type controls (1-6) ---
    must_fail("json_dup_key", lambda: json.loads('{"a":1,"a":2}', object_pairs_hook=_reject_dup_keys), "Duplicate JSON key")
    must_fail("json_nan", lambda: json.loads('{"a":NaN}', parse_constant=_reject_bad_const), "Forbidden JSON constant")
    must_fail("json_inf", lambda: json.loads('{"a":Infinity}', parse_constant=_reject_bad_const), "Forbidden JSON constant")
    must_fail("json_float_exact", lambda: json.loads('{"a":1.5}', parse_float=_reject_float), "Forbidden float literal")
    must_fail("strict_int_bool", lambda: req_int(True, "x"), "Expected strict int")
    must_fail("strict_int_str", lambda: req_int("3", "x"), "Expected strict int")

    # --- Illegal G_24 pruning predicates & box geometry controls (7-14) ---
    must_fail(
        "illegal_pred_H50_M10",
        lambda: verify_single_leaf_3d("H_5_0", _mut(lf_P_50, lambda d: d.__setitem__("reason", "M10<M11")), False),
        "Illegal or non-G_24",
    )
    must_fail(
        "illegal_pred_H51_M20",
        lambda: verify_single_leaf_3d("H_5_1", _mut(lf_P_50, lambda d: d.__setitem__("reason", "M20<M21")), True),
        "Illegal or non-G_24",
    )
    must_fail(
        "illegal_pred_row01",
        lambda: verify_single_leaf_3d("H_5_0", _mut(lf_P_50, lambda d: d.__setitem__("reason", "M00<M20")), False),
        "Illegal or non-G_24",
    )
    must_fail(
        "P_leaf_full_domain_fails",
        lambda: verify_single_leaf_3d(
            "H_5_0",
            _mut(lf_P_50, lambda d: d.__setitem__("box", [[0, 1, 5, 12], [0, 1, 1, 3], [0, 1, 5, 12], 1])),
            False,
        ),
        "pruning inequality does not hold",
    )
    must_fail(
        "box_out_of_bounds",
        lambda: unpack_box3([[0, 1, 6, 12], [0, 1, 1, 3], [0, 1, 5, 12], 1]),
        "out of domain bounds",
    )
    must_fail(
        "box_bad_sc",
        lambda: unpack_box3([[0, 1, 5, 12], [0, 1, 1, 3], [0, 1, 5, 12], 0]),
        "sc not in",
    )
    must_fail(
        "vol_gap_missing_leaf",
        lambda: verify_boxes_disjoint_and_vol([unpack_box3(lf["box"]) for lf in c_h50_3d["leaves"][:-1]], Fraction(25, 216)),
        "Volume sum mismatch",
    )
    must_fail(
        "box_overlap_detected",
        lambda: verify_boxes_disjoint_and_vol(
            [
                ((Fraction(0), Fraction(5, 12)), (Fraction(0), Fraction(1, 3)), (Fraction(0), Fraction(5, 12)), 1),
                ((Fraction(0), Fraction(5, 12)), (Fraction(0), Fraction(1, 3)), (Fraction(0), Fraction(5, 12)), 1),
            ],
            Fraction(25, 216),
        ),
        "Overlapping 3D boxes",
    )

    # --- EA / EI / forbidden-type 3D leaf controls (15-24) ---
    must_fail(
        "EA_empty_cuts",
        lambda: verify_single_leaf_3d("H_5_0", _mut(lf_EA_50, lambda d: d.__setitem__("cuts", [])), False),
        "missing non-empty cuts",
    )
    must_fail(
        "EA_negate_H_breaks_plane",
        lambda: verify_single_leaf_3d(
            "H_5_0", _mut(lf_EA_50, lambda d: d["cuts"][0].__setitem__(1, [-x for x in d["cuts"][0][1]])), False
        ),
        "failed perturbed-plane PD",
    )
    must_fail(
        "EA_add_pos_diag_breaks_sumPD",
        lambda: verify_single_leaf_3d(
            "H_5_0",
            _mut(
                lf_EA_50,
                lambda d: d["cuts"][0].__setitem__(
                    1, [d["cuts"][0][1][0] + 1000000, d["cuts"][0][1][1] + 1000000, d["cuts"][0][1][2] + 1000000] + d["cuts"][0][1][3:]
                ),
            ),
            False,
        ),
        "-(sum C_k) is not strictly PD",
    )
    must_fail(
        "EA_wrong_family",
        lambda: verify_single_leaf_3d("H_5_1", lf_EA_50, True),
        "failed perturbed-plane PD",
    )
    must_fail(
        "EI_forbidden_in_allstate",
        lambda: verify_single_leaf_3d("H_5_0", lf_EI_50, allow_ei=False),
        "Leaf type EI forbidden",
    )
    must_fail(
        "CI_forbidden_in_h50_3d",
        lambda: verify_single_leaf_3d("H_5_0", {"type": "CI", "box": lf_P_50["box"]}, allow_ei=True),
        "Forbidden or unknown 3D leaf type",
    )
    must_fail(
        "R_forbidden_in_closed_cert",
        lambda: verify_single_leaf_3d("H_5_0", {"type": "R", "box": lf_P_50["box"]}, allow_ei=True),
        "Forbidden or unknown 3D leaf type",
    )
    must_fail(
        "EI_pos_trace",
        lambda: verify_single_leaf_3d(
            "H_5_0",
            _mut(lf_EI_50, lambda d: d.__setitem__("H", [abs(d["H"][0]) + 100, abs(d["H"][1]) + 100, abs(d["H"][2]) + 100] + d["H"][3:])),
            True,
        ),
        "Tr(H) >= 0",
    )
    must_fail(
        "EI_negate_H_trace",
        lambda: verify_single_leaf_3d("H_5_0", _mut(lf_EI_50, lambda d: d.__setitem__("H", [-x for x in d["H"]])), True),
        "Tr(H) >= 0",
    )
    must_fail(
        "EI_bad_plane",
        lambda: verify_single_leaf_3d(
            "H_5_0", _mut(lf_EI_50, lambda d: d["H"].__setitem__(0, d["H"][0] - 1000000)), True
        ),
        "failed perturbed-plane PD",
    )

    # --- F_3 all-state triple & quad cert controls (25-33) ---
    must_fail(
        "F3_triple_corrupt_sumPD",
        lambda: verify_single_triple_bundle(
            _mut(bnd50, lambda d: d["H_tri"].__setitem__(0, d["H_tri"][0] + 10000000)),
            Q50,
            cop50,
            [c_f3_50],
            [e_f3_50],
        ),
        "not strictly PD",
    )
    must_fail(
        "F3_triple_corrupt_wcut",
        lambda: verify_single_triple_bundle(
            _mut(bnd50, lambda d: d["w_cuts"][0][1].__setitem__(0, d["w_cuts"][0][1][0] - 10000000)),
            Q50,
            cop50,
            [c_f3_50],
            [e_f3_50],
        ),
        "w_cut plane PD failed",
    )
    must_fail(
        "F3_quad_corrupt_sumPD",
        lambda: verify_single_quad_bundle(
            _mut(qbnd51, lambda d: d["H_quad"].__setitem__(0, d["H_quad"][0] + 10000000)),
            Q51,
            cop51,
            [c_f3_51],
            [e_f3_51],
        ),
        "not strictly PD",
    )
    must_fail(
        "F3_h50_drop_orb_bundle",
        lambda: verify_f3_allstate_cert(_mut(c_h50_f3, lambda d: d.__setitem__("orb_bundles", d["orb_bundles"][:-1])), "H_5_0"),
        "do not cover all C_5 triple orbits",
    )
    must_fail(
        "F3_wrong_fam",
        lambda: verify_f3_allstate_cert(c_h50_f3, "H_5_1"),
        "Family mismatch",
    )
    must_fail(
        "F3_4d_box_shifted_off_F3",
        lambda: verify_f3_allstate_cert(
            _mut(c_h50_f3, lambda d: d["allstate_4d_box"].__setitem__("center_num", [1000000, 3178372, 4142136])),
            "H_5_0",
        ),
        "does not strictly contain F_3 t1",
    )
    must_fail(
        "F3_corrupt_Q_word",
        lambda: verify_f3_allstate_cert(
            _mut(c_h50_f3, lambda d: d["Q_words"][0].__setitem__(0, (d["Q_words"][0][0] + 1) % 3)),
            "H_5_0",
        ),
        "does not match C_5-orbit reconstruction",
    )
    must_fail(
        "F3_h51_drop_quad_bundle",
        lambda: verify_f3_allstate_cert(_mut(c_h51_f3, lambda d: d.__setitem__("quad_bundles", [])), "H_5_1"),
        "Uncertified surviving quad",
    )
    must_fail(
        "F3_h50_missing_coplanar",
        lambda: verify_noncoplanar_rays_on_box(c_f3_50, e_f3_50, set()),
        "potentially coplanar",
    )

    # --- Non-maximal witness controls (34-39) ---
    must_fail(
        "nonmax_corrupt_U_unitarity",
        lambda: verify_nonmax_witness_cert(_mut(c_nonmax, lambda d: d["U_int"][0][0].__setitem__(0, d["U_int"][0][0][0] + 1))),
        "Non-unitary U_int",
    )
    must_fail(
        "nonmax_corrupt_noI_trace",
        lambda: verify_nonmax_witness_cert(_mut(c_nonmax, lambda d: d["no_I3_H"].__setitem__(0, 100000000))),
        "trace is not strictly negative",
    )
    must_fail(
        "nonmax_corrupt_G0_sum",
        lambda: verify_nonmax_witness_cert(_mut(c_nonmax, lambda d: d.__setitem__("G0_diag", [3, 3, 5]))),
        "Invalid diagonal density matrix",
    )
    must_fail(
        "nonmax_corrupt_clique_sep_tr",
        lambda: verify_nonmax_witness_cert(
            _mut(
                c_nonmax,
                lambda d: d["clique_seps"][0].__setitem__(
                    2, [abs(d["clique_seps"][0][2][0]) + 100, abs(d["clique_seps"][0][2][1]) + 100, abs(d["clique_seps"][0][2][2]) + 100] + d["clique_seps"][0][2][3:]
                ),
            )
        ),
        "Tr(H G_0) >= 0",
    )
    must_fail(
        "nonmax_corrupt_clique_sep_plane_or_line",
        lambda: verify_nonmax_witness_cert(
            _mut(
                c_nonmax,
                lambda d: d["clique_seps"][0][2].__setitem__(0, d["clique_seps"][0][2][0] - 10000000),
            )
        ),
        "PD failed",
    )
    must_fail(
        "nonmax_drop_clique_pair",
        lambda: verify_nonmax_witness_cert(_mut(c_nonmax, lambda d: d.__setitem__("clique_seps", d["clique_seps"][:-1]))),
        "Incomplete pair separator list",
    )

    if passed < 36:
        raise AssertionError("Expected >= 36 negative controls, got " + str(passed))
    return passed


# ==============================================================================
# Main verification entry point
# ==============================================================================
def main():
    t0 = time.monotonic()
    print("=== Round 11 Line 3 (order5_m6) Zero-Float Exact Verifier ===", flush=True)

    # [1/5] Algebraic enclosures, G_24 domains, Thm S2
    s1 = verify_g24_and_thm_s2()
    print("[1/5] PASS: Algebraic enclosures (D=10^12), G_24 domains (vol=25/216 = 25/432/sign), Thm S2 Z-poly identity", flush=True)

    # [2/5] Exact ALL-STATE F_3 & 4D-box certs for H_5_0 and H_5_1
    p_h50_f3 = os.path.join(CERTS_DIR, "cert_h50_f3_allstate_r11.json.gz")
    p_h51_f3 = os.path.join(CERTS_DIR, "cert_h51_f3_allstate_r11.json.gz")
    c_h50_f3 = load_exact_json_gz(p_h50_f3)
    c_h51_f3 = load_exact_json_gz(p_h51_f3)
    r_h50_f3 = verify_f3_allstate_cert(c_h50_f3, "H_5_0")
    r_h51_f3 = verify_f3_allstate_cert(c_h51_f3, "H_5_1")
    print(
        "[2/5] PASS: ALL-STATE F_3 + 4D-box certs:"
        + " H_5_0(Q" + str(r_h50_f3["Q_size"]) + ", " + str(r_h50_f3["n_certified_triple_orbits"]) + " tri + "
        + str(r_h50_f3["n_certified_quad_orbits"]) + " quad, max_cov7=" + str(r_h50_f3["max_cov_by_7"])
        + ", rho=" + r_h50_f3["rho_4d_box"] + ");"
        + " H_5_1(Q" + str(r_h51_f3["Q_size"]) + ", " + str(r_h51_f3["n_certified_triple_orbits"]) + " tri + "
        + str(r_h51_f3["n_certified_quad_orbits"]) + " quad, max_cov7=" + str(r_h51_f3["max_cov_by_7"])
        + ", rho=" + r_h51_f3["rho_4d_box"] + ")",
        flush=True,
    )

    # [3/5] Non-maximal-only witness H_5_0(U_{Qi,2021})
    p_nonmax = os.path.join(CERTS_DIR, "cert_h50_nonmax_witness_r11.json.gz")
    c_nonmax = load_exact_json_gz(p_nonmax)
    r_nonmax = verify_nonmax_witness_cert(c_nonmax)
    print(
        "[3/5] PASS: H_5_0(U_Qi_2021) nonmax witness: exact Z[i] unitarity (den="
        + str(r_nonmax["U_den"]) + "), Tr(H_noI)=" + str(r_nonmax["Tr_H_noI"])
        + "<0 (I_3/3 not in W_C), " + str(r_nonmax["clique_size"]) + "-clique ("
        + str(r_nonmax["n_pairs"]) + " pairs) at diag(3,3,4)/10",
        flush=True,
    )

    # [4/5] H_5_0 100% 3D real O(3) closure (0 CI leaves: P + EA all-state + EI I_3/3 not in W_C)
    p_h50_3d = os.path.join(CERTS_DIR, "cert_h50_3d_real_allstate_r11.json.gz")
    c_h50_3d = load_exact_json_gz(p_h50_3d)
    r_h50_3d = verify_3d_real_cert(c_h50_3d, "H_5_0", allow_ei=True)
    print(
        "[4/5] PASS: H_5_0 3D real O(3) 100.000% closure (0 CI): "
        + str(r_h50_3d["n_leaves"]) + " leaves " + str(r_h50_3d["counts"])
        + " vols=" + str(r_h50_3d["vols"]) + " (tot=25/216)",
        flush=True,
    )

    # [5/5] Reconcile Phase A scan + summary JSON + hostile negative controls
    p_scan = os.path.join(RESULTS_DIR, "phaseA_order5_scan_r11.json")
    scan = load_decimal_json(p_scan)
    if req_int(scan.get("n_alarms"), "scan_alarms") != 0 or scan.get("all_alarms") != []:
        raise ValueError("Phase A scan reported nonzero alarms!")
    sbf = scan.get("summary_by_fam", {})
    tot_pts = 0
    for fam in ("H_5_0", "H_5_1"):
        cnts = sbf.get(fam, {}).get("counts", {})
        tot_pts += req_int(cnts.get("total"), "fam_total")
        if req_int(cnts.get("alarms"), "fam_alarms") != 0:
            raise ValueError("Phase A family alarms nonzero for " + fam)
    if tot_pts != 1658:
        raise ValueError("Phase A total point count mismatch: " + str(tot_pts))
    nm_runs = scan.get("clique_min_opt", [])
    if type(nm_runs) is not list or len(nm_runs) != 6:
        raise ValueError("Phase A clique_min_opt count mismatch")
    for r in nm_runs:
        fc = r.get("full_check")
        if fc is not None and (fc.get("alarm") or not fc.get("excluded_K7")):
            raise ValueError("Phase A NM run full_check failed!")

    p_sum = os.path.join(RESULTS_DIR, "order5_m6_summary_r11.json")
    summary = load_decimal_json(p_sum)
    if req_int(summary.get("alarms"), "summary_alarms") != 0:
        raise ValueError("Summary reported nonzero alarms!")
    cert_paths = {
        "cert_h50_f3_allstate_r11.json.gz": p_h50_f3,
        "cert_h51_f3_allstate_r11.json.gz": p_h51_f3,
        "cert_h50_nonmax_witness_r11.json.gz": p_nonmax,
        "cert_h50_3d_real_allstate_r11.json.gz": p_h50_3d,
    }
    rec_certs = summary.get("certs", {})
    if set(rec_certs.keys()) != set(cert_paths.keys()):
        raise ValueError("Summary cert key set mismatch")
    for cname, cpath in cert_paths.items():
        if rec_certs[cname].get("sha256") != sha256_file(cpath):
            raise ValueError("Summary SHA-256 mismatch for " + cname)
        if req_int(rec_certs[cname].get("bytes"), "cert_bytes") != os.path.getsize(cpath):
            raise ValueError("Summary byte size mismatch for " + cname)

    n_ctrl = run_negative_controls(c_h50_f3, c_h51_f3, c_nonmax, c_h50_3d)
    dt_ms = int((time.monotonic() - t0) * 1000)
    print(
        "[5/5] PASS: Phase A (1658 configs + 6 NM runs, 0 alarms) & summary reconciled; "
        + str(n_ctrl) + "/" + str(n_ctrl) + " non-vacuous negative controls PASSED! ("
        + str(dt_ms) + " ms)",
        flush=True,
    )
    if s1["G_sym_order"] != 24:
        raise AssertionError("Unexpected G_sym_order")


if __name__ == "__main__":
    main()
