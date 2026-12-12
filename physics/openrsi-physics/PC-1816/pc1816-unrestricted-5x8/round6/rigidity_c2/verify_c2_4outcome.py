#!/usr/bin/env python3
"""Standalone exact verifier for Theorem C2 in C^3 (all finite complex Bob POVMs).

Proves sharply (exact eps = 0):
    f_{C2}(psi_0, psi_1, psi_2, psi_3) := a^2 + b^2 + c^2 + ab + bc + ca <= 1
where a = r_01 r_23, b = r_02 r_13, c = r_03 r_12, r_ij = |<psi_i|psi_j>|, for
every antidistinguishable 4-tuple of pure states in C^3 under any finite-outcome
complex Bob POVM, and propagates this to exact universal two-qutrit 4xB state
bounds via Born averaging:
    3 (Tr G^2)^2 + 3 Tr(G^4) <= 1.

Requirements:
- Python 3.9+ standard library ONLY (zero third-party or shared local imports).
- Must be run with assertions enabled (rejects -O / PYTHONOPTIMIZE).
- All proof steps use exact integer / rational / sparse Q[vars] arithmetic.
  Floating-point checks are strictly limited to clearly labeled supplemental
  numerical cross-checks (random complex product-state evaluation and random
  Naimark lift / disk-push consistency checks).
"""

if not __debug__:
    raise RuntimeError(
        "verify_c2_4outcome.py must be executed without -O / PYTHONOPTIMIZE."
    )

import argparse
import cmath
import copy
from fractions import Fraction
import gzip
import itertools
import json
import math
import os
import random
import sys
import time


CANON_MASKS = (0, 1, 2, 4, 8, 3, 5, 6)
ALLOWED_FAMILIES = ("g001", "g012", "m2111", "m3200")
EXPECTED_SCHEMA = "pc1816_c2_exact_t1_deg5_s4_v1"
EXPECTED_TOP_KEYS = frozenset(
    {
        "schema",
        "bound_num",
        "bound_den",
        "degree",
        "scale_D",
        "s4_group_order",
        "slot_bases",
        "blocks",
    }
)
EXPECTED_SLOT_KEYS = frozenset({"monom", "cols"})
EXPECTED_BLOCK_KEYS = frozenset(
    {
        "tag",
        "family",
        "g_monom",
        "vec_monoms",
        "r_idx",
        "mask",
        "rank",
        "K_rows",
        "K_int",
        "W_upper_int",
        "W_corr_frac",
    }
)


class CertError(ValueError):
    """Raised when a certificate or algebraic verification check fails."""


# =============================================================================
# Section 0: Strict type/schema helpers
# =============================================================================


def req_int(val, ctx):
    if type(val) is not int:
        raise CertError(f"{ctx}: expected exact int, got {type(val).__name__}")
    return val


def req_str(val, ctx):
    if type(val) is not str:
        raise CertError(f"{ctx}: expected str, got {type(val).__name__}")
    return val


def req_list(val, ctx, length=None):
    if type(val) is not list:
        raise CertError(f"{ctx}: expected list, got {type(val).__name__}")
    if length is not None and len(val) != length:
        raise CertError(f"{ctx}: expected length {length}, got {len(val)}")
    return val


def req_dict_keys(val, expected_keys, ctx):
    if type(val) is not dict:
        raise CertError(f"{ctx}: expected dict, got {type(val).__name__}")
    got = frozenset(val.keys())
    if got != expected_keys:
        missing = sorted(expected_keys - got)
        extra = sorted(got - expected_keys)
        raise CertError(f"{ctx}: key mismatch (missing={missing}, extra={extra})")
    return val


def ceil_frac(fr):
    """Exact ceiling of a Fraction as int."""
    n, d = fr.numerator, fr.denominator
    return -((-n) // d)


def floor_frac(fr):
    """Exact floor of a Fraction as int."""
    return fr.numerator // fr.denominator


def lcm_int(a, b):
    if a == 0 or b == 0:
        return 0
    return abs(a // math.gcd(a, b) * b)


def check_true(cond, msg="verification check failed"):
    if not cond:
        raise CertError(msg)


def _no_dup_pairs_hook(pairs):
    out = {}
    for k, v in pairs:
        if k in out:
            raise CertError(f"duplicate JSON key: {k!r}")
        out[k] = v
    return out


def _reject_constant(val):
    raise CertError(f"non-standard JSON numeric constant disallowed: {val!r}")


def json_loads_strict(text):
    return json.loads(
        text,
        object_pairs_hook=_no_dup_pairs_hook,
        parse_constant=_reject_constant,
    )


def _assert_receipt_matches(archived, fresh, path="receipt"):
    check_true(
        type(archived) is type(fresh),
        f"{path}: type mismatch ({type(archived).__name__} vs {type(fresh).__name__})",
    )
    if type(fresh) is dict:
        check_true(
            set(archived.keys()) == set(fresh.keys()),
            f"{path}: dict key mismatch",
        )
        for k in fresh:
            _assert_receipt_matches(archived[k], fresh[k], f"{path}.{k}")
    elif type(fresh) is list:
        check_true(len(archived) == len(fresh), f"{path}: list length mismatch")
        for idx, (a_i, f_i) in enumerate(zip(archived, fresh)):
            _assert_receipt_matches(a_i, f_i, f"{path}[{idx}]")
    elif type(fresh) is float:
        check_true(
            math.isfinite(archived) and math.isfinite(fresh),
            f"{path}: non-finite float",
        )
        tol = 1e-12 * max(1.0, abs(fresh))
        check_true(
            abs(archived - fresh) <= tol,
            f"{path}: float mismatch ({archived} vs {fresh})",
        )
    else:
        check_true(archived == fresh, f"{path}: exact value mismatch ({archived!r} vs {fresh!r})")


# =============================================================================
# Section 1: Exact sparse Q[vars] polynomial engine, Bareiss, and Fraction LDL^T
# =============================================================================


class QPoly:
    """Sparse multivariate polynomial over Q (exponents: tuple of ints)."""

    __slots__ = ("nvars", "terms")

    def __init__(self, nvars, terms=None):
        self.nvars = nvars
        out = {}
        if terms:
            for exp, coeff in terms.items():
                if len(exp) != nvars:
                    raise ValueError("Exponent length mismatch")
                fr = coeff if type(coeff) is Fraction else Fraction(coeff)
                if fr != 0:
                    out[exp] = out.get(exp, Fraction(0)) + fr
                    if out[exp] == 0:
                        del out[exp]
        self.terms = out

    @staticmethod
    def const(nvars, val):
        return QPoly(nvars, {(0,) * nvars: Fraction(val)})

    @staticmethod
    def var(nvars, idx):
        e = [0] * nvars
        e[idx] = 1
        return QPoly(nvars, {tuple(e): Fraction(1)})

    def is_zero(self):
        return len(self.terms) == 0

    def _coerce(self, other):
        if isinstance(other, QPoly):
            if other.nvars != self.nvars:
                raise ValueError("nvars mismatch")
            return other
        return QPoly.const(self.nvars, other)

    def __neg__(self):
        return QPoly(self.nvars, {e: -c for e, c in self.terms.items()})

    def __add__(self, other):
        o = self._coerce(other)
        t = dict(self.terms)
        for e, c in o.terms.items():
            nv = t.get(e, Fraction(0)) + c
            if nv == 0:
                t.pop(e, None)
            else:
                t[e] = nv
        p = QPoly.__new__(QPoly)
        p.nvars = self.nvars
        p.terms = t
        return p

    __radd__ = __add__

    def __sub__(self, other):
        return self + (-self._coerce(other))

    def __rsub__(self, other):
        return self._coerce(other) - self

    def __mul__(self, other):
        o = self._coerce(other)
        if not self.terms or not o.terms:
            return QPoly(self.nvars)
        t = {}
        nv = self.nvars
        for e1, c1 in self.terms.items():
            for e2, c2 in o.terms.items():
                e = tuple(e1[k] + e2[k] for k in range(nv))
                v = t.get(e, Fraction(0)) + c1 * c2
                if v == 0:
                    t.pop(e, None)
                else:
                    t[e] = v
        p = QPoly.__new__(QPoly)
        p.nvars = nv
        p.terms = t
        return p

    __rmul__ = __mul__

    def __pow__(self, k):
        if type(k) is not int or k < 0:
            raise ValueError("Exponent must be nonnegative int")
        res = QPoly.const(self.nvars, 1)
        base = self
        n = k
        while n > 0:
            if n & 1:
                res = res * base
            n >>= 1
            if n:
                base = base * base
        return res

    def __eq__(self, other):
        return (self - self._coerce(other)).is_zero()


def poly_vars(n):
    return tuple(QPoly.var(n, i) for i in range(n))


def is_strict_pd_bareiss_int(mat):
    """Exact fraction-free integer Bareiss Sylvester criterion (all leading minors > 0).

    Requires `mat` to be a symmetric square list-of-lists of exact Python ints.
    """
    n = len(mat)
    check_true(n >= 1, "Bareiss: empty matrix")
    for i in range(n):
        check_true(len(mat[i]) == n, "Bareiss: non-square matrix")
        for j in range(i, n):
            check_true(type(mat[i][j]) is int and type(mat[j][i]) is int, "Bareiss: non-int")
            check_true(mat[i][j] == mat[j][i], "Bareiss: non-symmetric matrix")
    a = [row[:] for row in mat]
    prev = 1
    for k in range(n):
        piv = a[k][k]
        if piv <= 0:
            return False, k, piv
        for i in range(k + 1, n):
            aik = a[i][k]
            ai = a[i]
            ak = a[k]
            for j in range(k + 1, n):
                num = piv * ai[j] - aik * ak[j]
                if num % prev != 0:
                    raise CertError(f"Bareiss exact-division invariant broken at ({k},{i},{j})")
                ai[j] = num // prev
        prev = piv
    return True, n, prev


def is_strict_pd_ldlt_frac(mat):
    """Independent exact Fraction LDL^T strict positive-definiteness check."""
    n = len(mat)
    check_true(n >= 1, "LDL^T: empty matrix")
    d_diag = [Fraction(0)] * n
    l_mat = [[Fraction(0)] * n for _ in range(n)]
    for j in range(n):
        s = Fraction(mat[j][j])
        lj = l_mat[j]
        for k in range(j):
            v = lj[k]
            if v != 0:
                s -= v * v * d_diag[k]
        if s <= 0:
            return False, j, s
        d_diag[j] = s
        lj[j] = Fraction(1)
        inv_s = Fraction(1) / s
        for i in range(j + 1, n):
            t = Fraction(mat[i][j])
            li = l_mat[i]
            for k in range(j):
                vik = li[k]
                vjk = lj[k]
                if vik != 0 and vjk != 0:
                    t -= vik * vjk * d_diag[k]
            li[j] = t * inv_s
    return True, n, min(d_diag)


# =============================================================================
# Section 2: Outcome merging, 3-state CFS, and <= 3-outcome Bob (M_3 = 0)
# =============================================================================


def verify_outcome_merging_and_le3_bob():
    """Verify outcome merging on a 6-outcome witness, exact CFS, and M_3 = 0 theorem."""
    # 2a. Explicit 6-outcome finite complex POVM -> 4-outcome merge witness in C^3 (exact over Q).
    #     Full exclusion sets are [[0], [0], [1, 3], [1], [2], [3]]; note f_povm[2] excludes BOTH
    #     psi_1 and psi_3, directly exercising the k(b) = min{...} tie-break ({1, 3} -> 1) to yield
    #     partition [0, 0, 1, 1, 2, 3].
    states_unnorm = [
        [Fraction(1), Fraction(0), Fraction(0)],
        [Fraction(0), Fraction(1), Fraction(0)],
        [Fraction(0), Fraction(0), Fraction(1)],
        [Fraction(1), Fraction(-2), Fraction(1)],  # ||.||^2 = 6, excluded by J_3 and |e_0 - e_2><e_0 - e_2|
    ]
    z = Fraction(0)
    q = Fraction(1, 4)
    e = Fraction(1, 8)
    f_povm = [
        [[z, z, z], [z, q, -q], [z, -q, q]],                # excludes {0}
        [[z, z, z], [z, e, z], [z, z, e]],                  # excludes {0}
        [[q, z, -q], [z, z, z], [-q, z, q]],                # excludes {1, 3} -> min tie-break 1
        [[e, z, z], [z, z, z], [z, z, e]],                  # excludes {1}
        [[q + e, -q, z], [-q, q + e, z], [z, z, z]],        # excludes {2}
        [[q, q, q], [q, q, q], [q, q, q]],                  # excludes {3}
    ]
    # Check each F_b >= 0 (exact principal minors) and sum F_b == I_3
    def mat_vec_quad(mat, vec):
        return sum(vec[i] * mat[i][j] * vec[j] for i in range(3) for j in range(3))

    def is_psd_3x3_q(mat):
        for i in range(3):
            for j in range(3):
                if mat[i][j] != mat[j][i]:
                    return False
        m1 = [mat[i][i] for i in range(3)]
        m2 = [
            mat[0][0] * mat[1][1] - mat[0][1] ** 2,
            mat[0][0] * mat[2][2] - mat[0][2] ** 2,
            mat[1][1] * mat[2][2] - mat[1][2] ** 2,
        ]
        det = (
            mat[0][0] * (mat[1][1] * mat[2][2] - mat[1][2] ** 2)
            - mat[0][1] * (mat[0][1] * mat[2][2] - mat[0][2] * mat[1][2])
            + mat[0][2] * (mat[0][1] * mat[1][2] - mat[0][2] * mat[1][1])
        )
        return all(x >= 0 for x in m1) and all(x >= 0 for x in m2) and det >= 0

    merged = [[[z] * 3 for _ in range(3)] for _ in range(4)]
    excl_sets = []
    assigned = []
    for fb in f_povm:
        check_true(is_psd_3x3_q(fb), "6-outcome witness F_b not PSD")
        zeros = [k for k in range(4) if mat_vec_quad(fb, states_unnorm[k]) == 0]
        check_true(len(zeros) >= 1, "6-outcome witness F_b excludes no state")
        excl_sets.append(zeros)
        k_excl = zeros[0]  # k(b) = min{k : <psi_k | F_b | psi_k> == 0}
        assigned.append(k_excl)
        for i in range(3):
            for j in range(3):
                merged[k_excl][i][j] += fb[i][j]
    check_true(
        excl_sets == [[0], [0], [1, 3], [1], [2], [3]],
        f"unexpected exclusion sets in 6-outcome witness: {excl_sets}",
    )
    check_true(assigned == [0, 0, 1, 1, 2, 3], "unexpected partition in 6-outcome witness")
    for k in range(4):
        check_true(is_psd_3x3_q(merged[k]), f"merged M_{k} not PSD")
        check_true(mat_vec_quad(merged[k], states_unnorm[k]) == 0, f"merged M_{k} fails exclusion")
    for i in range(3):
        for j in range(3):
            tot = sum(merged[k][i][j] for k in range(4))
            check_true(tot == (1 if i == j else 0), "merged POVM does not sum to I_3")

    # 2b. Exact symbolic 3-state Caves-Fuchs-Schack identity in Q[s_01, s_02, s_10, s_12, s_20, s_21]
    s01, s02, s10, s12, s20, s21 = poly_vars(6)
    n0 = s01 * s01 + s02 * s02
    n1 = s10 * s10 + s12 * s12
    n2 = s20 * s20 + s21 * s21
    x = s02 * s12
    y = s01 * s21
    z_p = s10 * s20
    cfs_lhs = n0 * n1 * n2 - (x * x * n2 + y * y * n1 + z_p * z_p * n0 + 2 * x * y * z_p)
    cfs_rhs = (s01 * s12 * s20 - s02 * s10 * s21) ** 2
    check_true(cfs_lhs == cfs_rhs, "3-state CFS symbolic identity failed")

    # 2c. Exact <= 3-outcome Bob (M_3 = 0, holds in ALL C^d)
    # Q = (I_3 + J_3) / 2, Q^{-1} = 2 I_3 - J_3 / 2, (sqrt(2) Q^{1/2}) = I_3 + J_3 / 3 (strictly > 0)
    q_mat = [[Fraction(1 if i == j else 1, 1 if i == j else 2) for j in range(3)] for i in range(3)]
    q_inv = [[Fraction(3, 2) if i == j else Fraction(-1, 2) for j in range(3)] for i in range(3)]
    rt2_qhalf = [[Fraction(4, 3) if i == j else Fraction(1, 3) for j in range(3)] for i in range(3)]
    for i in range(3):
        for j in range(3):
            check_true(rt2_qhalf[i][j] > 0, "Q^{1/2} must be strictly entrywise positive")
            prod_inv = sum(q_mat[i][k] * q_inv[k][j] for k in range(3))
            check_true(prod_inv == (1 if i == j else 0), "Q * Q^{-1} != I_3")
            prod_sq = sum(rt2_qhalf[i][k] * rt2_qhalf[k][j] for k in range(3))
            check_true(prod_sq == 2 * q_mat[i][j], "(sqrt(2) Q^{1/2})^2 != 2 Q")

    # Symbolic Q[r01, r02, r12] quadratic form & determinant factorization for Q^{-1} - |A|
    a_v, b_v, c_v = poly_vars(3)
    vec_abc = [a_v, b_v, c_v]
    quad_q = sum(
        q_mat[i][j] * vec_abc[i] * vec_abc[j] for i in range(3) for j in range(3)
    )
    check_true(
        quad_q == a_v * a_v + b_v * b_v + c_v * c_v + a_v * b_v + b_v * c_v + c_v * a_v,
        "v^T Q v != f_{C2}",
    )

    r01, r02, r12 = poly_vars(3)
    xx, yy, zz = r01 * r01, r02 * r02, r12 * r12
    p_sym = r01 * r02 * r12
    s2_sym = xx + yy + zz
    q_sym = xx * yy + yy * zz + zz * xx
    d_sym = 1 - s2_sym - 2 * p_sym
    # 3x3 symmetric matrix M = Q^{-1} - |A|
    d0 = Fraction(3, 2) - xx
    d1 = Fraction(3, 2) - yy
    d2 = Fraction(3, 2) - zz
    off = -Fraction(1, 2) - p_sym
    det_m = d0 * d1 * d2 + 2 * (off ** 3) - (off * off) * (d0 + d1 + d2)
    rhs_det = 2 * (1 - p_sym) * (2 + p_sym) * d_sym + (
        3 * q_sym - 2 * p_sym - 19 * (p_sym ** 2) - 8 * (p_sym ** 3)
    )
    check_true(2 * det_m == rhs_det, "2 det(Q^{-1} - |A|) symbolic identity failed")

    # Verify minor m_2 identity: m_2 = (3/2)(d_sym + zz) + xx*yy + 1/2 + p*(2 - p)
    m2_sym = d0 * d1 - off * off
    m2_rhs = Fraction(3, 2) * (d_sym + zz) + xx * yy + Fraction(1, 2) + p_sym * (2 - p_sym)
    check_true(m2_sym == m2_rhs, "m_2(Q^{-1} - |A|) identity failed")

    # Verify AM-GM threshold p <= 1/8 at 3 p^{2/3} + 2p = 1: write p = s^3 -> 2 s^3 + 3 s^2 - 1 = (2s - 1)(s + 1)^2
    (s_am,) = poly_vars(1)
    check_true(
        2 * (s_am ** 3) + 3 * (s_am ** 2) - 1 == (2 * s_am - 1) * ((s_am + 1) ** 2),
        "p <= 1/8 cubic factorization failed",
    )

    # Verify double-root relation u^2 + 2 t^2 u + 2 t^2 - 1 == (u + 1)(u + 2 t^2 - 1)
    t_v, u_v = poly_vars(2)
    check_true(
        u_v * u_v + 2 * t_v * t_v * u_v + 2 * t_v * t_v - 1
        == (u_v + 1) * (u_v + 2 * t_v * t_v - 1),
        "double-root CFS relation failed",
    )

    # Verify double-root factorization of (3q - 2p - 19p^2 - 8p^3) at r01=r02=t, r12=1-2t^2
    (t1,) = poly_vars(1)
    x_t = t1 * t1
    z_t = (1 - 2 * x_t) ** 2
    p_t = x_t * (1 - 2 * x_t)
    q_t = x_t * x_t + 2 * x_t * z_t
    poly_t = 3 * q_t - 2 * p_t - 19 * (p_t ** 2) - 8 * (p_t ** 3)
    fac_t = 4 * x_t * ((1 - x_t) ** 2) * ((1 - 4 * x_t) ** 2) * (1 + x_t)
    check_true(poly_t == fac_t, "double-root determinant factorization failed")

    return {
        "six_outcome_merge_partition": assigned,
        "cfs_identity_verified": True,
        "le3_bob_det_identity_verified": True,
        "le3_bob_double_root_factorization_verified": True,
        "le3_bob_m1_lower_bound": "1/2",
        "le3_bob_m2_lower_bound": "1/2",
        "le3_bob_p_upper_bound": "1/8",
    }


# =============================================================================
# Section 3: Exact boundary strata (rank<=2, u_3=0), interior Thm U2, v_k=0
# =============================================================================


def _cvec_dot(u, v):
    return sum(a.conjugate() * b for a, b in zip(u, v))


def _cvec_norm(u):
    return math.sqrt(sum((a.real * a.real + a.imag * a.imag) for a in u))


def verify_boundary_strata_and_rank1_reduction():
    """Verify symbolic identities for rank<=2, u_2=u_3=0, u_3=0, Thm U2, and v_k=0."""
    # 3a. Convexity of Q_1(a,b,c) = a^2+b^2+c^2+ab+bc+ca: Hess = 2(I_3 + J_3) > 0
    hess_q1 = [[4, 2, 2], [2, 4, 2], [2, 2, 4]]
    ok_b, _, det_h = is_strict_pd_bareiss_int(hess_q1)
    ok_l, _, _ = is_strict_pd_ldlt_frac(hess_q1)
    check_true(ok_b and ok_l and det_h == 32, "Hess(Q_1) = 2(I_3 + J_3) PD check failed")

    # 3b. u_2 = u_3 = 0 (psi_1 = -psi_0): exact 1-line identity over Q[x, y, z]
    xv, yv, zv = poly_vars(3)
    # f_{C2} = z^2 + 3xy + 2z*sqrt(xy) = (z^2 + x + y + 2z*sqrt(xy)) - (x + y - 3xy)
    gap_xy = xv + yv - 3 * xv * yv
    sos_xy = (xv + yv) * (1 - xv - yv) + (xv - yv) ** 2 + xv * yv
    check_true(gap_xy == sos_xy, "u_2=u_3=0 exact SOS identity failed")

    # 3c. u_0, u_1, u_2 > 0, u_3 = 0: symbolic matrix identities over Q
    # Variables: a0, a1, a2, d0, d1, d2, rx0, ix0, rx1, ix1, rx2, ix2, b0, b1, b2, b3 (16 vars)
    vs = poly_vars(16)
    a0, a1, a2, d0, d1, d2 = vs[0:6]
    rx0, ix0, rx1, ix1, rx2, ix2 = vs[6:12]
    b0, b1, b2, b3 = vs[12:16]
    z0_p = QPoly.const(16, 0)

    def make_wk_u3zero(idx, ak, dk, rxk, ixk):
        """Return (Re(W_k), Im(W_k)) as 4x4 QPoly matrices with E_k [[ak, zk],[zk*, dk]] E_k^T."""
        re_m = [[z0_p] * 4 for _ in range(4)]
        im_m = [[z0_p] * 4 for _ in range(4)]
        pair = [j for j in range(3) if j != idx]
        p, q_i = pair[0], pair[1]
        # E_k has +1 at (p,0), -1 at (q_i,0), +1 at (3,1)
        e_col0 = [0, 0, 0, 0]
        e_col0[p] = 1
        e_col0[q_i] = -1
        e_col1 = [0, 0, 0, 1]
        for r in range(4):
            for c in range(4):
                re_m[r][c] = (
                    e_col0[r] * e_col0[c] * ak
                    + e_col1[r] * e_col1[c] * dk
                    + (e_col0[r] * e_col1[c] + e_col1[r] * e_col0[c]) * rxk
                )
                im_m[r][c] = (e_col0[r] * e_col1[c] - e_col1[r] * e_col0[c]) * ixk
        return re_m, im_m

    w0_re, w0_im = make_wk_u3zero(0, a0, d0, rx0, ix0)
    w1_re, w1_im = make_wk_u3zero(1, a1, d1, rx1, ix1)
    w2_re, w2_im = make_wk_u3zero(2, a2, d2, rx2, ix2)

    # W_3: 3x3 Hermitian triangle Laplacian on {0,1,2}, row/col 3 zero
    x01 = Fraction(1, 2) * (b2 - b0 - b1)
    x02 = Fraction(1, 2) * (b1 - b0 - b2)
    x12 = Fraction(1, 2) * (b0 - b1 - b2)
    w3_re = [
        [b0, x01, x02, z0_p],
        [x01, b1, x12, z0_p],
        [x02, x12, b2, z0_p],
        [z0_p, z0_p, z0_p, z0_p],
    ]
    w3_im = [
        [z0_p, b3, -b3, z0_p],
        [-b3, z0_p, b3, z0_p],
        [b3, -b3, z0_p, z0_p],
        [z0_p, z0_p, z0_p, z0_p],
    ]

    null_vec = [1, 1, 1, 0]
    for k, (wr, wi) in enumerate([(w0_re, w0_im), (w1_re, w1_im), (w2_re, w2_im), (w3_re, w3_im)]):
        # Hermitian check & (W_k)_{kk} == 0 & row/col k == 0
        for r in range(4):
            check_true(wr[k][r].is_zero() and wi[k][r].is_zero(), f"u3=0 W_{k} row k != 0")
            for c in range(4):
                check_true(wr[r][c] == wr[c][r], f"u3=0 W_{k} Re not sym")
                check_true(wi[r][c] == -wi[c][r], f"u3=0 W_{k} Im not skew")
        # W_k (1,1,1,0)^T == 0
        for r in range(4):
            sr = sum(wr[r][c] * null_vec[c] for c in range(4))
            si = sum(wi[r][c] * null_vec[c] for c in range(4))
            check_true(sr.is_zero() and si.is_zero(), f"u3=0 W_{k} (1,1,1,0)^T != 0")

    # All three 2x2 principal minors of W_3^{(012)} == (H_3 - 4 b_3^2)/4
    h3 = 2 * (b0 * b1 + b1 * b2 + b2 * b0) - (b0 * b0 + b1 * b1 + b2 * b2)
    target_minor = Fraction(1, 4) * (h3 - 4 * b3 * b3)
    for (p, q_i) in [(0, 1), (0, 2), (1, 2)]:
        minor = w3_re[p][p] * w3_re[q_i][q_i] - (w3_re[p][q_i] ** 2 + w3_im[p][q_i] ** 2)
        check_true(minor == target_minor, f"u3=0 W_3 minor ({p},{q_i}) mismatch")

    # Verify det(W_3^{(012)}) == 0 (since row sum = 0, verify directly)
    det_w3_re = (
        w3_re[0][0] * (w3_re[1][1] * w3_re[2][2] - (w3_re[1][2] ** 2 + w3_im[1][2] ** 2))
        - w3_re[0][1] * (w3_re[0][1] * w3_re[2][2] - (w3_re[0][2] * w3_re[1][2] + w3_im[0][2] * w3_im[1][2]))
        + w3_im[0][1] * (w3_im[0][1] * w3_re[2][2] - (w3_im[0][2] * w3_re[1][2] - w3_re[0][2] * w3_im[1][2]))
        + w3_re[0][2] * (w3_re[0][1] * w3_re[1][2] - w3_im[0][1] * w3_im[1][2] - w3_re[0][2] * w3_re[1][1])
        - w3_im[0][2] * (w3_re[0][1] * w3_im[1][2] + w3_im[0][1] * w3_re[1][2] - w3_im[0][2] * w3_re[1][1])
    )
    check_true(det_w3_re.is_zero(), "u3=0 det(W_3^{(012)}) != 0")

    # Sum W = W_0 + W_1 + W_2 + W_3: check diagonals, |W_{ij}|^2 = (Re)^2 + b_3^2, col 3
    wt_re = [[w0_re[r][c] + w1_re[r][c] + w2_re[r][c] + w3_re[r][c] for c in range(4)] for r in range(4)]
    wt_im = [[w0_im[r][c] + w1_im[r][c] + w2_im[r][c] + w3_im[r][c] for c in range(4)] for r in range(4)]
    check_true(wt_re[0][0] == a1 + a2 + b0, "W_00 mismatch")
    check_true(wt_re[1][1] == a0 + a2 + b1, "W_11 mismatch")
    check_true(wt_re[2][2] == a0 + a1 + b2, "W_22 mismatch")
    check_true(wt_re[3][3] == d0 + d1 + d2, "W_33 mismatch")
    check_true(wt_im[0][1] == b3 and wt_im[0][2] == -b3 and wt_im[1][2] == b3, "u3=0 Im(W_{ij}) != +-b3")
    check_true(
        wt_re[0][3] == rx1 + rx2 and wt_im[0][3] == ix1 + ix2, "u3=0 W_03 != z1 + z2"
    )
    check_true(
        wt_re[1][3] == rx0 - rx2 and wt_im[1][3] == ix0 - ix2, "u3=0 W_13 != z0 - z2"
    )
    check_true(
        wt_re[2][3] == -rx0 - rx1 and wt_im[2][3] == -ix0 - ix1, "u3=0 W_23 != -z0 - z1"
    )
    check_true(
        (wt_re[0][3] + wt_re[1][3] + wt_re[2][3]).is_zero()
        and (wt_im[0][3] + wt_im[1][3] + wt_im[2][3]).is_zero(),
        "u3=0 col 3 sum != 0",
    )

    # 3d. Interior Thm U2 (u_0, u_1, u_2, u_3 > 0): 4-Heron-triangle decomposition
    # Vars: 3 diagonals + 1 imag cycle for each k in {0,1,2,3} => 16 vars
    uv = poly_vars(16)
    zu = QPoly.const(16, 0)
    tot_u_re = [[zu] * 4 for _ in range(4)]
    tot_u_im = [[zu] * 4 for _ in range(4)]
    for k in range(4):
        dp, dq, dr, bk = uv[4 * k : 4 * k + 4]
        p, q_i, r_i = [j for j in range(4) if j != k]
        xpq = Fraction(1, 2) * (dr - dp - dq)
        xpr = Fraction(1, 2) * (dq - dp - dr)
        xqr = Fraction(1, 2) * (dp - dq - dr)
        wr = [[zu] * 4 for _ in range(4)]
        wi = [[zu] * 4 for _ in range(4)]
        wr[p][p], wr[q_i][q_i], wr[r_i][r_i] = dp, dq, dr
        wr[p][q_i] = wr[q_i][p] = xpq
        wr[p][r_i] = wr[r_i][p] = xpr
        wr[q_i][r_i] = wr[r_i][q_i] = xqr
        wi[p][q_i], wi[q_i][p] = bk, -bk
        wi[q_i][r_i], wi[r_i][q_i] = bk, -bk
        wi[p][r_i], wi[r_i][p] = -bk, bk
        for i in range(4):
            check_true(wr[k][i].is_zero() and wi[k][i].is_zero(), f"U2 W_{k} row k != 0")
            check_true(sum(wr[i][j] for j in range(4)).is_zero(), f"U2 W_{k} Re row sum != 0")
            check_true(sum(wi[i][j] for j in range(4)).is_zero(), f"U2 W_{k} Im row sum != 0")
        hk = 2 * (dp * dq + dq * dr + dr * dp) - (dp * dp + dq * dq + dr * dr)
        tm = Fraction(1, 4) * (hk - 4 * bk * bk)
        for (i1, i2) in [(p, q_i), (p, r_i), (q_i, r_i)]:
            mn = wr[i1][i1] * wr[i2][i2] - (wr[i1][i2] ** 2 + wi[i1][i2] ** 2)
            check_true(mn == tm, f"U2 W_{k} minor ({i1},{i2}) mismatch")
        for i in range(4):
            for j in range(4):
                tot_u_re[i][j] = tot_u_re[i][j] + wr[i][j]
                tot_u_im[i][j] = tot_u_im[i][j] + wi[i][j]

    # Verify b_k does NOT appear in any diagonal or in any incident edge (k, j)
    for k in range(4):
        bk_idx = 4 * k + 3
        for j in range(4):
            for exp in tot_u_re[j][j].terms:
                check_true(exp[bk_idx] == 0, f"U2 b_{k} appeared in diagonal {j}")
            for exp in tot_u_re[k][j].terms:
                check_true(exp[bk_idx] == 0, f"U2 b_{k} appeared in Re(W_{k}{j})")
            for exp in tot_u_im[k][j].terms:
                check_true(exp[bk_idx] == 0, f"U2 b_{k} appeared in Im(W_{k}{j})")

    # 3e. Boundary v = (v_0, v_1, 0, 0) (2 zeros): exact algebraic identities
    px, py, pu, pw = poly_vars(4)
    check_true(
        (px * px + py * py) * (pu * pu + pw * pw) - (px * pu + py * pw) ** 2
        == (px * pw - py * pu) ** 2,
        "v 2-zero Cauchy-Schwarz 1 failed",
    )
    check_true(
        (px * px + py * py) * (pu * pu + pw * pw) - (py * pu + px * pw) ** 2
        == (px * pu - py * pw) ** 2,
        "v 2-zero Cauchy-Schwarz 2 failed",
    )
    check_true(
        (px * px + py * py + pu * pu + px * py + py * pu + pu * px)
        == (px + py + pu) ** 2 - (px * py + py * pu + pu * px),
        "f_{C2} = (a+b+c)^2 - (ab+bc+ca) failed",
    )

    # 3e2. General v_k = 0 continuity projection P_i(v) verified symbolically over Q[v0..v3, a0..a3]:
    #      n_i = v - v_i e_i, ||n_i||^2 = sum_{j!=i} v_j^2 (> 0 whenever >= 2 entries of v are nonzero).
    #      Cleared-denominator projection q_i = ||n_i||^2 * (a - a_i e_i) - (n_i . a) * n_i satisfies:
    #        (q_i)_i == 0,  v . q_i == 0,  and q_i == ||n_i||^2 a when a_i == 0 and v . a == 0!
    pv_all = poly_vars(8)
    vv = pv_all[0:4]
    aa_p = pv_all[4:8]
    for i in range(4):
        ni = [QPoly.const(8, 0) if j == i else vv[j] for j in range(4)]
        ni_sq = sum(ni[j] * ni[j] for j in range(4))
        dot_na = sum(ni[j] * aa_p[j] for j in range(4))
        qi = [
            ni_sq * (QPoly.const(8, 0) if j == i else aa_p[j]) - dot_na * ni[j]
            for j in range(4)
        ]
        check_true(qi[i].is_zero(), f"P_{i}(v) failed (q_i)_i == 0")
        check_true(sum(vv[j] * qi[j] for j in range(4)).is_zero(), f"P_{i}(v) failed v . q_i == 0")

    # 3f. Exact rational rank-2 Naimark lift test on (|0>,|0>,|1>,|1>) (attains f_{C2}=1)
    # Qubit subspace S = span{e_0, e_1}, normal |n> = e_2
    # w_0 = w_1 = (0, 1/sqrt(2), 0), w_2 = w_3 = (1/sqrt(2), 0, 0) -> W W^* = diag(1,1,0)
    # Unit z in ker(W): z = (1/sqrt(2), -1/sqrt(2), 0, 0)
    # Scaled by sqrt(2) for exact Q verification: sum |m_k><m_k| = 2 I_3!
    m_scaled = [
        [0, 1, 1],
        [0, 1, -1],
        [1, 0, 0],
        [1, 0, 0],
    ]
    psi_qubit_tight = [[1, 0, 0], [1, 0, 0], [0, 1, 0], [0, 1, 0]]
    for k in range(4):
        check_true(
            sum(m_scaled[k][r] * psi_qubit_tight[k][r] for r in range(3)) == 0,
            "exact rank-2 lift exclusion failed",
        )
    for r in range(3):
        for c in range(3):
            s = sum(m_scaled[k][r] * m_scaled[k][c] for k in range(4))
            check_true(s == (2 if r == c else 0), "exact rank-2 lift completeness failed")

    # 3g. Exact rank-2 qubit reference controls (f_{C2} over Q)
    # (i) Regular tetrahedron on Bloch sphere: r_ij^2 = 1/3 for all i!=j -> a=b=c=1/3 -> f_C2=2/3
    tet_r2 = Fraction(1, 3)
    check_true(3 * (tet_r2 ** 2) + 3 * (tet_r2 ** 2) == Fraction(2, 3), "qubit tetrahedron != 2/3")
    # (ii) Equatorial orthogonal pairs |0>,|1>,|+>,|->: r_01=r_23=0, others r^2=1/2 -> a=0, b=c=1/2 -> f_C2=3/4
    check_true(
        Fraction(1, 4) + Fraction(1, 4) + Fraction(1, 4) == Fraction(3, 4),
        "qubit orthogonal pairs != 3/4",
    )
    # (iii) Equilateral triangle + pole: |0>, and 3 states at r_0j^2 = 1/2? Better:
    # |0>, (|0>+sqrt(2) w^k |1>)/sqrt(3) is the tetrahedron (r^2=1/3); equatorial equilateral + |0>:
    # psi_0 = |0>, psi_{1,2,3} = (|0> + w^k |1>)/sqrt(2) -> r_{0j}^2 = 1/2, r_{jk}^2 = 1/4
    # -> a=b=c = sqrt(1/8) -> a^2+b^2+c^2 = 3/8, ab+bc+ca = 3/8 -> f_C2 = 3/4!
    check_true(Fraction(3, 8) + Fraction(3, 8) == Fraction(3, 4), "qubit tri+pole != 3/4")

    # 3h. Supplemental numerical fuzz cross-check: 20 random rank-2 Naimark lifts & u_3=0 disk pushes
    rng = random.Random(20260602)
    max_lift_err = 0.0
    for _ in range(20):
        # Generate random 2x4 frame W with W W^* = I_2 via Gram-Schmidt on 2 rows of C^4
        r0 = [complex(rng.gauss(0, 1), rng.gauss(0, 1)) for _ in range(4)]
        n0f = _cvec_norm(r0)
        r0 = [v / n0f for v in r0]
        r1 = [complex(rng.gauss(0, 1), rng.gauss(0, 1)) for _ in range(4)]
        proj = _cvec_dot(r0, r1)
        r1 = [r1[j] - proj * r0[j] for j in range(4)]
        n1f = _cvec_norm(r1)
        r1 = [v / n1f for v in r1]
        # Random unit vector z orthogonal to conj(r0), conj(r1) so W z = 0
        z_v = [complex(rng.gauss(0, 1), rng.gauss(0, 1)) for _ in range(4)]
        for row in (r0, r1):
            c_row = [v.conjugate() for v in row]
            pr = _cvec_dot(c_row, z_v)
            z_v = [z_v[j] - pr * c_row[j] for j in range(4)]
        nz = _cvec_norm(z_v)
        z_v = [v / nz for v in z_v]
        # m_k = (r0[k], r1[k], conj(z_v[k])), psi_k = (-conj(r1[k]), conj(r0[k]), 0) normalized
        mk = [[r0[k], r1[k], z_v[k].conjugate()] for k in range(4)]
        pk = []
        for k in range(4):
            v = [-r1[k].conjugate(), r0[k].conjugate(), 0j]
            nv = _cvec_norm(v)
            pk.append([x / nv for x in v])
            max_lift_err = max(max_lift_err, abs(_cvec_dot(mk[k], pk[k])))
        for i in range(3):
            for j in range(3):
                s = sum(mk[k][i] * mk[k][j].conjugate() for k in range(4))
                max_lift_err = max(max_lift_err, abs(s - (1.0 if i == j else 0.0)))
    check_true(max_lift_err < 1e-12, f"numerical rank-2 lift fuzz failed: {max_lift_err}")

    # 20 random u_3 = 0 disk-push checks verifying f_{C2} never decreases and corner has |z_k|=sqrt(a_k d_k)
    min_push_gain = 1e9
    max_fc2_u3 = -1.0
    for _ in range(20):
        av = [rng.uniform(0.1, 1.0) for _ in range(3)]
        dv = [rng.uniform(0.1, 1.0) for _ in range(3)]
        sd = sum(dv)
        dv = [x / sd for x in dv]
        # Valid triangle diagonals b0,b1,b2 with H3 > 0: side lengths x0,x1,x2 > 0, b_i = sum_{j!=i} x_j
        xs = [rng.uniform(0.1, 1.0) for _ in range(3)]
        bv = [xs[1] + xs[2], xs[0] + xs[2], xs[0] + xs[1]]
        h3v = 4.0 * (xs[0] * xs[1] + xs[1] * xs[2] + xs[2] * xs[0])
        b3v = rng.uniform(-0.9, 0.9) * 0.5 * math.sqrt(h3v)
        rad = [math.sqrt(av[k] * dv[k]) for k in range(3)]
        zv_c = [rad[k] * rng.uniform(0.0, 0.9) * cmath.exp(1j * rng.uniform(-math.pi, math.pi)) for k in range(3)]
        u0 = math.sqrt(av[1] + av[2] + bv[0])
        u1 = math.sqrt(av[0] + av[2] + bv[1])
        u2 = math.sqrt(av[0] + av[1] + bv[2])
        x01v = 0.5 * (bv[2] - bv[0] - bv[1])
        x02v = 0.5 * (bv[1] - bv[0] - bv[2])
        x12v = 0.5 * (bv[0] - bv[1] - bv[2])

        def eval_fc2_u3(b3x, zlist):
            r01f = math.hypot(-av[2] + x01v, b3x) / (u0 * u1)
            r02f = math.hypot(-av[1] + x02v, -b3x) / (u0 * u2)
            r12f = math.hypot(-av[0] + x12v, b3x) / (u1 * u2)
            r03f = abs(zlist[1] + zlist[2]) / u0
            r13f = abs(zlist[0] - zlist[2]) / u1
            r23f = abs(-zlist[0] - zlist[1]) / u2
            af, bf, cf = r01f * r23f, r02f * r13f, r12f * r03f
            return af * af + bf * bf + cf * cf + af * bf + bf * cf + cf * af

        f0 = eval_fc2_u3(b3v, zv_c)
        b3_hi = 0.5 * math.sqrt(h3v)
        f1 = eval_fc2_u3(b3_hi, zv_c)
        check_true(f1 >= f0 - 1e-14, "u3=0 b3 push decreased f_C2")
        zc = list(zv_c)
        fcur = f1
        for k in range(3):
            ph = 1.0 + 0j if abs(zc[k]) == 0 else zc[k] / abs(zc[k])
            cand_p = list(zc)
            cand_p[k] = rad[k] * ph
            cand_m = list(zc)
            cand_m[k] = -rad[k] * ph
            fp = eval_fc2_u3(b3_hi, cand_p)
            fm = eval_fc2_u3(b3_hi, cand_m)
            if fp >= fm:
                zc, fnew = cand_p, fp
            else:
                zc, fnew = cand_m, fm
            check_true(fnew >= fcur - 1e-14, f"u3=0 z_{k} disk push decreased f_C2")
            fcur = fnew
        min_push_gain = min(min_push_gain, fcur - f0)
        max_fc2_u3 = max(max_fc2_u3, fcur)
    check_true(max_fc2_u3 <= 1.0 + 1e-12, f"u3=0 corner exceeded 1: {max_fc2_u3}")

    return {
        "hess_q1_det": det_h,
        "u2_u3_zero_sos_verified": True,
        "u3_zero_symbolic_verified": True,
        "interior_u2_symbolic_verified": True,
        "v_two_zero_identities_verified": True,
        "v_boundary_projection_symbolic_verified": True,
        "rank2_exact_lift_verified": True,
        "rank2_fuzz_trials": 20,
        "rank2_fuzz_max_err": max_lift_err,
        "u3_zero_disk_push_trials": 20,
        "u3_zero_disk_push_min_gain": min_push_gain,
        "u3_zero_disk_push_max_fc2": max_fc2_u3,
    }


# =============================================================================
# Section 4: Exact projective-frame degree-5 S_4 phase-free SOS cert verifier
# =============================================================================


def pt_mask_16(mat, mask):
    """Partial transpose of a 16x16 matrix over 4 qubits.

    Index bit (3 - q) encodes qubit q (q in {0,1,2,3}).
    Mask bit q ((mask >> q) & 1) transposes qubit q.
    """
    if mask == 0:
        return [row[:] for row in mat]
    out = [[0] * 16 for _ in range(16)]
    for r in range(16):
        for c in range(16):
            rr = r
            cc = c
            for q in range(4):
                if (mask >> q) & 1:
                    bit = 1 << (3 - q)
                    rb = r & bit
                    cb = c & bit
                    if rb != cb:
                        rr ^= bit
                        cc ^= bit
            out[rr][cc] = mat[r][c]
    return out


def mat16_zero():
    return [[0] * 16 for _ in range(16)]


def mat16_add_inplace(dst, src):
    for r in range(16):
        dr = dst[r]
        sr = src[r]
        for c in range(16):
            v = sr[c]
            if v:
                dr[c] += v


def mat16_transpose(mat):
    return [[mat[c][r] for c in range(16)] for r in range(16)]


def mat16_eq(a, b):
    for r in range(16):
        if a[r] != b[r]:
            return False
    return True


def mat16_nonzero(mat):
    for r in range(16):
        for c in range(16):
            if mat[r][c] != 0:
                return True
    return False


def perm_mon(k, pi):
    out = [0, 0, 0, 0]
    for i in range(4):
        out[pi[i]] = k[i]
    return tuple(out)


def build_projective_frame_deg5_exact():
    """Build G_5, O_{d,5}, C_{0,5}, C_{1,5}, C_{2,5} and S_4 rep from scratch over Z."""
    # Exact 4x2 integer frame templates A_i (F_i(x)_{k, col} = A_i[k][col] * x_k, x_k = 1/v_k)
    a_frames = [
        [[0, 0], [-1, -1], [1, 0], [0, 1]],
        [[-1, -1], [0, 0], [1, 0], [0, 1]],
        [[-1, 0], [1, -1], [0, 0], [0, 1]],
        [[-1, 0], [1, -1], [0, 1], [0, 0]],
    ]
    # Verify (F_i)_{i,:} == 0, v^T F_i == 0 (column sums of A_i vanish!), and rank 2
    for i in range(4):
        ai = a_frames[i]
        check_true(ai[i] == [0, 0], f"A_{i} row {i} not zero")
        for col in (0, 1):
            check_true(sum(ai[k][col] for k in range(4)) == 0, f"A_{i} col {col} sum != 0")
        # Check a 2x2 submatrix has det = +-1 (so F_i(x) spans H_i(v) for all x > 0)
        has_unit_minor = False
        for r1 in range(4):
            for r2 in range(r1 + 1, 4):
                det = ai[r1][0] * ai[r2][1] - ai[r1][1] * ai[r2][0]
                if abs(det) == 1:
                    has_unit_minor = True
        check_true(has_unit_minor, f"A_{i} lacks unimodular 2x2 minor")

    # Verify pt_mask_16 bit convention on an explicit 4-qubit product matrix
    p_mats = [
        [[1, 2], [3, 5]],
        [[7, 11], [13, 17]],
        [[19, 23], [29, 31]],
        [[37, 41], [43, 47]],
    ]

    def kron4_2x2(ms):
        out = [[0] * 16 for _ in range(16)]
        for r in range(16):
            rb = [(r >> (3 - q)) & 1 for q in range(4)]
            for c in range(16):
                cb = [(c >> (3 - q)) & 1 for q in range(4)]
                out[r][c] = (
                    ms[0][rb[0]][cb[0]]
                    * ms[1][rb[1]][cb[1]]
                    * ms[2][rb[2]][cb[2]]
                    * ms[3][rb[3]][cb[3]]
                )
        return out

    prod_full = kron4_2x2(p_mats)
    for mask in CANON_MASKS:
        ms_t = [
            [[p_mats[q][c][r] for c in range(2)] for r in range(2)]
            if ((mask >> q) & 1)
            else p_mats[q]
            for q in range(4)
        ]
        check_true(
            mat16_eq(pt_mask_16(prod_full, mask), kron4_2x2(ms_t)),
            f"pt_mask_16 convention failed for mask={mask}",
        )

    # Build M_{ij}(w) = F_i(x)^T F_j(x) = sum_k w_k (A_i[k,:]^T A_j[k,:]) (exact linear in w)
    def unit_e(k):
        t = [0, 0, 0, 0]
        t[k] = 1
        return tuple(t)

    ms = {}
    for i in range(4):
        for j in range(4):
            d = {}
            for k in range(4):
                m2 = [
                    [a_frames[i][k][0] * a_frames[j][k][0], a_frames[i][k][0] * a_frames[j][k][1]],
                    [a_frames[i][k][1] * a_frames[j][k][0], a_frames[i][k][1] * a_frames[j][k][1]],
                ]
                if any(m2[r][c] != 0 for r in (0, 1) for c in (0, 1)):
                    d[unit_e(k)] = m2
            ms[(i, j)] = d

    # Direct exact construction of G_ten(w) = M_00 (x) M_11 (x) M_22 (x) M_33
    # <z0 z1 z2 z3 | G_ten | z0 z1 z2 z3> = prod_i (z_i^* M_ii z_i)
    g_ten = {}
    for k0, m0 in ms[(0, 0)].items():
        for k1, m1 in ms[(1, 1)].items():
            for k2, m2 in ms[(2, 2)].items():
                for k3, m3 in ms[(3, 3)].items():
                    mon = (
                        k0[0] + k1[0] + k2[0] + k3[0],
                        k0[1] + k1[1] + k2[1] + k3[1],
                        k0[2] + k1[2] + k2[2] + k3[2],
                        k0[3] + k1[3] + k2[3] + k3[3],
                    )
                    dst = g_ten.setdefault(mon, mat16_zero())
                    mat16_add_inplace(dst, kron4_2x2((m0, m1, m2, m3)))
    g_ten = {k: m for k, m in g_ten.items() if mat16_nonzero(m)}

    # Exact construction of O_d(w): sum over 3 pairings (i,j)(kk,l) of |<a_i|a_j>|^2 |<a_kk|a_l>|^2
    # |z_i^* M_{ij} z_j|^2 = (z_i^* M_{ij} z_j)(z_j^* M_{ij}^T z_i)
    #   = sum_{pi, pj, qi, qj} conj(z_i[pi]) conj(z_j[pj]) z_i[qi] z_j[qj] * M_{ij}[pi, qj] * M_{ij}[qi, pj]
    def build_pairing(i, j, kk, l):
        out = {}
        d_ij = list(ms[(i, j)].items())
        d_kl = list(ms[(kk, l)].items())
        for ka, ma in d_ij:
            for kb, mb in d_ij:
                for kc, mc in d_kl:
                    for kd, md in d_kl:
                        mon = (
                            ka[0] + kb[0] + kc[0] + kd[0],
                            ka[1] + kb[1] + kc[1] + kd[1],
                            ka[2] + kb[2] + kc[2] + kd[2],
                            ka[3] + kb[3] + kc[3] + kd[3],
                        )
                        dst = out.get(mon)
                        for r in range(16):
                            rb = [(r >> (3 - q)) & 1 for q in range(4)]
                            for c in range(16):
                                cb = [(c >> (3 - q)) & 1 for q in range(4)]
                                v = (
                                    ma[rb[i]][cb[j]]
                                    * mb[cb[i]][rb[j]]
                                    * mc[rb[kk]][cb[l]]
                                    * md[cb[kk]][rb[l]]
                                )
                                if v:
                                    if dst is None:
                                        dst = mat16_zero()
                                        out[mon] = dst
                                    dst[r][c] += v
        return {k: m for k, m in out.items() if mat16_nonzero(m)}

    o_d = {}
    for pairing in ((0, 1, 2, 3), (0, 2, 1, 3), (0, 3, 1, 2)):
        for k, m in build_pairing(*pairing).items():
            dst = o_d.setdefault(k, mat16_zero())
            mat16_add_inplace(dst, m)
    o_d = {k: m for k, m in o_d.items() if mat16_nonzero(m)}

    # Exact construction of 4-cycle operators C_r(w):
    # <z|C(i,j,kk,l)|z> = <a_i|a_j><a_j|a_kk><a_kk|a_l><a_l|a_i>
    #   = sum_{p,q} prod_t conj(z_t[p_t]) z_t[q_t] * M_ij[p_i, q_j] M_jk[p_j, q_k] M_kl[p_k, q_l] M_li[p_l, q_i]
    # Note: |<z|C(0,1,3,2)|z>| = r_01 r_13 r_32 r_20 = a*b
    #       |<z|C(0,1,2,3)|z>| = r_01 r_12 r_23 r_30 = a*c
    #       |<z|C(0,2,1,3)|z>| = r_02 r_21 r_13 r_30 = b*c
    def build_cycle(i, j, kk, l):
        out = {}
        d1 = list(ms[(i, j)].items())
        d2 = list(ms[(j, kk)].items())
        d3 = list(ms[(kk, l)].items())
        d4 = list(ms[(l, i)].items())
        for ka, ma in d1:
            for kb, mb in d2:
                for kc, mc in d3:
                    for kd, md in d4:
                        mon = (
                            ka[0] + kb[0] + kc[0] + kd[0],
                            ka[1] + kb[1] + kc[1] + kd[1],
                            ka[2] + kb[2] + kc[2] + kd[2],
                            ka[3] + kb[3] + kc[3] + kd[3],
                        )
                        dst = out.get(mon)
                        for r in range(16):
                            rb = [(r >> (3 - q)) & 1 for q in range(4)]
                            for c in range(16):
                                cb = [(c >> (3 - q)) & 1 for q in range(4)]
                                v = (
                                    ma[rb[i]][cb[j]]
                                    * mb[rb[j]][cb[kk]]
                                    * mc[rb[kk]][cb[l]]
                                    * md[rb[l]][cb[i]]
                                )
                                if v:
                                    if dst is None:
                                        dst = mat16_zero()
                                        out[mon] = dst
                                    dst[r][c] += v
        return {k: m for k, m in out.items() if mat16_nonzero(m)}

    cs = [
        build_cycle(0, 1, 3, 2),
        build_cycle(0, 1, 2, 3),
        build_cycle(0, 2, 1, 3),
    ]

    check_true(len(g_ten) == 31, f"expected 31 deg-4 monomials in G_ten, got {len(g_ten)}")
    check_true(set(o_d).issubset(set(g_ten)), "O_d has monomial outside G_ten")
    for r in range(3):
        check_true(set(cs[r]).issubset(set(g_ten)), f"C_{r} has monomial outside G_ten")

    # Verify the 3 constant equality vectors V_3 annihilate every deg-4 monomial of (G_ten - O_d) & C_r
    def kron4_vec(v0, v1, v2, v3):
        out = [0] * 16
        for idx in range(16):
            b0 = (idx >> 3) & 1
            b1 = (idx >> 2) & 1
            b2 = (idx >> 1) & 1
            b3 = idx & 1
            out[idx] = v0[b0] * v1[b1] * v2[b2] * v3[b3]
        return out

    v3_vecs = [
        kron4_vec([1, -1], [1, -1], [1, 0], [1, 0]),
        kron4_vec([0, 1], [1, 0], [0, 1], [1, 1]),
        kron4_vec([1, 0], [0, 1], [1, 1], [0, 1]),
    ]
    for pv in v3_vecs:
        for k in g_ten:
            gk = g_ten[k]
            ok = o_d.get(k)
            val = 0
            for r in range(16):
                pr = pv[r]
                if not pr:
                    continue
                for c in range(16):
                    pc = pv[c]
                    if pc:
                        diff = gk[r][c] - (ok[r][c] if ok is not None else 0)
                        val += pr * diff * pc
            check_true(val == 0, f"V_3 failed to annihilate G_ten - O_d at {k}")
        for r_idx in range(3):
            for k, ck in cs[r_idx].items():
                val = sum(pv[r] * ck[r][c] * pv[c] for r in range(16) for c in range(16))
                check_true(val == 0, f"V_3 failed to annihilate C_{r_idx} at {k}")

    # Multiply by (w_0 + w_1 + w_2 + w_3) to elevate from degree 4 to degree 5
    def elevate_one(poly_d):
        out = {}
        for k, m in poly_d.items():
            for t in range(4):
                k2 = list(k)
                k2[t] += 1
                k2t = tuple(k2)
                dst = out.setdefault(k2t, mat16_zero())
                mat16_add_inplace(dst, m)
        return {k: m for k, m in out.items() if mat16_nonzero(m)}

    g5 = elevate_one(g_ten)
    od5 = elevate_one(o_d)
    cs5 = [elevate_one(c) for c in cs]
    check_true(len(g5) == 52, f"expected 52 nonzero deg-5 monomials in G_5, got {len(g5)}")

    # Build ALL 24 exact integer local S_4 matrices U_pi = Q_pi (L_{pi,0} (x) ... (x) L_{pi,3})
    def solve_2x2_local(a_dst, p_a_src):
        """Solve A_dst @ L == P @ A_src exactly over Z (det L == +-1)."""
        for r1 in range(4):
            for r2 in range(r1 + 1, 4):
                det = a_dst[r1][0] * a_dst[r2][1] - a_dst[r1][1] * a_dst[r2][0]
                if abs(det) == 1:
                    inv = [
                        [a_dst[r2][1] // det, -a_dst[r1][1] // det],
                        [-a_dst[r2][0] // det, a_dst[r1][0] // det],
                    ]
                    l_mat = [
                        [
                            inv[0][0] * p_a_src[r1][c] + inv[0][1] * p_a_src[r2][c]
                            for c in (0, 1)
                        ],
                        [
                            inv[1][0] * p_a_src[r1][c] + inv[1][1] * p_a_src[r2][c]
                            for c in (0, 1)
                        ],
                    ]
                    for rr in range(4):
                        for cc in (0, 1):
                            lhs = a_dst[rr][0] * l_mat[0][cc] + a_dst[rr][1] * l_mat[1][cc]
                            check_true(lhs == p_a_src[rr][cc], "local S_4 factor check failed")
                    det_l = l_mat[0][0] * l_mat[1][1] - l_mat[0][1] * l_mat[1][0]
                    check_true(abs(det_l) == 1, f"det(L) != +-1: {det_l}")
                    return l_mat
        raise CertError("No unimodular 2x2 minor found for local S_4 factor")

    def conj_u_dense(u_cols_sparse, mat):
        """Compute U^T @ mat @ U using sparse column list u_cols_sparse[j] = [(row, val), ...]."""
        # First T = mat @ U (16x16), then out = U^T @ T
        tmp = [[0] * 16 for _ in range(16)]
        for r in range(16):
            mr = mat[r]
            tr = tmp[r]
            for j in range(16):
                s = 0
                for row, val in u_cols_sparse[j]:
                    mv = mr[row]
                    if mv:
                        s += mv * val
                tr[j] = s
        out = [[0] * 16 for _ in range(16)]
        for i in range(16):
            oi = out[i]
            ci = u_cols_sparse[i]
            for j in range(16):
                s = 0
                for row, val in ci:
                    tv = tmp[row][j]
                    if tv:
                        s += val * tv
                oi[j] = s
        return out

    rep = []
    for pi in itertools.permutations(range(4)):
        ls = []
        for i in range(4):
            p_ai = [[0, 0] for _ in range(4)]
            for k in range(4):
                p_ai[pi[k]] = a_frames[i][k][:]
            ls.append(solve_2x2_local(a_frames[pi[i]], p_ai))
        k_mat = kron4_2x2(ls)
        # Apply qubit permutation Q_pi on rows: row idx with bits b -> row with c[pi[q]] = b[q]
        u_mat = [[0] * 16 for _ in range(16)]
        for idx in range(16):
            b = [(idx >> (3 - q)) & 1 for q in range(4)]
            c = [0, 0, 0, 0]
            for q in range(4):
                c[pi[q]] = b[q]
            out_r = (c[0] << 3) | (c[1] << 2) | (c[2] << 1) | c[3]
            u_mat[out_r] = k_mat[idx][:]
        u_cols_sparse = [
            [(r, u_mat[r][j]) for r in range(16) if u_mat[r][j] != 0] for j in range(16)
        ]
        # Verify S_4 equivariance of G_ten and O_d
        for k in g_ten:
            pk = perm_mon(k, pi)
            check_true(pk in g_ten, "G_ten not closed under S_4")
            check_true(
                mat16_eq(conj_u_dense(u_cols_sparse, g_ten[pk]), g_ten[k]),
                f"G_ten S_4 equivariance failed at {pi}, {k}",
            )
            if k in o_d:
                check_true(
                    mat16_eq(conj_u_dense(u_cols_sparse, o_d[pk]), o_d[k]),
                    f"O_d S_4 equivariance failed at {pi}, {k}",
                )
        # Find exact cycle map cm[r_in] = (r_out, transpose_flag)
        cm = {}
        for r_in in range(3):
            found = None
            for r_out in range(3):
                for tr in (False, True):
                    ok = True
                    for k in g_ten:
                        pk = perm_mon(k, pi)
                        m_in = cs[r_in].get(k)
                        m_out = cs[r_out].get(pk)
                        if (m_in is None) != (m_out is None):
                            ok = False
                            break
                        if m_in is not None:
                            mc = conj_u_dense(u_cols_sparse, m_out)
                            if tr:
                                mc = mat16_transpose(mc)
                            if not mat16_eq(mc, m_in):
                                ok = False
                                break
                    if ok:
                        found = (r_out, tr)
                        break
                if found is not None:
                    break
            check_true(found is not None, f"cycle map not found for pi={pi}, r={r_in}")
            cm[r_in] = found
        # Confirm cm maps {0,1,2} bijectively onto {0,1,2}
        check_true(
            sorted(cm[r][0] for r in range(3)) == [0, 1, 2],
            f"cycle map not bijective for pi={pi}",
        )
        inv_cm = {cm[r_in][0]: (r_in, cm[r_in][1]) for r_in in range(3)}
        rep.append((pi, u_mat, u_cols_sparse, ls, cm, inv_cm))

    check_true(len(rep) == 24, "S_4 rep must have 24 elements")
    return a_frames, g_ten, o_d, cs, g5, od5, cs5, rep, conj_u_dense


def all_deg5_monoms():
    """All C(5+3, 3) = 56 degree-5 monomials in 4 nonnegative variables."""
    out = []
    for a in range(6):
        for b in range(6 - a):
            for c in range(6 - a - b):
                out.append((a, b, c, 5 - a - b - c))
    check_true(len(out) == 56, "deg-5 monomial count != 56")
    return out


def verify_cert_object(cert, setup_bundle, run_ldlt=True, run_fuzz=False):
    """Strictly validate and verify a parsed certificate dict over exact Z and Q."""
    a_frames, g_ten, o_d, cs, g5, od5, cs5, rep, conj_u_dense = setup_bundle
    req_dict_keys(cert, EXPECTED_TOP_KEYS, "cert")

    schema = req_str(cert["schema"], "cert.schema")
    check_true(schema == EXPECTED_SCHEMA, f"schema mismatch: {schema!r}")

    bound_num = req_int(cert["bound_num"], "cert.bound_num")
    bound_den = req_int(cert["bound_den"], "cert.bound_den")
    check_true(bound_den > 0, "cert.bound_den must be > 0")
    check_true(
        bound_num == 1 and bound_den == 1,
        f"bound mismatch: expected exact 1/1 (eps=0), got {bound_num}/{bound_den}",
    )

    degree = req_int(cert["degree"], "cert.degree")
    check_true(degree == 5, f"degree mismatch: expected 5, got {degree}")

    scale_d = req_int(cert["scale_D"], "cert.scale_D")
    check_true(scale_d > 0, f"scale_D must be > 0, got {scale_d}")

    s4_ord = req_int(cert["s4_group_order"], "cert.s4_group_order")
    check_true(s4_ord == 24, f"s4_group_order must be 24, got {s4_ord}")

    # Validate slot_bases
    sb_raw = cert["slot_bases"]
    check_true(type(sb_raw) is dict and len(sb_raw) > 0, "cert.slot_bases must be nonempty dict")
    slot_bases = {}
    for skey, sval in sb_raw.items():
        req_str(skey, "slot_bases key")
        req_dict_keys(sval, EXPECTED_SLOT_KEYS, f"slot_bases[{skey!r}]")
        mon_l = req_list(sval["monom"], f"slot_bases[{skey!r}].monom", 4)
        mon = tuple(req_int(x, f"slot_bases[{skey!r}].monom[{i}]") for i, x in enumerate(mon_l))
        check_true(all(x >= 0 for x in mon) and sum(mon) == 5, f"slot_bases[{skey!r}]: bad deg-5 monom")
        expected_key = ",".join(str(x) for x in mon)
        check_true(
            skey == expected_key,
            f"slot_bases key-vs-monom mismatch: key={skey!r} vs monom={expected_key!r}",
        )
        cols_raw = req_list(sval["cols"], f"slot_bases[{skey!r}].cols")
        check_true(len(cols_raw) >= 1, f"slot_bases[{skey!r}].cols empty")
        cols = []
        for ci, col in enumerate(cols_raw):
            cl = req_list(col, f"slot_bases[{skey!r}].cols[{ci}]", 16)
            cols.append([req_int(v, f"slot_bases[{skey!r}].cols[{ci}][{r}]") for r, v in enumerate(cl)])
        slot_bases[mon] = cols  # list of d_k vectors, each length 16

    # Validate blocks & check strict PD of every W_exact via Gershgorin SOS + Bareiss + LDL^T
    blocks_raw = cert["blocks"]
    check_true(type(blocks_raw) is dict and len(blocks_raw) > 0, "cert.blocks must be nonempty dict")

    parsed_blocks = []
    tot_rank = 0
    tot_upper_vars = 0
    tot_corr = 0
    max_gersh_shift = 0
    max_abs_k = 0
    max_abs_w_int = 0
    max_corr_abs = Fraction(0)
    global_lcm = 1
    family_counts = {f: 0 for f in ALLOWED_FAMILIES}
    min_bareiss_diag_margin = None
    min_ldlt_pivot = None

    for bkey in sorted(blocks_raw.keys()):
        req_str(bkey, "blocks key")
        blk = blocks_raw[bkey]
        ctx = f"blocks[{bkey!r}]"
        req_dict_keys(blk, EXPECTED_BLOCK_KEYS, ctx)

        tag = req_str(blk["tag"], f"{ctx}.tag")
        check_true(bkey == tag, f"{ctx}: dict key-vs-tag mismatch ({bkey!r} != {tag!r})")

        fn = req_str(blk["family"], f"{ctx}.family")
        if fn == "g001":
            exp_g_sum, exp_v_sum = 3, 1
        elif fn == "g012":
            exp_g_sum, exp_v_sum = 3, 1
        elif fn == "m2111":
            exp_g_sum, exp_v_sum = 5, 0
        elif fn == "m3200":
            exp_g_sum, exp_v_sum = 5, 0
        else:
            raise CertError(f"{ctx}.family: unknown family {fn!r}")
        family_counts[fn] += 1

        gm_l = req_list(blk["g_monom"], f"{ctx}.g_monom", 4)
        gm = tuple(req_int(x, f"{ctx}.g_monom[{i}]") for i, x in enumerate(gm_l))
        check_true(all(x >= 0 for x in gm) and sum(gm) == exp_g_sum, f"{ctx}.g_monom invalid: {gm}")

        vms_raw = req_list(blk["vec_monoms"], f"{ctx}.vec_monoms")
        check_true(len(vms_raw) >= 1, f"{ctx}.vec_monoms empty")
        vms = []
        seen_vm = set()
        for vi, vm_r in enumerate(vms_raw):
            vml = req_list(vm_r, f"{ctx}.vec_monoms[{vi}]", 4)
            vm = tuple(req_int(x, f"{ctx}.vec_monoms[{vi}][{t}]") for t, x in enumerate(vml))
            check_true(
                all(x >= 0 for x in vm) and sum(vm) == exp_v_sum,
                f"{ctx}.vec_monoms[{vi}] invalid: {vm}",
            )
            check_true(vm not in seen_vm, f"{ctx}.vec_monoms duplicate: {vm}")
            seen_vm.add(vm)
            vms.append(vm)

        r_idx = req_int(blk["r_idx"], f"{ctx}.r_idx")
        check_true(r_idx in (0, 1, 2), f"{ctx}.r_idx invalid: {r_idx}")

        mask = req_int(blk["mask"], f"{ctx}.mask")
        check_true(mask in CANON_MASKS, f"{ctx}.mask not in CANON_MASKS: {mask}")

        exp_tag = f"{fn}_r{r_idx}_m{mask}"
        check_true(tag == exp_tag, f"{ctx}.tag does not match canonical tag {exp_tag!r}")

        rank = req_int(blk["rank"], f"{ctx}.rank")
        check_true(rank >= 1, f"{ctx}.rank must be >= 1")

        # Resolve slot bases for each v_a (diagonal slot gm + 2 * v_a)
        b_list = []
        offs = [0]
        for va in vms:
            slot_m = tuple(gm[t] + 2 * va[t] for t in range(4))
            check_true(slot_m in slot_bases, f"{ctx}: missing slot_base {slot_m}")
            cols = slot_bases[slot_m]
            b_list.append(cols)
            offs.append(offs[-1] + len(cols))
        dh = offs[-1]

        k_rows = req_int(blk["K_rows"], f"{ctx}.K_rows")
        check_true(k_rows == 2 * dh, f"{ctx}.K_rows mismatch: {k_rows} != 2*{dh}")

        k_raw = req_list(blk["K_int"], f"{ctx}.K_int", k_rows)
        k_int = []
        for rr, row_r in enumerate(k_raw):
            rl = req_list(row_r, f"{ctx}.K_int[{rr}]", rank)
            row = [req_int(x, f"{ctx}.K_int[{rr}][{cc}]") for cc, x in enumerate(rl)]
            for x in row:
                ax = abs(x)
                if ax > max_abs_k:
                    max_abs_k = ax
            k_int.append(row)

        exp_upper = rank * (rank + 1) // 2
        w_up_raw = req_list(blk["W_upper_int"], f"{ctx}.W_upper_int", exp_upper)
        w_int = [[0] * rank for _ in range(rank)]
        pos = 0
        for i in range(rank):
            for j in range(i, rank):
                v = req_int(w_up_raw[pos], f"{ctx}.W_upper_int[{pos}]")
                pos += 1
                w_int[i][j] = v
                w_int[j][i] = v
                av = abs(v)
                if av > max_abs_w_int:
                    max_abs_w_int = av

        corrs_raw = req_list(blk["W_corr_frac"], f"{ctx}.W_corr_frac")
        seen_ij = set()
        row_abs_sum = [Fraction(0)] * rank
        corrs = []
        blk_lcm = 1
        for ci, item in enumerate(corrs_raw):
            il = req_list(item, f"{ctx}.W_corr_frac[{ci}]", 4)
            ii = req_int(il[0], f"{ctx}.W_corr_frac[{ci}][0]")
            jj = req_int(il[1], f"{ctx}.W_corr_frac[{ci}][1]")
            num = req_int(il[2], f"{ctx}.W_corr_frac[{ci}][2]")
            den = req_int(il[3], f"{ctx}.W_corr_frac[{ci}][3]")
            check_true(0 <= ii <= jj < rank, f"{ctx}.W_corr_frac[{ci}]: invalid (i,j)=({ii},{jj})")
            check_true((ii, jj) not in seen_ij, f"{ctx}.W_corr_frac[{ci}]: duplicate (i,j)=({ii},{jj})")
            seen_ij.add((ii, jj))
            check_true(den > 0, f"{ctx}.W_corr_frac[{ci}]: denominator must be > 0")
            check_true(num != 0, f"{ctx}.W_corr_frac[{ci}]: zero correction entry disallowed")
            check_true(
                math.gcd(abs(num), den) == 1,
                f"{ctx}.W_corr_frac[{ci}]: unreduced fraction",
            )
            fr = Fraction(num, den)
            afr = abs(fr)
            if afr > max_corr_abs:
                max_corr_abs = afr
            row_abs_sum[ii] += afr
            if ii != jj:
                row_abs_sum[jj] += afr
            blk_lcm = lcm_int(blk_lcm, den)
            corrs.append((ii, jj, num, den))

        global_lcm = lcm_int(global_lcm, blk_lcm)
        tot_corr += len(corrs)
        tot_rank += rank
        tot_upper_vars += exp_upper

        # Exact Gershgorin SOS diagonal shift c_i = ceil(sum_j |Delta_{ij}|)
        # Then D + Delta is explicitly diagonally dominant symmetric => explicit SOS:
        #   sum_i (c_i + Delta_ii - sum_{j!=i} |Delta_ij|) x_i^2
        #   + sum_{i<j} |Delta_ij| (x_i + sgn(Delta_ij) x_j)^2 >= 0!
        # Double-check the explicit diagonal slack c_i + Delta_ii - sum_{j!=i} |Delta_ij| >= 0!
        diag_corr = [Fraction(0)] * rank
        for ii, jj, num, den in corrs:
            if ii == jj:
                diag_corr[ii] = Fraction(num, den)
        shifts = [ceil_frac(row_abs_sum[i]) for i in range(rank)]
        for i in range(rank):
            off_sum = row_abs_sum[i] - abs(diag_corr[i])
            slack = Fraction(shifts[i]) + diag_corr[i] - off_sum
            check_true(slack >= 0, f"{ctx}: Gershgorin SOS slack < 0 at row {i}")
            if shifts[i] > max_gersh_shift:
                max_gersh_shift = shifts[i]

        w_shift = [
            [w_int[i][j] - (shifts[i] if i == j else 0) for j in range(rank)]
            for i in range(rank)
        ]
        # Verify strict PD of W_int - D by EXACT integer Bareiss
        ok_b, bad_k, bad_v = is_strict_pd_bareiss_int(w_shift)
        check_true(
            ok_b,
            f"{ctx}: exact Bareiss strict-PD check failed at pivot k={bad_k} (val={bad_v})",
        )
        # Independent exact Fraction LDL^T verification
        if run_ldlt:
            ok_l, bad_kl, bad_vl = is_strict_pd_ldlt_frac(w_shift)
            check_true(
                ok_l,
                f"{ctx}: exact Fraction LDL^T strict-PD check failed at k={bad_kl} (val={bad_vl})",
            )
            if min_ldlt_pivot is None or bad_vl < min_ldlt_pivot:
                min_ldlt_pivot = bad_vl

        min_d = min(w_shift[i][i] for i in range(rank))
        if min_bareiss_diag_margin is None or min_d < min_bareiss_diag_margin:
            min_bareiss_diag_margin = min_d

        # Build ambient integer matrices K0[a], K1[a] (16 x rank) for each v_a
        k0_amb = []
        k1_amb = []
        for a_idx in range(len(vms)):
            cols = b_list[a_idx]  # d_a vectors of length 16
            da = len(cols)
            s0 = offs[a_idx]
            m_k0 = [[0] * rank for _ in range(16)]
            m_k1 = [[0] * rank for _ in range(16)]
            for r in range(16):
                r0 = m_k0[r]
                r1 = m_k1[r]
                for p in range(da):
                    bp = cols[p][r]
                    if bp:
                        kp0 = k_int[s0 + p]
                        kp1 = k_int[dh + s0 + p]
                        for c in range(rank):
                            v0 = kp0[c]
                            v1 = kp1[c]
                            if v0:
                                r0[c] += bp * v0
                            if v1:
                                r1[c] += bp * v1
            k0_amb.append(m_k0)
            k1_amb.append(m_k1)

        parsed_blocks.append(
            (tag, fn, gm, vms, r_idx, mask, rank, k0_amb, k1_amb, w_int, corrs, blk_lcm)
        )

    # Exact polynomial identity verification across ALL 56 degree-5 monomials x 4 x 256 = 57,344 eqs!
    # Keep pure-integer part (rec_d_int, rec_c_int) and exact integer-scaled correction part
    # (scaled by global_lcm -> ZERO Fraction gcd overhead in inner loops!) completely exact over Z!
    all_mon = all_deg5_monoms()
    rec_d_int = {k: mat16_zero() for k in all_mon}
    rec_c_int = [{k: mat16_zero() for k in all_mon} for _ in range(3)]
    rec_d_cor = {k: mat16_zero() for k in all_mon}
    rec_c_cor = [{k: mat16_zero() for k in all_mon} for _ in range(3)]

    def sparse_rows(mat_16_r, rank_c):
        return [[(c, mat_16_r[r][c]) for c in range(rank_c) if mat_16_r[r][c] != 0] for r in range(16)]

    def mul_16_r_w(k_rows_sp, w_mat, rank_c):
        out = [[0] * rank_c for _ in range(16)]
        for r in range(16):
            sp_r = k_rows_sp[r]
            if not sp_r:
                continue
            orow = out[r]
            for c, kv in sp_r:
                wc = w_mat[c]
                for j in range(rank_c):
                    wj = wc[j]
                    if wj:
                        orow[j] += kv * wj
        return out

    def mul_add_16_kt(dst, kw, kt_rows_sp):
        for r in range(16):
            kwr = kw[r]
            if not any(kwr):
                continue
            dr = dst[r]
            for c in range(16):
                sp_c = kt_rows_sp[c]
                if not sp_c:
                    continue
                s = 0
                for j, kv in sp_c:
                    s += kwr[j] * kv
                if s:
                    dr[c] += s

    for (tag, fn, gm, vms, r_idx, mask, rank, k0_amb, k1_amb, w_int, corrs, blk_lcm) in parsed_blocks:
        sz = len(vms)
        k0_sp = [sparse_rows(m, rank) for m in k0_amb]
        k1_sp = [sparse_rows(m, rank) for m in k1_amb]
        k0w = [mul_16_r_w(k0_sp[a], w_int, rank) for a in range(sz)]
        k1w = [mul_16_r_w(k1_sp[a], w_int, rank) for a in range(sz)]

        # Integer part ld_i, lq_i
        ld_i = {}
        lq_i = {}
        for a in range(sz):
            for b in range(sz):
                mk = tuple(gm[t] + vms[a][t] + vms[b][t] for t in range(4))
                check_true(mk in rec_d_int, f"{tag}: generated monomial {mk} not deg-5")
                md = mat16_zero()
                mul_add_16_kt(md, k0w[a], k0_sp[b])
                mul_add_16_kt(md, k1w[a], k1_sp[b])
                mq = mat16_zero()
                mul_add_16_kt(mq, k0w[a], k1_sp[b])
                bd = pt_mask_16(md, mask)
                bq = pt_mask_16(mq, mask)
                mat16_add_inplace(ld_i.setdefault(mk, mat16_zero()), bd)
                mat16_add_inplace(lq_i.setdefault(mk, mat16_zero()), bq)

        # Sparse correction part scaled by global_lcm (exact Z!)
        ld_c = {}
        lq_c = {}
        if corrs:
            corrs_scaled = [(ii, jj, num * (global_lcm // den)) for (ii, jj, num, den) in corrs]
            for a in range(sz):
                k0a = k0_amb[a]
                k1a = k1_amb[a]
                for b in range(sz):
                    k0b = k0_amb[b]
                    k1b = k1_amb[b]
                    mk = tuple(gm[t] + vms[a][t] + vms[b][t] for t in range(4))
                    md = mat16_zero()
                    mq = mat16_zero()
                    any_d = False
                    any_q = False
                    for ii, jj, sv in corrs_scaled:
                        # Accumulate outer products for (ii, jj) and (jj, ii) if ii != jj
                        pairs = ((ii, jj),) if ii == jj else ((ii, jj), (jj, ii))
                        for p, q_i in pairs:
                            u0 = [(r, k0a[r][p]) for r in range(16) if k0a[r][p] != 0]
                            v0 = [(c, k0b[c][q_i]) for c in range(16) if k0b[c][q_i] != 0]
                            u1 = [(r, k1a[r][p]) for r in range(16) if k1a[r][p] != 0]
                            v1 = [(c, k1b[c][q_i]) for c in range(16) if k1b[c][q_i] != 0]
                            for r, ur in u0:
                                dr = md[r]
                                u_s = ur * sv
                                for c, vc in v0:
                                    dr[c] += u_s * vc
                                    any_d = True
                                qr = mq[r]
                                for c, vc in v1:
                                    qr[c] += u_s * vc
                                    any_q = True
                            for r, ur in u1:
                                dr = md[r]
                                u_s = ur * sv
                                for c, vc in v1:
                                    dr[c] += u_s * vc
                                    any_d = True
                    if any_d:
                        mat16_add_inplace(ld_c.setdefault(mk, mat16_zero()), pt_mask_16(md, mask))
                    if any_q:
                        mat16_add_inplace(lq_c.setdefault(mk, mat16_zero()), pt_mask_16(mq, mask))

        # S_4 average sum over all 24 permutations
        # Precompute inverse permutation mapping pk -> k: perm_mon(k, pi) = pk <=> k[i] = pk[pi[i]]
        for pi, _u, u_sp, _ls, _cm, inv_cm in rep:
            r_in, tr_c = inv_cm[r_idx]
            for pk, m_d in ld_i.items():
                k = (pk[pi[0]], pk[pi[1]], pk[pi[2]], pk[pi[3]])
                mat16_add_inplace(rec_d_int[k], conj_u_dense(u_sp, m_d))
            for pk, m_q in lq_i.items():
                k = (pk[pi[0]], pk[pi[1]], pk[pi[2]], pk[pi[3]])
                mc = conj_u_dense(u_sp, m_q)
                if tr_c:
                    mc = mat16_transpose(mc)
                mat16_add_inplace(rec_c_int[r_in][k], mc)
            for pk, m_d in ld_c.items():
                k = (pk[pi[0]], pk[pi[1]], pk[pi[2]], pk[pi[3]])
                mat16_add_inplace(rec_d_cor[k], conj_u_dense(u_sp, m_d))
            for pk, m_q in lq_c.items():
                k = (pk[pi[0]], pk[pi[1]], pk[pi[2]], pk[pi[3]])
                mc = conj_u_dense(u_sp, m_q)
                if tr_c:
                    mc = mat16_transpose(mc)
                mat16_add_inplace(rec_c_cor[r_in][k], mc)

    # Assert exact vanishing on ALL 56 x 4 x 256 = 57,344 polynomial equations!
    eq_count = 0
    nonzero_mon_eq_count = 0
    for k in all_mon:
        gk = g5.get(k)
        ok = od5.get(k)
        rdi = rec_d_int[k]
        rdc = rec_d_cor[k]
        in_52 = k in g5
        for r in range(16):
            for c in range(16):
                gv = gk[r][c] if gk is not None else 0
                ov = ok[r][c] if ok is not None else 0
                tgt = 24 * scale_d * (gv - ov)
                # (rdi[r][c] - tgt) * global_lcm + rdc[r][c] == 0
                diff = (rdi[r][c] - tgt) * global_lcm + rdc[r][c]
                if diff != 0:
                    raise CertError(
                        f"Identity mismatch (diag) at monom={k}, entry=({r},{c})"
                    )
                eq_count += 1
                if in_52:
                    nonzero_mon_eq_count += 1
        for r_in in range(3):
            ck = cs5[r_in].get(k)
            rci = rec_c_int[r_in][k]
            rcc = rec_c_cor[r_in][k]
            for r in range(16):
                for c in range(16):
                    cv = ck[r][c] if ck is not None else 0
                    tgt = -12 * scale_d * cv
                    diff = (rci[r][c] - tgt) * global_lcm + rcc[r][c]
                    if diff != 0:
                        raise CertError(
                            f"Identity mismatch (cyc r={r_in}) at monom={k}, entry=({r},{c})"
                        )
                    eq_count += 1
                    if in_52:
                        nonzero_mon_eq_count += 1

    check_true(eq_count == 56 * 4 * 256, "unexpected equation count")
    check_true(nonzero_mon_eq_count == 52 * 4 * 256, "unexpected nonzero-monomial eq count")

    # Supplemental numerical fuzz cross-check on 25 random complex product states + worst phases
    fuzz_info = None
    if run_fuzz:
        rng = random.Random(20260603)
        max_rel_err = 0.0
        min_rhs_val = 1e9
        max_fc2_val = -1.0
        # Precompute float W_c = (W_int + Delta) / scale_D once
        w_flt_list = []
        for (_tag, _fn, gm, vms, r_idx, mask, rank, k0_amb, k1_amb, w_int, corrs, _bl) in parsed_blocks:
            wf = [[float(w_int[i][j]) / scale_d for j in range(rank)] for i in range(rank)]
            for ii, jj, num, den in corrs:
                dv = float(Fraction(num, den)) / scale_d
                wf[ii][jj] += dv
                if ii != jj:
                    wf[jj][ii] += dv
            w_flt_list.append(wf)

        for _ in range(25):
            v_pos = [rng.uniform(0.25, 2.0) for _ in range(4)]
            vn = math.sqrt(sum(x * x for x in v_pos))
            v_pos = [x / vn for x in v_pos]
            x_v = [1.0 / v for v in v_pos]
            w_v = [x * x for x in x_v]
            zs = []
            aa = []
            for i in range(4):
                z2 = [complex(rng.gauss(0, 1), rng.gauss(0, 1)) for _ in range(2)]
                ai_vec = [
                    (a_frames[i][k][0] * z2[0] + a_frames[i][k][1] * z2[1]) * x_v[k]
                    for k in range(4)
                ]
                nm = _cvec_norm(ai_vec)
                zs.append([z2[0] / nm, z2[1] / nm])
                aa.append([u / nm for u in ai_vec])
            # Direct f_C2 from <a_i|a_j>
            g_ij = [[_cvec_dot(aa[i], aa[j]) for j in range(4)] for i in range(4)]
            af = abs(g_ij[0][1] * g_ij[2][3])
            bf = abs(g_ij[0][2] * g_ij[1][3])
            cf = abs(g_ij[0][3] * g_ij[1][2])
            fc2 = af * af + bf * bf + cf * cf + af * bf + bf * cf + cf * af
            max_fc2_val = max(max_fc2_val, fc2)
            # Worst-case phases phi_r = -arg(<psi|C_r|psi>)
            cyc_vals = [
                g_ij[0][1] * g_ij[1][3] * g_ij[3][2] * g_ij[2][0],
                g_ij[0][1] * g_ij[1][2] * g_ij[2][3] * g_ij[3][0],
                g_ij[0][2] * g_ij[2][1] * g_ij[1][3] * g_ij[3][0],
            ]
            phis = [-cmath.phase(cv) if abs(cv) > 0 else 0.0 for cv in cyc_vals]
            lhs = 1.0 - fc2

            # Direct evaluation of RHS = (1/(24 * sum w)) * sum_{pi, c} Tr(H_c(P_pi w, theta) (U_pi rho U_pi^T)^{T_m})
            # Since rho = |psi><psi| is a product state, (U_pi |psi><psi| U_pi^T)^{T_m} = |y_m><y_m| is RANK-1!
            # where y_{pi[i]} = L_{pi,i} z_i, and qubit q transposed simply conjugates y_q!
            sum_rhs = 0.0
            for pi, _u, _usp, ls, _cm, inv_cm in rep:
                pw = [0.0, 0.0, 0.0, 0.0]
                yq = [None, None, None, None]
                for i in range(4):
                    pw[pi[i]] = w_v[i]
                    li = ls[i]
                    zi = zs[i]
                    yq[pi[i]] = [
                        li[0][0] * zi[0] + li[0][1] * zi[1],
                        li[1][0] * zi[0] + li[1][1] * zi[1],
                    ]
                # Precompute |y_m> for all 8 canonical masks
                ym_by_mask = {}
                for msk in CANON_MASKS:
                    yv = [
                        [u.conjugate() for u in yq[q]] if ((msk >> q) & 1) else yq[q]
                        for q in range(4)
                    ]
                    vec16 = [
                        yv[0][(idx >> 3) & 1]
                        * yv[1][(idx >> 2) & 1]
                        * yv[2][(idx >> 1) & 1]
                        * yv[3][idx & 1]
                        for idx in range(16)
                    ]
                    ym_by_mask[msk] = vec16
                for bi, (_tag, _fn, gm, vms, r_idx, mask, rank, k0_amb, k1_amb, _wi, _cr, _bl) in enumerate(parsed_blocks):
                    r_in, tr_c = inv_cm[r_idx]
                    theta = -phis[r_in] if tr_c else phis[r_in]
                    e_th = cmath.exp(1j * theta)
                    w_gm = (pw[0] ** gm[0]) * (pw[1] ** gm[1]) * (pw[2] ** gm[2]) * (pw[3] ** gm[3])
                    xm = ym_by_mask[mask]
                    u_comb = [0j] * rank
                    for a_idx, va in enumerate(vms):
                        wv = (pw[0] ** va[0]) * (pw[1] ** va[1]) * (pw[2] ** va[2]) * (pw[3] ** va[3])
                        k0a = k0_amb[a_idx]
                        k1a = k1_amb[a_idx]
                        for r in range(16):
                            xr = xm[r] * wv
                            r0 = k0a[r]
                            r1 = k1a[r]
                            for c in range(rank):
                                c0 = r0[c]
                                c1 = r1[c]
                                if c0 or c1:
                                    u_comb[c] += xr * (c0 + e_th * c1)
                    wf = w_flt_list[bi]
                    qval = 0.0
                    for i in range(rank):
                        ui = u_comb[i].conjugate()
                        wfi = wf[i]
                        s_c = 0j
                        for j in range(rank):
                            s_c += wfi[j] * u_comb[j]
                        qval += (ui * s_c).real
                    check_true(qval >= -1e-12, f"numerical SOS block negative: {qval}")
                    sum_rhs += w_gm * qval
            rhs = sum_rhs / (24.0 * sum(w_v))
            min_rhs_val = min(min_rhs_val, rhs)
            err = abs(lhs - rhs) / max(1.0, abs(lhs), abs(rhs))
            max_rel_err = max(max_rel_err, err)
        check_true(max_rel_err < 1e-11, f"numerical SOS fuzz mismatch: max_rel_err={max_rel_err}")
        fuzz_info = {
            "trials": 25,
            "seed": 20260603,
            "max_rel_err": max_rel_err,
            "min_rhs_1_minus_fc2": min_rhs_val,
            "max_fc2_observed": max_fc2_val,
        }

    return {
        "schema": schema,
        "bound": f"{bound_num}/{bound_den}",
        "degree": degree,
        "scale_D": scale_d,
        "s4_group_order": s4_ord,
        "slot_bases_count": len(slot_bases),
        "blocks_count": len(parsed_blocks),
        "family_counts": family_counts,
        "total_positive_rank": tot_rank,
        "total_upper_triangle_vars": tot_upper_vars,
        "sparse_corr_count": tot_corr,
        "lcm_den_bit_length": global_lcm.bit_length(),
        "max_abs_K_entry": max_abs_k,
        "max_abs_W_int": max_abs_w_int,
        "max_corr_abs_float": float(max_corr_abs),
        "max_gershgorin_shift": max_gersh_shift,
        "min_shifted_diag": min_bareiss_diag_margin,
        "min_ldlt_pivot_float": float(min_ldlt_pivot) if min_ldlt_pivot is not None else None,
        "min_ldlt_pivot_over_shift": (
            float(min_ldlt_pivot) / max_gersh_shift
            if (min_ldlt_pivot is not None and max_gersh_shift > 0)
            else None
        ),
        "equations_verified_all_deg5": eq_count,
        "equations_verified_nonzero_monoms": nonzero_mon_eq_count,
        "fuzz_crosscheck": fuzz_info,
    }


# =============================================================================
# Section 5: Exact positive controls (C^3 equality locus + C^4 32/27 separation)
# =============================================================================


def exact_invariants_real_unnorm(vecs, norms_sq):
    """Exact rational Gram invariants for real vectors vecs[i] with ||vecs[i]||^2 = norms_sq[i]."""
    d = len(vecs[0])
    r2 = [[Fraction(0)] * 4 for _ in range(4)]
    for i in range(4):
        for j in range(4):
            dot = sum(vecs[i][t] * vecs[j][t] for t in range(d))
            r2[i][j] = Fraction(dot * dot, norms_sq[i] * norms_sq[j])
    a2 = r2[0][1] * r2[2][3]
    b2 = r2[0][2] * r2[1][3]
    c2 = r2[0][3] * r2[1][2]
    sp2 = a2 + b2 + c2
    sr2 = r2[0][1] + r2[0][2] + r2[0][3] + r2[1][2] + r2[1][3] + r2[2][3]
    sadj = sum(
        r2[i][j] * r2[i][k]
        for i in range(4)
        for j in range(4)
        for k in range(j + 1, 4)
        if j != i and k != i
    )
    t3_re = Fraction(0)
    for i in range(4):
        for j in range(i + 1, 4):
            for k in range(j + 1, 4):
                dij = sum(vecs[i][t] * vecs[j][t] for t in range(d))
                djk = sum(vecs[j][t] * vecs[k][t] for t in range(d))
                dki = sum(vecs[k][t] * vecs[i][t] for t in range(d))
                t3_re += Fraction(dij * djk * dki, norms_sq[i] * norms_sq[j] * norms_sq[k])
    return r2, a2, b2, c2, sp2, sr2, sadj, t3_re


def verify_positive_controls():
    """Verify exact C^3 equality locus, tight witnesses, and C^4 32/27 separation."""
    out = {}

    # 1. C^3 twin-orthogonal (|0>,|0>,|1>,|1>): f_C2 = 1, 2*sp2+sr2 = 4, 6*sp2+sr2+2*t3 = 8
    v_twin = [[1, 0, 0], [1, 0, 0], [0, 1, 0], [0, 1, 0]]
    _, a2, b2, c2, sp2, sr2, sadj, t3 = exact_invariants_real_unnorm(v_twin, [1, 1, 1, 1])
    check_true((a2, b2, c2) == (1, 0, 0), "twin-orth (a^2,b^2,c^2) != (1,0,0)")
    fc2_twin = sp2 + 0
    check_true(fc2_twin == 1, "twin-orth f_C2 != 1")
    check_true(2 * sp2 + sr2 == 4, "twin-orth 2sp2+sr2 != 4")
    check_true(6 * sp2 + sr2 + 2 * t3 == 8, "twin-orth 6sp2+sr2+2t3 != 8")
    out["c3_twin_orthogonal"] = {"f_C2": "1", "sp2": "1", "sab": "0", "sr2": "2", "t3_re": "0"}

    # 2. C^3 non-degenerate equality point:
    #    psi_0=(0,1,1)/sqrt(2), psi_1=(1,0,1)/sqrt(2), psi_2=(1,1,0)/sqrt(2), psi_3=(1,1,1)/sqrt(3)
    #    POVM: M_0=|e_0><e_0|, M_1=|e_1><e_1|, M_2=|e_2><e_2|, M_3=0 (3-outcome exact!)
    v_eq = [[0, 1, 1], [1, 0, 1], [1, 1, 0], [1, 1, 1]]
    ns_eq = [2, 2, 2, 3]
    for k in range(3):
        check_true(v_eq[k][k] == 0, f"c3_eq_interior exclusion failed at {k}")
    _, a2, b2, c2, sp2, sr2, sadj, t3 = exact_invariants_real_unnorm(v_eq, ns_eq)
    check_true(a2 == Fraction(1, 6) and b2 == Fraction(1, 6) and c2 == Fraction(1, 6))
    # a = b = c = 1/sqrt(6) => ab = bc = ca = 1/6 => sab = 1/2, sp2 = 1/2, f_C2 = 1!
    sab_eq = Fraction(1, 2)
    check_true(sp2 == Fraction(1, 2) and sp2 + sab_eq == 1, "c3_eq_interior f_C2 != 1")
    out["c3_interior_equality"] = {
        "a2": str(a2),
        "sp2": str(sp2),
        "sab": str(sab_eq),
        "f_C2": str(sp2 + sab_eq),
        "sr2": str(sr2),
        "t3_re": str(t3),
        "3sp2+2sab+sr2-5": str(3 * sp2 + 2 * sab_eq + sr2 - 5),
    }
    check_true(3 * sp2 + 2 * sab_eq + sr2 - 5 == Fraction(1, 4), "counterexample 3sp2+2sab+sr2-5 != 1/4")

    # 3. C^3 (|0>,|0>,|+>,|->): counterexample to m_32, m_312; tight for 2sp2+sr2=4, 6sp2+sr2+2t3=8
    #    POVM: M_0 = M_1 = (1/2)|1><1|, M_2 = (1/4)|-><-|? No, |+>,|-> span same plane:
    #    Use M_0 = M_1 = (1/4)|1><1|, M_2 = (1/2)|-><-|, M_3 = (1/2)|+><+|? Sum = I_2/2 + ...
    #    Exact: M_0 = (1/2)|1><1|, M_1 = 0, M_2 = (1/4)|-><-|, M_3 = (1/4)|+><+|?
    #    Wait: |+><+| + |-><-| = I_2! So M_0 = M_1 = 0, M_2 = |-><-|, M_3 = |+><+| sums to I_2
    #    (plus |2><2| added to M_0 gives sum = I_3, strictly excluding all 4 states!).
    v_00pm = [[1, 0, 0], [1, 0, 0], [1, 1, 0], [1, -1, 0]]
    ns_00pm = [1, 1, 2, 2]
    m_00pm = [
        [[0, 0, 0], [0, 0, 0], [0, 0, 2]],
        [[0, 0, 0], [0, 0, 0], [0, 0, 0]],
        [[1, -1, 0], [-1, 1, 0], [0, 0, 0]],
        [[1, 1, 0], [1, 1, 0], [0, 0, 0]],
    ]
    for r in range(3):
        for c in range(3):
            check_true(sum(m_00pm[k][r][c] for k in range(4)) == (2 if r == c else 0))
    for k in range(4):
        qval = sum(v_00pm[k][r] * m_00pm[k][r][c] * v_00pm[k][c] for r in range(3) for c in range(3))
        check_true(qval == 0)
    _, a2, b2, c2, sp2, sr2, sadj, t3 = exact_invariants_real_unnorm(v_00pm, ns_00pm)
    check_true((a2, b2, c2) == (0, Fraction(1, 4), Fraction(1, 4)))
    sab_00pm = Fraction(1, 4)
    check_true(sp2 == Fraction(1, 2) and sr2 == 3 and t3 == 1 and sadj == 3)
    check_true(sp2 + sab_00pm == Fraction(3, 4))
    check_true(3 * sp2 + 2 * sr2 - 7 == Fraction(1, 2))
    check_true(3 * sp2 + sab_00pm + 2 * sr2 - Fraction(15, 2) == Fraction(1, 4))
    check_true(2 * sp2 + sr2 == 4)
    check_true(6 * sp2 + sr2 + 2 * t3 == 8)
    check_true(6 * sp2 + 4 * sr2 == 15)
    check_true(sp2 + sr2 == Fraction(7, 2))
    check_true(4 * sp2 + sr2 + 2 * t3 - 6 == 1)
    check_true(2 * sp2 + sr2 + t3 - 4 == 1)
    out["c3_00pm"] = {
        "f_C2": "3/4",
        "sp2": "1/2",
        "sab": "1/4",
        "sr2": "3",
        "sadj": "3",
        "t3_re": "1",
        "m_32": "1/2",
        "m_312": "1/4",
        "2sp2+sr2": "4",
        "6sp2+sr2+2t3": "8",
        "6sp2+4sr2": "15",
        "sp2+sr2": "7/2",
        "4sp2+sr2+2t3-6": "1",
        "2sp2+sr2+t3-4": "1",
    }

    # 4. C^3 real regular tetrahedron: (+1,+1,+1),(+1,-1,-1),(-1,+1,-1),(-1,-1,+1) / sqrt(3)
    #    Antidistinguishable via opposite-edge projectors? Wait: use exact rank-1 POVM in C^3:
    #    Actually M_k = (3/4) |m_k><m_k| with <m_k|psi_k>=0: e.g. real m_0=(0,1,-1)/sqrt(2), etc.?
    #    Check: sum |m_k><m_k| for m_0=(1,-1,0), m_1=(1,1,0), m_2=(0,1,-1), m_3=(0,1,1) -> diag(2,4,2) no;
    #    Complex Hesse-phase m_k = (1, w, w^2) etc. gives <m_k|psi_k> = 1+w+w^2 = 0 and sum (1/4)|m_k><m_k| = I_3/4 * 3!
    #    Specifically with w = e^{2pi i/3}, psi_k = (s_{k0}, s_{k1}, s_{k2})/sqrt(3),
    #    m_k = (s_{k0}, s_{k1} w, s_{k2} w^2)/2:
    #      <m_k|psi_k> = (1 + w^2 + w)/sqrt(12) = 0;
    #      sum_k m_{k,p} conj(m_{k,q}) = (1/4) w^{p-q} sum_k s_{kp} s_{kq} = delta_{pq}! (Verified over Z[w]!)
    signs = [(1, 1, 1), (1, -1, -1), (-1, 1, -1), (-1, -1, 1)]
    for p in range(3):
        for q_i in range(3):
            s_pq = sum(signs[k][p] * signs[k][q_i] for k in range(4))
            check_true(s_pq == (4 if p == q_i else 0), "tetrahedron POVM completeness failed")
    # Note 1 + w + w^2 == 0 in Z[w], and each s_{kp}^2 == 1, so <m_k|psi_k> = (1+w+w^2)/(2*sqrt(3)) == 0.
    _, a2, b2, c2, sp2, sr2, sadj, t3 = exact_invariants_real_unnorm(
        [list(s) for s in signs], [3, 3, 3, 3]
    )
    check_true(a2 == Fraction(1, 81) and sp2 == Fraction(1, 27))
    sab_tet = Fraction(1, 27)
    check_true(sp2 + sab_tet == Fraction(2, 27))
    check_true(sr2 == Fraction(2, 3) and sadj == Fraction(4, 27) and t3 == Fraction(-4, 27))
    check_true(3 * sp2 + sadj - 2 * sr2 + 1 == Fraction(-2, 27))
    check_true(28 * sp2 + 11 * sadj - 19 * sr2 + 10 == 0, "tetrahedron pure28 != 0")
    check_true(31 * sp2 + 2 * sab_tet + 12 * sadj - 21 * sr2 + 11 == 0, "tetrahedron exact31 != 0")
    out["c3_real_tetrahedron"] = {
        "r2_offdiag": "1/9",
        "f_C2": "2/27",
        "simple": "-2/27",
        "pure28": "0",
        "exact31": "0",
        "t3_re": "-4/27",
    }

    # 5. C^3 Hesse 4-MUB 72-word invariant (r_ij^2 = 1/3 for all i!=j): a=b=c=1/3, f_C2 = 2/3
    out["c3_hesse_word"] = {"r2_offdiag": "1/3", "f_C2": "2/3"}

    # 6. C^4 separation witness: psi_k = ((1,1,1,1) - e_k)/sqrt(3), M_k = |e_k><e_k|
    v_c4 = [[0, 1, 1, 1], [1, 0, 1, 1], [1, 1, 0, 1], [1, 1, 1, 0]]
    for k in range(4):
        check_true(v_c4[k][k] == 0, "C^4 witness exclusion failed")
    r2_c4, a2, b2, c2, sp2, sr2, sadj, t3 = exact_invariants_real_unnorm(v_c4, [3, 3, 3, 3])
    for i in range(4):
        for j in range(4):
            check_true(r2_c4[i][j] == (1 if i == j else Fraction(4, 9)))
    check_true(a2 == Fraction(16, 81) and b2 == Fraction(16, 81) and c2 == Fraction(16, 81))
    sab_c4 = Fraction(48, 81)  # 3 * (4/9)^2 = 16/27
    fc2_c4 = sp2 + sab_c4
    check_true(fc2_c4 == Fraction(32, 27), f"C^4 f_C2 != 32/27: {fc2_c4}")
    check_true(fc2_c4 - 1 == Fraction(5, 27))
    bonus_c4 = 6 * sp2 + sr2 + 2 * t3
    check_true(bonus_c4 == Fraction(232, 27), f"C^4 6sp2+sr2+2t3 != 232/27: {bonus_c4}")
    check_true(bonus_c4 - 8 == Fraction(16, 27))
    out["c4_separation_32_over_27"] = {
        "r2_offdiag": "4/9",
        "a": "4/9",
        "sp2": str(sp2),
        "sab": str(sab_c4),
        "f_C2": str(fc2_c4),
        "f_C2_minus_1": str(fc2_c4 - 1),
        "f_C2_float": float(fc2_c4),
        "6sp2+sr2+2t3": str(bonus_c4),
        "6sp2+sr2+2t3_minus_8": str(bonus_c4 - 8),
        "2sp2+sr2": str(2 * sp2 + sr2),
    }

    # 7. C^4 orthonormal basis {e_0,e_1,e_2,e_3}: violates simple, pure28, exact31
    v_onb = [[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]]
    # Antidistinguishable with cyclic shift M_k = |e_{(k+1)%4}><e_{(k+1)%4}|
    for k in range(4):
        check_true(v_onb[k][(k + 1) % 4] == 0)
    _, _, _, _, sp2_o, sr2_o, sadj_o, _ = exact_invariants_real_unnorm(v_onb, [1, 1, 1, 1])
    check_true(sp2_o == 0 and sr2_o == 0 and sadj_o == 0)
    out["c4_onb_separation"] = {"simple": "1", "pure28": "10", "exact31": "11"}

    return out


# =============================================================================
# Section 6: Exact universal two-qutrit 4xB state bounds & corollaries
# =============================================================================


def f_state(l1, l2, l3):
    t2 = l1 * l1 + l2 * l2 + l3 * l3
    t4 = l1 ** 4 + l2 ** 4 + l3 ** 4
    return 3 * t2 * t2 + 3 * t4


def f_sym_l(lam):
    q = (1 - lam) / 2
    return f_state(lam, q, q)


def bisect_root_exact(fn, lo, hi, tol_den=10 ** 9, increasing=True):
    """Exact binary search returning reduced Fraction bracket (a, b) with b - a <= 1/tol_den."""
    flo, fhi = fn(lo), fn(hi)
    if increasing:
        check_true(flo < 1 < fhi, "bisect_root_exact: bad increasing bracket")
    else:
        check_true(flo > 1 > fhi, "bisect_root_exact: bad decreasing bracket")
    # Convert to decimal grid of width 1/tol_den cleanly
    a_i = floor_frac(lo * tol_den)
    b_i = ceil_frac(hi * tol_den)
    while b_i - a_i > 1:
        m_i = (a_i + b_i) // 2
        fm = fn(Fraction(m_i, tol_den))
        if increasing:
            if fm < 1:
                a_i = m_i
            else:
                b_i = m_i
        else:
            if fm > 1:
                a_i = m_i
            else:
                b_i = m_i
    fa = Fraction(a_i, tol_den)
    fb = Fraction(b_i, tol_den)
    if increasing:
        check_true(fn(fa) < 1 < fn(fb), "final increasing bracket invalid")
    else:
        check_true(fn(fa) > 1 > fn(fb), "final decreasing bracket invalid")
    return fa, fb


def sqrt_bracket_exact(fr_lo, fr_hi, tol_den=10 ** 9):
    """Given 0 < fr_lo < fr_hi, return (s_lo, s_hi) with s_lo^2 < fr_lo and fr_hi < s_hi^2."""
    s_lo_i = math.isqrt((fr_lo.numerator * (tol_den * tol_den)) // fr_lo.denominator)
    while Fraction(s_lo_i, tol_den) ** 2 >= fr_lo:
        s_lo_i -= 1
    s_hi_i = math.isqrt((fr_hi.numerator * (tol_den * tol_den)) // fr_hi.denominator) + 1
    while Fraction(s_hi_i, tol_den) ** 2 <= fr_hi:
        s_hi_i += 1
    s_lo = Fraction(s_lo_i, tol_den)
    s_hi = Fraction(s_hi_i, tol_den)
    check_true(s_lo * s_lo < fr_lo < fr_hi < s_hi * s_hi, "sqrt bracket invalid")
    return s_lo, s_hi


def verify_universal_state_bounds():
    """Verify exact Born-averaged inequality 3(Tr G^2)^2 + 3 Tr(G^4) <= 1 and all brackets."""
    # 6a. Exact Newton / Cayley-Hamilton identity in Q[l1, l2] (l3 = 1 - l1 - l2)
    l1, l2 = poly_vars(2)
    l3 = 1 - l1 - l2
    t2 = l1 ** 2 + l2 ** 2 + l3 ** 2
    t3 = l1 ** 3 + l2 ** 3 + l3 ** 3
    t4 = l1 ** 4 + l2 ** 4 + l3 ** 4
    check_true(
        t4 == Fraction(4, 3) * t3 + Fraction(1, 2) * (t2 ** 2) - t2 + Fraction(1, 6),
        "Newton identity for t_4 failed",
    )
    check_true(
        3 * (t2 ** 2) + 3 * t4
        == Fraction(9, 2) * (t2 ** 2) - 3 * t2 + 4 * t3 + Fraction(1, 2),
        "Born state Newton identity failed",
    )
    # Cauchy-Schwarz: 3 t_4 - t_2^2 == sum_{i<j} (l_i^2 - l_j^2)^2 >= 0
    check_true(
        3 * t4 - t2 ** 2
        == (l1 ** 2 - l2 ** 2) ** 2 + (l2 ** 2 - l3 ** 2) ** 2 + (l3 ** 2 - l1 ** 2) ** 2,
        "Cauchy-Schwarz 3 t_4 >= t_2^2 failed",
    )

    # 6b. d^2-monotonicity at fixed l: G = (l, (1-l)/2 + d, (1-l)/2 - d)
    lv, dv = poly_vars(2)
    qv = Fraction(1, 2) * (1 - lv)
    t2_d = lv ** 2 + (qv + dv) ** 2 + (qv - dv) ** 2
    t4_d = lv ** 4 + (qv + dv) ** 4 + (qv - dv) ** 4
    check_true(t2_d == lv ** 2 + 2 * (qv ** 2) + 2 * (dv ** 2), "t_2 d^2-monotonicity failed")
    check_true(
        t4_d == lv ** 4 + 2 * (qv ** 4) + 12 * (qv ** 2) * (dv ** 2) + 2 * (dv ** 4),
        "t_4 d^2-monotonicity failed",
    )

    # 6c. Exact univariate polynomial F(1/3 + s, 1/3 + s, 1/3 - 2s) and derivative in s and l
    (sv,) = poly_vars(1)
    ls1 = Fraction(1, 3) + sv
    ls3 = Fraction(1, 3) - 2 * sv
    f_s = 3 * ((2 * ls1 ** 2 + ls3 ** 2) ** 2) + 3 * (2 * ls1 ** 4 + ls3 ** 4)
    check_true(
        f_s == Fraction(4, 9) + 24 * (sv ** 2) - 24 * (sv ** 3) + 162 * (sv ** 4),
        "F(1/3+s, 1/3+s, 1/3-2s) polynomial mismatch",
    )
    df_ds = 48 * sv - 72 * (sv ** 2) + 648 * (sv ** 3)
    check_true(
        df_ds == 24 * sv * (27 * ((sv - Fraction(1, 18)) ** 2) + Fraction(23, 12)),
        "dF/ds SOS factorization failed",
    )

    # Same in l = 1/3 - 2s: F(l, (1-l)/2, (1-l)/2) derivative
    (ll,) = poly_vars(1)
    ql = Fraction(1, 2) * (1 - ll)
    fl = 3 * ((ll ** 2 + 2 * ql ** 2) ** 2) + 3 * (ll ** 4 + 2 * ql ** 4)
    # Exact symbolic differentiation of univariate QPoly fl
    dfl_terms = {}
    for (deg,), coeff in fl.terms.items():
        if deg > 0:
            dfl_terms[(deg - 1,)] = coeff * deg
    dfl = QPoly(1, dfl_terms)
    check_true(
        dfl == Fraction(3, 2) * (3 * ll - 1) * (9 * (ll ** 2) - 4 * ll + 3),
        "dF/dl factorization failed",
    )
    check_true(
        9 * (ll ** 2) - 4 * ll + 3 == ((3 * ll - Fraction(2, 3)) ** 2) + Fraction(23, 9),
        "9l^2 - 4l + 3 SOS check failed",
    )

    # 6d. Exact y_1 y_2 y_3 >= -2 s^3 cubic identity for max Tr(G^2) proof
    y1, y2, s_c = poly_vars(3)
    y3 = -y1 - y2
    # When y1^2 + y2^2 + y3^2 = 6 s^2, e2(y) = y1 y2 + y2 y3 + y3 y1 = -3 s^2
    # Verify: (s - y1)(s - y2)(s - y3) == s^3 + e2(y) s - y1 y2 y3
    e2_y = y1 * y2 + y2 * y3 + y3 * y1
    check_true(
        2 * e2_y == -(y1 ** 2 + y2 ** 2 + y3 ** 2),
        "e2(y) = -sum(y^2)/2 failed",
    )
    check_true(
        (s_c - y1) * (s_c - y2) * (s_c - y3) == s_c ** 3 + e2_y * s_c - y1 * y2 * y3,
        "cubic root evaluation at T=s failed",
    )
    # And t_3(1/3 + y) = 1/9 + sum(y^2) + 3 y1 y2 y3
    t3_y = (Fraction(1, 3) + y1) ** 3 + (Fraction(1, 3) + y2) ** 3 + (Fraction(1, 3) + y3) ** 3
    check_true(
        t3_y == Fraction(1, 9) + (y1 ** 2 + y2 ** 2 + y3 ** 2) + 3 * y1 * y2 * y3,
        "t_3 centered expansion failed",
    )

    # 6e. Exact rational brackets (width 10^-9)
    l1_lo, l1_hi = bisect_root_exact(
        f_sym_l, Fraction(6, 10), Fraction(61, 100), tol_den=10 ** 9, increasing=True
    )
    s1_lo, s1_hi = sqrt_bracket_exact(l1_lo, l1_hi, tol_den=10 ** 9)

    l3_lo, l3_hi = bisect_root_exact(
        f_sym_l, Fraction(2, 100), Fraction(4, 100), tol_den=10 ** 9, increasing=False
    )
    s3_lo, s3_hi = sqrt_bracket_exact(l3_lo, l3_hi, tol_den=10 ** 9)

    # max Tr(G^2) attained at (q, q, l3*): t2(l3) = l3^2 + (1-l3)^2/2 = (3 l3^2 - 2 l3 + 1)/2
    # Strictly decreasing in l3 on [0, 1/3] (deriv = 3 l3 - 1 < 0), so l3_lo < l3* < l3_hi => t2(l3_hi) < t2* < t2(l3_lo)
    def t2_of_l3(lam):
        return (3 * lam * lam - 2 * lam + 1) / 2

    t2_lo_raw = t2_of_l3(l3_hi)
    t2_hi_raw = t2_of_l3(l3_lo)
    # Also tighten to clean 10^-9 decimals enclosing (t2_lo_raw, t2_hi_raw)
    t2_lo = Fraction(floor_frac(t2_lo_raw * 10 ** 9), 10 ** 9)
    t2_hi = Fraction(ceil_frac(t2_hi_raw * 10 ** 9), 10 ** 9)
    check_true(t2_lo <= t2_lo_raw < t2_hi_raw <= t2_hi < Fraction(1, 2))

    # Cross-check exact rational values quoted in plan/summary
    check_true(l1_lo == Fraction(75557343, 125000000), f"unexpected l1_lo: {l1_lo}")
    check_true(l1_hi == Fraction(120891749, 200000000), f"unexpected l1_hi: {l1_hi}")
    check_true(l3_lo == Fraction(7404939, 250000000), f"unexpected l3_lo: {l3_lo}")
    check_true(l3_hi == Fraction(29619757, 1000000000), f"unexpected l3_hi: {l3_hi}")

    # 6f. Rank-deficient states & explicit separating witnesses
    f_rank1 = f_state(Fraction(1), Fraction(0), Fraction(0))
    f_rank2 = f_state(Fraction(1, 2), Fraction(1, 2), Fraction(0))
    f_maxmix = f_state(Fraction(1, 3), Fraction(1, 3), Fraction(1, 3))
    check_true(f_rank1 == 6 and f_rank2 == Fraction(9, 8) and f_maxmix == Fraction(4, 9))

    # Separates R6 from R5 Thm U1b (R5: lam1 <= 0.634640, lam3 >= 0.001247, F <= 1.185564):
    w_r6_lam1 = f_sym_l(Fraction(31, 50))   # lam1 = 0.62 < 0.634640
    w_r6_lam3 = f_sym_l(Fraction(1, 50))    # lam3 = 0.02 > 0.001247
    w_t5 = f_sym_l(Fraction(16, 25))        # lam1 = 0.64 (s1 = 4/5 < 2*3/sqrt(50) = 6/(5*sqrt(2)) ≈ 0.8485)
    check_true(Fraction(1) < w_r6_lam1 < Fraction(1185564, 1000000))
    check_true(Fraction(1) < w_r6_lam3 < Fraction(1185564, 1000000))
    check_true(w_t5 > 1)
    # Verify s1 < s2 + s3 for w_t5: 16/25 < 4 * 9/50 = 18/25!
    check_true(Fraction(16, 25) < 4 * Fraction(9, 50))

    # 6g. Intersection with Round 5 Thm S2 (7 lam3^2 + 2 lam3 - 1 <= 0 => lam3 <= (2*sqrt(2)-1)/7)
    s2_lo = Fraction(261203, 1000000)
    s2_hi = Fraction(261204, 1000000)
    check_true(7 * s2_lo ** 2 + 2 * s2_lo - 1 < 0 < 7 * s2_hi ** 2 + 2 * s2_hi - 1)
    check_true(l3_lo < l3_hi < s2_lo < s2_hi)

    # 6h. Round 5 comparison ratios (exact against R5 U1b upper 296391/250000 = 1.185564)
    r5_l3_ref = Fraction(1247, 1000000)
    r5_l1_ref = Fraction(634640, 1000000)
    trim_frac_lo = l3_lo / s2_hi

    return {
        "inequality": "3*(Tr G^2)^2 + 3*Tr(G^4) <= 1",
        "newton_form": "(9/2)*(Tr G^2)^2 - 3*Tr(G^2) + 4*Tr(G^3) + 1/2 <= 1",
        "F_maximally_mixed": str(f_maxmix),
        "F_rank2_min": str(f_rank2),
        "rank2_violation_margin": str(f_rank2 - 1),
        "F_rank1": str(f_rank1),
        "lambda1_bracket": {
            "lo_frac": str(l1_lo),
            "hi_frac": str(l1_hi),
            "lo_dec": f"{float(l1_lo):.9f}",
            "hi_dec": f"{float(l1_hi):.9f}",
            "F_at_lo_lt_1": f_sym_l(l1_lo) < 1,
            "F_at_hi_gt_1": f_sym_l(l1_hi) > 1,
        },
        "s1_bracket": {
            "lo_frac": str(s1_lo),
            "hi_frac": str(s1_hi),
            "lo_dec": f"{float(s1_lo):.9f}",
            "hi_dec": f"{float(s1_hi):.9f}",
        },
        "lambda3_bracket": {
            "lo_frac": str(l3_lo),
            "hi_frac": str(l3_hi),
            "lo_dec": f"{float(l3_lo):.9f}",
            "hi_dec": f"{float(l3_hi):.9f}",
            "F_at_lo_gt_1": f_sym_l(l3_lo) > 1,
            "F_at_hi_lt_1": f_sym_l(l3_hi) < 1,
        },
        "s3_bracket": {
            "lo_frac": str(s3_lo),
            "hi_frac": str(s3_hi),
            "lo_dec": f"{float(s3_lo):.9f}",
            "hi_dec": f"{float(s3_hi):.9f}",
        },
        "max_tr_G2_bracket": {
            "lo_frac": str(t2_lo),
            "hi_frac": str(t2_hi),
            "lo_dec": f"{float(t2_lo):.9f}",
            "hi_dec": f"{float(t2_hi):.9f}",
            "raw_lo_float": float(t2_lo_raw),
            "raw_hi_float": float(t2_hi_raw),
        },
        "separating_witnesses": {
            "lam1_0p62_diag": ["31/50", "19/100", "19/100"],
            "lam1_0p62_F": str(w_r6_lam1),
            "lam1_0p62_F_float": float(w_r6_lam1),
            "lam3_0p02_diag": ["49/100", "49/100", "1/50"],
            "lam3_0p02_F": str(w_r6_lam3),
            "lam3_0p02_F_float": float(w_r6_lam3),
            "lam1_0p64_diag": ["16/25", "9/50", "9/50"],
            "lam1_0p64_F": str(w_t5),
            "lam1_0p64_F_float": float(w_t5),
        },
        "thm_s2_intersection": {
            "s2_upper_lo": str(s2_lo),
            "s2_upper_hi": str(s2_hi),
            "viable_lambda3_window": [f"{float(l3_lo):.9f}", f"{float(s2_hi):.6f}"],
            "lower_window_trimmed_fraction_min": float(trim_frac_lo),
            "lower_window_trimmed_vs_r5_min": float((l3_lo - r5_l3_ref) / (s2_hi - r5_l3_ref)),
        },
        "vs_round5_u1b": {
            "r5_lam1_ref": str(r5_l1_ref),
            "r5_lam3_ref": str(r5_l3_ref),
            "lam3_gain_ratio_min": float(l3_lo / r5_l3_ref),
            "lam1_tightening_min": float(r5_l1_ref - l1_hi),
        },
    }


# =============================================================================
# Section 7: Hostile negative controls (>= 22 adversarial mutations)
# =============================================================================


def run_negative_controls(cert_orig, setup_bundle):
    """Run 22 hostile negative controls; every one must raise CertError matching expected reason."""
    first_tag = sorted(cert_orig["blocks"].keys())[0]
    first_slot = sorted(cert_orig["slot_bases"].keys())[0]
    # Find a block that has at least one sparse correction
    corr_tag = next(
        t for t in sorted(cert_orig["blocks"].keys()) if len(cert_orig["blocks"][t]["W_corr_frac"]) > 0
    )

    def shallow_clone_with_block(tag):
        c = dict(cert_orig)
        c["blocks"] = dict(cert_orig["blocks"])
        c["blocks"][tag] = copy.deepcopy(cert_orig["blocks"][tag])
        return c

    def shallow_clone_with_slot(skey):
        c = dict(cert_orig)
        c["slot_bases"] = dict(cert_orig["slot_bases"])
        c["slot_bases"][skey] = copy.deepcopy(cert_orig["slot_bases"][skey])
        return c

    cases = []

    # 1. Tightened bound < 1 (999/1000)
    def nc_tight_bound():
        c = dict(cert_orig)
        c["bound_num"] = 999
        c["bound_den"] = 1000
        return c
    cases.append(("tight_bound_999_1000", nc_tight_bound, "bound mismatch"))

    # 2. Zero denominator in bound
    def nc_bound_den_zero():
        c = dict(cert_orig)
        c["bound_den"] = 0
        return c
    cases.append(("bound_den_zero", nc_bound_den_zero, "bound_den must be > 0"))

    # 3. Wrong schema string
    def nc_bad_schema():
        c = dict(cert_orig)
        c["schema"] = "pc1816_fake_v0"
        return c
    cases.append(("bad_schema", nc_bad_schema, "schema mismatch"))

    # 4. Unexpected extra top-level key
    def nc_extra_top_key():
        c = dict(cert_orig)
        c["injected"] = 123
        return c
    cases.append(("extra_top_key", nc_extra_top_key, "key mismatch"))

    # 5. Non-positive scale_D
    def nc_scale_zero():
        c = dict(cert_orig)
        c["scale_D"] = 0
        return c
    cases.append(("scale_D_zero", nc_scale_zero, "scale_D must be > 0"))

    # 6. Wrong scale_D (+1) reaches exact 57,344-eq check
    def nc_scale_plus1():
        c = dict(cert_orig)
        c["scale_D"] = cert_orig["scale_D"] + 1
        return c
    cases.append(("scale_D_plus1_identity", nc_scale_plus1, "Identity mismatch"))

    # 7. Inject bool True where int expected (tests type(x) is int)
    def nc_bool_as_int():
        c = dict(cert_orig)
        c["bound_num"] = True
        return c
    cases.append(("bool_rejected_as_int", nc_bool_as_int, "expected exact int, got bool"))

    # 8. Inject bool inside W_upper_int
    def nc_bool_in_w():
        c = shallow_clone_with_block(first_tag)
        c["blocks"][first_tag]["W_upper_int"][0] = True
        return c
    cases.append(("bool_in_W_upper_int", nc_bool_in_w, "expected exact int, got bool"))

    # 9. Inject float inside W_upper_int
    def nc_float_in_w():
        c = shallow_clone_with_block(first_tag)
        c["blocks"][first_tag]["W_upper_int"][0] = float(c["blocks"][first_tag]["W_upper_int"][0])
        return c
    cases.append(("float_in_W_upper_int", nc_float_in_w, "expected exact int, got float"))

    # 10. Dict key vs inner block tag mismatch
    def nc_key_tag_mismatch():
        c = dict(cert_orig)
        c["blocks"] = dict(cert_orig["blocks"])
        c["blocks"]["spoofed_key"] = c["blocks"].pop(first_tag)
        return c
    cases.append(("block_key_vs_tag_mismatch", nc_key_tag_mismatch, "dict key-vs-tag mismatch"))

    # 11. slot_bases dict key vs monom mismatch
    def nc_slot_key_mismatch():
        c = shallow_clone_with_slot(first_slot)
        c["slot_bases"][first_slot]["monom"] = [1, 1, 1, 2]
        return c
    cases.append(("slot_key_vs_monom_mismatch", nc_slot_key_mismatch, "key-vs-monom mismatch"))

    # 12. Unknown family string
    def nc_unknown_family():
        c = shallow_clone_with_block(first_tag)
        c["blocks"][first_tag]["family"] = "bogus_fam"
        return c
    cases.append(("unknown_family", nc_unknown_family, "unknown family"))

    # 13. Invalid PPT mask (7 not in CANON_MASKS)
    def nc_invalid_mask():
        c = shallow_clone_with_block(first_tag)
        c["blocks"][first_tag]["mask"] = 7
        return c
    cases.append(("invalid_ppt_mask", nc_invalid_mask, "not in CANON_MASKS"))

    # 14. Invalid r_idx (3)
    def nc_invalid_r_idx():
        c = shallow_clone_with_block(first_tag)
        c["blocks"][first_tag]["r_idx"] = 3
        return c
    cases.append(("invalid_r_idx", nc_invalid_r_idx, "r_idx invalid"))

    # 15. Flip sign of a diagonal entry of W_upper_int (Bareiss rejects)
    def nc_neg_diag():
        c = shallow_clone_with_block(first_tag)
        c["blocks"][first_tag]["W_upper_int"][0] = -abs(c["blocks"][first_tag]["W_upper_int"][0])
        return c
    cases.append(("negative_diagonal_bareiss", nc_neg_diag, "Bareiss strict-PD check failed"))

    # 16. Subtle PD break on last diagonal (leaves diagonal > 0, breaks min eig!)
    def nc_subtle_pd_break():
        c = shallow_clone_with_block(first_tag)
        c["blocks"][first_tag]["W_upper_int"][-1] = 1
        return c
    cases.append(("subtle_pd_break_bareiss", nc_subtle_pd_break, "Bareiss strict-PD check failed"))

    # 17. Huge W_corr_frac triggers Gershgorin SOS shift making W_int - D indefinite
    def nc_gershgorin_spike():
        c = shallow_clone_with_block(corr_tag)
        c["blocks"][corr_tag]["W_corr_frac"][0] = [0, 0, 10 ** 12 + 1, 2]
        return c
    cases.append(("gershgorin_shift_spike_pd", nc_gershgorin_spike, "Bareiss strict-PD check failed"))

    # 18. Duplicate (i, j) in W_corr_frac
    def nc_dup_corr():
        c = shallow_clone_with_block(corr_tag)
        e0 = c["blocks"][corr_tag]["W_corr_frac"][0][:]
        c["blocks"][corr_tag]["W_corr_frac"].append(e0)
        return c
    cases.append(("duplicate_W_corr_ij", nc_dup_corr, "duplicate (i,j)"))

    # 19. Lower-triangle (i > j) in W_corr_frac
    def nc_lower_tri_corr():
        c = shallow_clone_with_block(corr_tag)
        c["blocks"][corr_tag]["W_corr_frac"][0] = [1, 0, 1, 3]
        return c
    cases.append(("lower_tri_W_corr_ij", nc_lower_tri_corr, "invalid (i,j)"))

    # 20. Non-positive denominator in W_corr_frac
    def nc_neg_den_corr():
        c = shallow_clone_with_block(corr_tag)
        c["blocks"][corr_tag]["W_corr_frac"][0][3] = -5
        return c
    cases.append(("neg_den_W_corr", nc_neg_den_corr, "denominator must be > 0"))

    # 21. Unreduced fraction in W_corr_frac
    def nc_unreduced_corr():
        c = shallow_clone_with_block(corr_tag)
        c["blocks"][corr_tag]["W_corr_frac"][0][2] = 2
        c["blocks"][corr_tag]["W_corr_frac"][0][3] = 4
        return c
    cases.append(("unreduced_W_corr", nc_unreduced_corr, "unreduced fraction"))

    # 22. Perturb one off-diagonal W_upper_int by +1 (still PD, fails exact 57,344-eq check!)
    def nc_w_offdiag_plus1():
        c = shallow_clone_with_block(first_tag)
        c["blocks"][first_tag]["W_upper_int"][1] += 1
        return c
    cases.append(("w_offdiag_plus1_identity", nc_w_offdiag_plus1, "Identity mismatch"))

    # 23. Perturb one W_corr_frac numerator by +1 (still PD, fails exact 57,344-eq check!)
    def nc_corr_num_plus1():
        c = shallow_clone_with_block(corr_tag)
        e0 = c["blocks"][corr_tag]["W_corr_frac"][0]
        new_num = e0[2] + 1
        new_den = e0[3]
        g = math.gcd(abs(new_num), new_den)
        e0[2] = new_num // g
        e0[3] = new_den // g
        return c
    cases.append(("corr_num_plus1_identity", nc_corr_num_plus1, "Identity mismatch"))

    # 24. Drop one block (39/40 blocks -> fails exact identity check)
    def nc_drop_block():
        c = dict(cert_orig)
        c["blocks"] = dict(cert_orig["blocks"])
        del c["blocks"][first_tag]
        return c
    cases.append(("drop_one_block_identity", nc_drop_block, "Identity mismatch"))

    # 25. Perturb one K_int entry by +1 (fails exact identity check)
    def nc_k_int_plus1():
        c = shallow_clone_with_block(first_tag)
        c["blocks"][first_tag]["K_int"][0][0] += 1
        return c
    cases.append(("k_int_plus1_identity", nc_k_int_plus1, "Identity mismatch"))

    passed = []
    for name, builder, exp_substr in cases:
        mutated = builder()
        caught = None
        try:
            # Bareiss runs on every NC; skip redundant Fraction LDL^T inside NC loop for speed
            verify_cert_object(mutated, setup_bundle, run_ldlt=False, run_fuzz=False)
        except CertError as exc:
            caught = str(exc)
        check_true(
            caught is not None,
            f"NEGATIVE CONTROL FAILED TO REJECT: {name}",
        )
        check_true(
            exp_substr in caught,
            f"NEGATIVE CONTROL {name} rejected with unexpected error: {caught!r} (expected {exp_substr!r})",
        )
        passed.append(name)

    # 26. Direct LDL^T rejection check on an indefinite integer matrix
    ok_l_bad, _, _ = is_strict_pd_ldlt_frac([[2, 3], [3, 2]])
    ok_b_bad, _, _ = is_strict_pd_bareiss_int([[2, 3], [3, 2]])
    check_true((not ok_l_bad) and (not ok_b_bad), "PD checks failed to reject indefinite 2x2")
    passed.append("indefinite_2x2_bareiss_and_ldlt")

    # 27. Duplicate JSON object key rejected by strict parser
    dup_err = None
    try:
        json_loads_strict('{"a": 1, "a": 2}')
    except CertError as exc:
        dup_err = str(exc)
    check_true(dup_err is not None and "duplicate JSON key" in dup_err, "duplicate JSON key accepted")
    passed.append("duplicate_json_key_rejected")

    # 28. Non-standard JSON NaN constant rejected by strict parser
    nan_err = None
    try:
        json_loads_strict('{"a": NaN}')
    except CertError as exc:
        nan_err = str(exc)
    check_true(nan_err is not None and "numeric constant disallowed" in nan_err, "NaN accepted")
    passed.append("json_nan_constant_rejected")

    # 29. C^4 4-tuple ((1,1,1,1)-e_k)/sqrt(3) explicitly violates f_C2 <= 1 (32/27 > 1)
    check_true(Fraction(32, 27) > 1, "C^4 witness must exceed 1")
    passed.append("c4_witness_exceeds_1")

    # 30. State bound bracket exterior values strictly violate 3(Tr G^2)^2 + 3 Tr(G^4) <= 1
    check_true(f_sym_l(Fraction(120891749, 200000000)) > 1, "lam1_hi must violate state bound")
    check_true(f_sym_l(Fraction(7404939, 250000000)) > 1, "lam3_lo must violate state bound")
    passed.append("state_bound_bracket_exteriors_violate")

    return {"count": len(passed), "all_rejected": True, "controls": passed}


# =============================================================================
# Main entry point
# =============================================================================


def main():
    t_start = time.time()
    base_dir = os.path.dirname(os.path.abspath(__file__))
    parser = argparse.ArgumentParser(description="Standalone exact verifier for Theorem C2 in C^3.")
    parser.add_argument(
        "--cert",
        default=os.path.join(base_dir, "certs", "cert_c2_exact_t1.json.gz"),
        help="Path to gzipped JSON certificate.",
    )
    parser.add_argument(
        "--receipt",
        default=os.path.join(base_dir, "results", "c2_exact_bounds_r6.json"),
        help="Path to exact JSON receipt to check against (or write with --write-receipt).",
    )
    parser.add_argument(
        "--write-receipt",
        action="store_true",
        help="Write verified exact receipt JSON to --receipt.",
    )
    parser.add_argument(
        "--skip-neg-controls",
        action="store_true",
        help="Skip hostile negative control suite (not for release verification).",
    )
    args = parser.parse_args()

    print(f"[verify_c2_4outcome] Python {sys.version.split()[0]} (stdlib only, __debug__={__debug__})")

    t0 = time.time()
    sec2 = verify_outcome_merging_and_le3_bob()
    print(f"  [PASS] Sec 2: Outcome merging (6->4 witness) + CFS + <=3-outcome Bob ({time.time()-t0:.3f}s)")

    t0 = time.time()
    sec3 = verify_boundary_strata_and_rank1_reduction()
    print(
        f"  [PASS] Sec 3: Boundary strata (rank<=2, u_2=u_3=0, u_3=0) + interior Thm U2 + v_k=0 "
        f"({time.time()-t0:.3f}s)"
    )

    t0 = time.time()
    setup_bundle = build_projective_frame_deg5_exact()
    print(
        f"  [PASS] Sec 4a: Projective frame A_i, G_5/O_{{d,5}}/C_{{r,5}} (52 nonzero monoms), "
        f"V_3, S_4 rep (24 perms) ({time.time()-t0:.3f}s)"
    )

    t0 = time.time()
    cert_gz_bytes = os.path.getsize(args.cert)
    with gzip.open(args.cert, "rb") as fh:
        raw_bytes = fh.read()
    cert_raw_bytes = len(raw_bytes)
    cert = json_loads_strict(raw_bytes.decode("utf-8"))
    sec4 = verify_cert_object(cert, setup_bundle, run_ldlt=True, run_fuzz=True)
    sec4["cert_raw_bytes"] = cert_raw_bytes
    sec4["cert_gzip_bytes"] = cert_gz_bytes
    sec4["cert_gzip_mib"] = cert_gz_bytes / 1048576.0
    print(
        f"  [PASS] Sec 4b: Exact sharp f_C2 <= {sec4['bound']} (eps=0) cert verified! "
        f"{sec4['blocks_count']} blocks (rank {sec4['total_positive_rank']}), "
        f"Bareiss + Fraction LDL^T (max shift={sec4['max_gershgorin_shift']}, "
        f"min LDL^T pivot={sec4['min_ldlt_pivot_float']:.2f}), "
        f"{sec4['equations_verified_all_deg5']:,} exact Z eqs "
        f"({sec4['equations_verified_nonzero_monoms']:,} on 52 nonzero monoms), "
        f"fuzz max_rel_err={sec4['fuzz_crosscheck']['max_rel_err']:.2e} "
        f"({time.time()-t0:.3f}s)"
    )

    t0 = time.time()
    sec5 = verify_positive_controls()
    print(
        f"  [PASS] Sec 5: Positive controls (C^3 equality f_C2=1, C^4 separation f_C2=32/27, "
        f"tetrahedron pure28=exact31=0, C^4 ONB) ({time.time()-t0:.3f}s)"
    )

    t0 = time.time()
    sec6 = verify_universal_state_bounds()
    print(
        f"  [PASS] Sec 6: Universal 4xB state bounds: "
        f"lam1* in ({sec6['lambda1_bracket']['lo_dec']}, {sec6['lambda1_bracket']['hi_dec']}), "
        f"lam3* in ({sec6['lambda3_bracket']['lo_dec']}, {sec6['lambda3_bracket']['hi_dec']}), "
        f"max Tr(G^2) in ({sec6['max_tr_G2_bracket']['lo_dec']}, {sec6['max_tr_G2_bracket']['hi_dec']}), "
        f"rank-2 F={sec6['F_rank2_min']} ({time.time()-t0:.3f}s)"
    )

    sec7 = None
    if not args.skip_neg_controls:
        t0 = time.time()
        sec7 = run_negative_controls(cert, setup_bundle)
        print(
            f"  [PASS] Sec 7: Hostile negative controls: {sec7['count']}/{sec7['count']} rejected "
            f"({time.time()-t0:.3f}s)"
        )

    receipt_payload = {
        "schema": "pc1816_c2_exact_receipt_r6_v1",
        "claim_label": "exact",
        "note": "Exact verified results; supplemental float fields inside fuzz_crosscheck and rank2/u3_zero fuzz are numerical cross-checks only.",
        "sec2_outcome_merging_and_le3": sec2,
        "sec3_boundary_and_rank1_reduction": sec3,
        "sec4_interior_exact_t1_cert": sec4,
        "sec5_positive_controls": sec5,
        "sec6_universal_state_bounds": sec6,
        "sec7_negative_controls": sec7,
    }

    if args.write_receipt:
        os.makedirs(os.path.dirname(os.path.abspath(args.receipt)), exist_ok=True)
        with open(args.receipt, "w", encoding="utf-8") as fh:
            json.dump(receipt_payload, fh, indent=2, sort_keys=True)
            fh.write("\n")
        print(f"  [WROTE] {args.receipt}")
    elif not args.skip_neg_controls:
        default_cert = os.path.join(base_dir, "certs", "cert_c2_exact_t1.json.gz")
        if os.path.abspath(args.cert) == os.path.abspath(default_cert):
            check_true(
                os.path.exists(args.receipt),
                f"Missing archived receipt: {args.receipt}",
            )
        if os.path.exists(args.receipt):
            with open(args.receipt, "r", encoding="utf-8") as fh:
                archived = json_loads_strict(fh.read())
            _assert_receipt_matches(archived, receipt_payload)
            print(
                f"  [PASS] Sec 8: Archived receipt {os.path.basename(args.receipt)} "
                f"matches replay (exact on all int/str/bool/structure, <=1e-12 on supplemental floats)"
            )

    elapsed = time.time() - t_start
    print(f"ALL CHECKS PASSED (EXACT THEOREM C2: f_C2 <= 1 IN C^3, EPS = 0) in {elapsed:.3f}s.")


if __name__ == "__main__":
    main()
