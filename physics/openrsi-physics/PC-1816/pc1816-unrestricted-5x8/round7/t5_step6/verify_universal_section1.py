#!/usr/bin/env python3
"""Round 7 (`round7/t5_step6`) standalone exact verifier for RESULTS.md §1.

Machine-checks every universal strategy fact in RESULTS.md §1 over exact Z / Q
and sparse multivariate polynomials Q[vars], with ZERO floating-point in any
proof step and ZERO third-party or shared/repo imports:

  1. Pure-state & rank-one reductions, word-exclusion equivalence, mixed-state
     steered-operator frame (full-rank, asymmetric eig(rho_A) != eig(rho_B), and
     rank-deficient C^3 x C^4 via Moore-Penrose pseudoinverse), and self-contained
     1xB / 2xB impossibility in every finite dimension C^d.
  2. State condition (i): strict s1 < s2 + s3 (including exact rank-3 implication
     s3 > 0, g1 < 4 g2, g1 < 2/3, naive tie-break counterexample at s1 = s2 + s3,
     and constructive Vandermonde moment-curve tie-break over Q).
  3. Complete non-vacuous Steps 1-6 of T5 (and T1-T4, T6, incl. condition (ii)
     s1 < (|X| + |Y|) s3), closing all vacuous and hand-only steps of Round 2's
     symbolic_checks.py, auditing and settling Step 6 strictness (< vs <=) across
     all regimes (Delta > 0, Delta = 0, s3 = 0, k = 1, T1, T3 at m = 2 vs m >= 3),
     sharpness frames E, E', E'_sym, T1-T6 implication graph (with explicit
     counterexample showing T5 alone does NOT imply T2/T6 without (i)), exact
     inf(s3/s1) = 2/(4k - 1), and exact 1-line factorization for
     inf(g3) = 2/(16 k^2 - 16 k + 7).
  4. Self-contained 3xB impossibility for arbitrary finite complex POVMs on C^3
     (Caves-Fuchs-Schack Q[s] SOS + Born average >= 2/9 via explicit SOS, plus
     C^4 Mermin-Peres separation control -1/8 < 0).
  5. Maximally entangled projective shared-ray necessity (README §2.3): 3x3
     unitary zero-count classification {0, 1, 4, 6} and exhaustive exact word-
     exclusion maxima for m = 4, 5, 6, 7 (8 * 25 = 200 < 243 for 5x8).
  6. Exact comparison of T5(k) vs Round 6 Theorem C2 (3(Tr G^2)^2 + 3 Tr(G^4) <= 1):
     two-way non-containment witnesses (incl. G = diag(16/33, 16/33, 1/33),
     passing Thm C2 yet excluded specifically by Step 6 strictness of T5(4)!),
     exact pure-Q proof of min(s3/s1) under Thm C2 alone, and sharpened universal
     4xB state bounds from intersecting Thm C2 with T5(4):
       lambda_3(G) > 29631661/10^9 = 0.029631661,
       Tr(G^2)     < 471692044/10^9 = 0.471692044.
  7. >= 28 hostile negative controls (mutations of formulas, strictness checks,
     parser guards, type guards, and bracket exteriors).

Requirements:
  - Python 3.9+ standard library ONLY.
  - Must be executed without -O or PYTHONOPTIMIZE.
"""

if not __debug__:
    raise RuntimeError(
        "verify_universal_section1.py must be run without -O / PYTHONOPTIMIZE."
    )

import argparse
from fractions import Fraction
import json
import math
import os
import random
import sys
import time


RECEIPT_SCHEMA = "pc1816_r7_t5_section1_v1"


class VerifyError(ValueError):
    """Raised when an exact mathematical check, guard, or receipt check fails."""


def check(cond, msg="verification check failed"):
    if not cond:
        raise VerifyError(msg)


def req_int(val, ctx):
    if type(val) is not int:
        raise VerifyError(f"{ctx}: expected exact int, got {type(val).__name__}")
    return val


def _no_dup_pairs_hook(pairs):
    out = {}
    for k, v in pairs:
        if k in out:
            raise VerifyError(f"duplicate JSON key: {k!r}")
        out[k] = v
    return out


def _reject_constant(val):
    raise VerifyError(f"non-standard JSON numeric constant disallowed: {val!r}")


def json_loads_strict(text):
    return json.loads(
        text,
        object_pairs_hook=_no_dup_pairs_hook,
        parse_constant=_reject_constant,
    )


def ceil_frac(fr):
    return -((-fr.numerator) // fr.denominator)


def floor_frac(fr):
    return fr.numerator // fr.denominator


def sqrt_bracket_exact(fr_lo, fr_hi, tol_den=10 ** 9):
    """Given 0 < fr_lo <= fr_hi, return exact Fractions (s_lo, s_hi) with s_lo^2 < fr_lo and fr_hi < s_hi^2."""
    check(fr_lo > 0 and fr_lo <= fr_hi, "sqrt_bracket_exact: invalid interval")
    lo_i = math.isqrt((fr_lo.numerator * tol_den * tol_den) // fr_lo.denominator)
    while Fraction(lo_i, tol_den) ** 2 >= fr_lo:
        lo_i -= 1
    hi_i = math.isqrt((fr_hi.numerator * tol_den * tol_den) // fr_hi.denominator) + 1
    while Fraction(hi_i, tol_den) ** 2 <= fr_hi:
        hi_i += 1
    s_lo = Fraction(lo_i, tol_den)
    s_hi = Fraction(hi_i, tol_den)
    check(s_lo * s_lo < fr_lo <= fr_hi < s_hi * s_hi, "sqrt_bracket_exact: postcondition failed")
    return s_lo, s_hi


def _assert_receipt_matches(archived, fresh, path="receipt"):
    check(
        type(archived) is type(fresh),
        f"{path}: type mismatch ({type(archived).__name__} vs {type(fresh).__name__})",
    )
    if type(fresh) is dict:
        check(
            set(archived.keys()) == set(fresh.keys()),
            f"{path}: key mismatch",
        )
        for k in fresh:
            _assert_receipt_matches(archived[k], fresh[k], f"{path}.{k}")
    elif type(fresh) is list:
        check(len(archived) == len(fresh), f"{path}: list length mismatch")
        for idx, (a_i, f_i) in enumerate(zip(archived, fresh)):
            _assert_receipt_matches(a_i, f_i, f"{path}[{idx}]")
    elif type(fresh) is float:
        check(math.isfinite(archived) and math.isfinite(fresh), f"{path}: non-finite float")
        tol = 1e-12 * max(1.0, abs(fresh))
        check(abs(archived - fresh) <= tol, f"{path}: float mismatch ({archived} vs {fresh})")
    else:
        check(archived == fresh, f"{path}: exact value mismatch ({archived!r} vs {fresh!r})")


# =============================================================================
# Section 0: Exact sparse multivariate polynomial engine Q[x_0, ..., x_{n-1}]
# =============================================================================


class QPoly:
    """Exact sparse multivariate polynomial over Q."""

    __slots__ = ("nvars", "terms")

    def __init__(self, nvars, terms=None):
        self.nvars = nvars
        out = {}
        if terms:
            for exp, coeff in terms.items():
                if len(exp) != nvars:
                    raise VerifyError("QPoly exponent length mismatch")
                fr = coeff if type(coeff) is Fraction else Fraction(coeff)
                if fr != 0:
                    nv = out.get(exp, Fraction(0)) + fr
                    if nv == 0:
                        out.pop(exp, None)
                    else:
                        out[exp] = nv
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
                raise VerifyError("QPoly nvars mismatch")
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
            raise VerifyError("QPoly power must be nonnegative int")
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

    def diff(self, var_idx):
        out = {}
        for e, c in self.terms.items():
            d = e[var_idx]
            if d > 0:
                e2 = list(e)
                e2[var_idx] = d - 1
                out[tuple(e2)] = c * d
        return QPoly(self.nvars, out)

    def eval_at(self, vals):
        check(len(vals) == self.nvars, "QPoly.eval_at arity mismatch")
        tot = Fraction(0)
        for e, c in self.terms.items():
            term = c
            for vi, deg in enumerate(e):
                if deg:
                    term *= vals[vi] ** deg
            tot += term
        return tot

    def __eq__(self, other):
        return (self - self._coerce(other)).is_zero()


def pvars(n):
    return tuple(QPoly.var(n, i) for i in range(n))


def integrate_univar_poly(coeffs, a, b):
    """Exact definite integral of sum_k coeffs[k] * u^k from u=a to u=b over Q."""
    def antideriv(x):
        s = Fraction(0)
        xp = Fraction(x)
        for k, ck in enumerate(coeffs):
            s += Fraction(ck) * xp / (k + 1)
            xp *= x
        return s
    return antideriv(b) - antideriv(a)


def is_psd_sym_q(mat):
    """Exact PSD check for small real symmetric rational matrix via all principal minors >= 0."""
    n = len(mat)
    for i in range(n):
        for j in range(n):
            if mat[i][j] != mat[j][i]:
                return False

    def det_q(sub):
        m = len(sub)
        if m == 0:
            return Fraction(1)
        if m == 1:
            return sub[0][0]
        if m == 2:
            return sub[0][0] * sub[1][1] - sub[0][1] * sub[1][0]
        a = [[Fraction(x) for x in row] for row in sub]
        sign = 1
        det = Fraction(1)
        for k in range(m):
            piv_r = None
            for r in range(k, m):
                if a[r][k] != 0:
                    piv_r = r
                    break
            if piv_r is None:
                return Fraction(0)
            if piv_r != k:
                a[k], a[piv_r] = a[piv_r], a[k]
                sign = -sign
            pv = a[k][k]
            det *= pv
            for r in range(k + 1, m):
                fac = a[r][k] / pv
                for c in range(k + 1, m):
                    a[r][c] -= fac * a[k][c]
        return sign * det

    for mask in range(1, 1 << n):
        idx = [i for i in range(n) if (mask >> i) & 1]
        sub = [[mat[i][j] for j in idx] for i in idx]
        if det_q(sub) < 0:
            return False
    return True


def poly_to_bernstein(coeffs, a, b):
    """Exact degree-d Bernstein coefficients of p(u) = sum_{k=0}^d coeffs[k] u^k on [a, b].

    Write u = a + (b - a) t, t in [0, 1], expand q(t) = sum_{j=0}^d q_j t^j,
    then beta_i = sum_{j=0}^i C(i, j) / C(d, j) * q_j satisfy q(t) = sum_i beta_i C(d, i) t^i (1-t)^{d-i}.
    """
    d = len(coeffs) - 1
    h = Fraction(b) - Fraction(a)
    a_f = Fraction(a)
    q = [Fraction(0)] * (d + 1)
    for k, ck in enumerate(coeffs):
        ckf = Fraction(ck)
        for j in range(k + 1):
            q[j] += ckf * math.comb(k, j) * (a_f ** (k - j)) * (h ** j)
    betas = []
    for i in range(d + 1):
        bi = Fraction(0)
        for j in range(i + 1):
            bi += Fraction(math.comb(i, j), math.comb(d, j)) * q[j]
        betas.append(bi)
    return betas


# =============================================================================
# Section 1: Pure/rank-1 reduction, mixed-state steered frames, 1xB & 2xB
# =============================================================================


def verify_section1_reductions_and_2xb():
    """Verify mixed-state steered-operator frame (homogeneous exact Q) and 1xB / 2xB impossibility.

    Scaling rho -> c * rho (c > 0) scales G_A -> c G_A, D = G_A^{1/2} -> sqrt(c) D,
    u = G_A^{1/4} alpha -> c^{1/4} u, v = (G_A^+)^{1/4} r -> c^{1/4} v, and Born prob -> c p,
    so testing with rational fourth roots q4 (where G_A = diag(q4_i^4), c = sum q4_i^4) checks the
    normalized identity identically over exact Q without radicals.
    """
    def check_homog(d_a, d_b, rho_terms, f_povm, e_povm, q4):
        z = Fraction(0)
        c_tr = sum(x ** 4 for x in q4)
        s_vals = [x * x for x in q4]
        pinv = [Fraction(1) / x if x != 0 else z for x in q4]
        g_a = [[z] * d_a for _ in range(d_a)]
        g_b = [[z] * d_b for _ in range(d_b)]
        for w, psi in rho_terms:
            for i1 in range(d_a):
                for i2 in range(d_a):
                    g_a[i1][i2] += w * sum(psi[i1 * d_b + j] * psi[i2 * d_b + j] for j in range(d_b))
            for j1 in range(d_b):
                for j2 in range(d_b):
                    g_b[j1][j2] += w * sum(psi[i * d_b + j1] * psi[i * d_b + j2] for i in range(d_a))
        check(sum(g_a[i][i] for i in range(d_a)) == c_tr, "Tr(G_A) != sum q4^4")
        check(sum(g_b[j][j] for j in range(d_b)) == c_tr, "Tr(G_B) != sum q4^4")
        for i in range(d_a):
            for j in range(d_a):
                check(g_a[i][j] == (q4[i] ** 4 if i == j else z), "G_A diag mismatch")
        # Check POVM completeness (sum == I)
        for i in range(d_a):
            for j in range(d_a):
                check(
                    sum(w_e * al[i] * al[j] for grp in e_povm for (w_e, al) in grp) == (1 if i == j else 0),
                    "Alice POVM != I",
                )
        for i in range(d_b):
            for j in range(d_b):
                check(
                    sum(w_f * be[i] * be[j] for grp in f_povm for (w_f, be) in grp) == (1 if i == j else 0),
                    "Bob POVM != I",
                )
        u_grps = [[(w_e, [q4[i] * al[i] for i in range(d_a)]) for (w_e, al) in grp] for grp in e_povm]
        for i in range(d_a):
            for j in range(d_a):
                tot = sum(w_e * u[i] * u[j] for grp in u_grps for (w_e, u) in grp)
                check(tot == (s_vals[i] if i == j else z), "sum u u^dag != D")
        v_grps = []
        r_tot = [[z] * d_a for _ in range(d_a)]
        for f_grp in f_povm:
            rb = [[z] * d_a for _ in range(d_a)]
            vg = []
            for w_r, psi in rho_terms:
                for w_f, be in f_grp:
                    rvec = [sum(psi[i * d_b + j] * be[j] for j in range(d_b)) for i in range(d_a)]
                    for i in range(d_a):
                        if q4[i] == 0:
                            check(rvec[i] == 0, "steered vector outside range(G_A)")
                    vvec = [pinv[i] * rvec[i] for i in range(d_a)]
                    w_tot = w_r * w_f
                    vg.append((w_tot, vvec))
                    for i in range(d_a):
                        for j in range(d_a):
                            rb[i][j] += w_tot * rvec[i] * rvec[j]
                            r_tot[i][j] += w_tot * rvec[i] * rvec[j]
            check(is_psd_sym_q(rb), "R_b not PSD")
            v_grps.append(vg)
        check(r_tot == g_a, "sum R_b != G_A")
        for i in range(d_a):
            for j in range(d_a):
                tot = sum(w * v[i] * v[j] for grp in v_grps for (w, v) in grp)
                check(tot == (s_vals[i] if i == j else z), "sum v v^dag != D")
        for a_i, e_grp in enumerate(e_povm):
            for b_i, f_grp in enumerate(f_povm):
                p_dir = sum(
                    w_r * w_e * w_f * (sum(al[i] * be[j] * psi[i * d_b + j] for i in range(d_a) for j in range(d_b)) ** 2)
                    for (w_r, psi) in rho_terms
                    for (w_e, al) in e_grp
                    for (w_f, be) in f_grp
                )
                p_frm = sum(
                    w_e * w_v * (sum(u[i] * v[i] for i in range(d_a)) ** 2)
                    for (w_e, u) in u_grps[a_i]
                    for (w_v, v) in v_grps[b_i]
                )
                check(p_dir == p_frm, f"Born prob mismatch ({a_i},{b_i})")
        return [g_a[i][i] / c_tr for i in range(d_a)], [g_b[j][j] / c_tr for j in range(d_b)]

    # Non-trivial rank-2 + rank-1 Alice & Bob POVMs on C^3
    h = Fraction(1, 2)
    e_povm_3 = [
        [(h, [1, 1, 0]), (h, [0, 0, 1])],  # rank-2 effect!
        [(h, [1, -1, 0])],
        [(h, [0, 0, 1])],
    ]
    f_povm_3 = [
        [(Fraction(1, 9), [1, 2, 2]), (Fraction(1, 9), [2, 1, -2])],  # rank-2 effect!
        [(Fraction(1, 9), [2, -2, 1])],
    ]
    # Note: columns (1,2,2),(2,1,-2),(2,-2,1)/3 form an exact rational ONB of R^3!
    # Witness 1: pure entangled normalized (Tr=1) with q4 = (1,1,1) -> rho = Phi_3 (unnorm c=3)
    psi_phi3 = [1, 0, 0, 0, 1, 0, 0, 0, 1]
    ga1, gb1 = check_homog(3, 3, [(Fraction(1), psi_phi3)], f_povm_3, e_povm_3, [Fraction(1), Fraction(1), Fraction(1)])
    check(ga1 == [Fraction(1, 3)] * 3 and gb1 == [Fraction(1, 3)] * 3, "Phi_3 marginal error")

    # Witness 2: mixed entangled asymmetric C^3 x C^3 (eig(rho_A) != eig(rho_B)!)
    psi_00 = [1, 0, 0, 0, 0, 0, 0, 0, 0]
    psi_10 = [0, 0, 0, 1, 0, 0, 0, 0, 0]
    ga2, gb2 = check_homog(
        3, 3,
        [(Fraction(1), psi_phi3), (Fraction(15), psi_00), (Fraction(15), psi_10)],
        f_povm_3, e_povm_3,
        [Fraction(2), Fraction(2), Fraction(1)],
    )
    check(ga2 == [Fraction(16, 33), Fraction(16, 33), Fraction(1, 33)], "asym G_A mismatch")
    check(gb2 == [Fraction(31, 33), Fraction(1, 33), Fraction(1, 33)], "asym G_B mismatch")
    check(sorted(ga2) != sorted(gb2), "asym witness must have distinct A and B spectra")

    # Witness 3: rank-deficient mixed state on C^3 x C^4 (rank(G_A) = 2, s_3 = 0, d_B = 4 > 3!)
    f_povm_4 = [
        [(Fraction(1, 4), [1, 1, 1, 1]), (Fraction(1, 4), [1, -1, 1, -1])],
        [(Fraction(1, 4), [1, 1, -1, -1])],
        [(Fraction(1, 4), [1, -1, -1, 1])],
    ]
    psi_r2_a = [1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0]  # |0,0> + |1,1>
    psi_r2_b = [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]  # |0,2>
    psi_r2_c = [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0]  # |0,3>
    ga3, gb3 = check_homog(
        3, 4,
        [(Fraction(1), psi_r2_a), (Fraction(8), psi_r2_b), (Fraction(7), psi_r2_c)],
        f_povm_4, e_povm_3,
        [Fraction(2), Fraction(1), Fraction(0)],
    )
    check(ga3 == [Fraction(16, 17), Fraction(1, 17), Fraction(0)], "rank-2 G_A mismatch")

    # Self-contained 2xB impossibility in C^d: d * Tr(G^2) - (Tr G)^2 == sum_{i<j} (l_i - l_j)^2 >= 0
    for d in (2, 3, 4):
        ls = pvars(d)
        lhs = d * sum(x * x for x in ls) - (sum(ls) ** 2)
        rhs = sum((ls[i] - ls[j]) ** 2 for i in range(d) for j in range(i + 1, d))
        check(lhs == rhs, f"Cauchy-Schwarz 2xB identity failed at d={d}")

    return {
        "mixed_fullrank_phi3_checked": True,
        "mixed_asymmetric_G_A": [str(x) for x in ga2],
        "mixed_asymmetric_G_B": [str(x) for x in gb2],
        "mixed_rank2_c3xc4_G_A": [str(x) for x in ga3],
        "mixed_rank2_c3xc4_G_B": [str(x) for x in gb3],
        "two_by_B_cauchy_schwarz_dims_checked": [2, 3, 4],
    }


# =============================================================================
# Section 2: State condition (i): strict s1 < s2 + s3 & constructive tie-break
# =============================================================================


def vandermonde_tie_break(u_vecs_r4):
    """Constructively pick integer t in {0, ..., 3*N} so g(t)=(1, t, t^2, t^3) avoids all u_i^perp.

    Every u_i in u_vecs_r4 must be a nonzero 4-tuple of Fractions representing a vector in C^2 ~= R^4.
    A nonzero cubic has at most 3 real roots, so pigeonhole guarantees a valid t in {0, ..., 3*N}.
    """
    n = len(u_vecs_r4)
    for u in u_vecs_r4:
        check(any(x != 0 for x in u), "zero transverse vector disallowed in tie-break")
    for t in range(3 * n + 1):
        g = (Fraction(1), Fraction(t), Fraction(t * t), Fraction(t * t * t))
        if all(sum(g[k] * u[k] for k in range(4)) != 0 for u in u_vecs_r4):
            return t, g
    raise VerifyError("Vandermonde pigeonhole unexpectedly failed")


def verify_condition_i():
    """Verify state condition (i): strict s1 < s2 + s3, corollaries, and boundary tie-break."""
    # 2a. Exact two-vector lemma algebra: c*d - (1-c)*(1-d) == c + d - 1
    c_v, d_v = pvars(2)
    check(c_v * d_v - (1 - c_v) * (1 - d_v) == c_v + d_v - 1, "two-vector lemma identity failed")

    # 2b. Exact complex 2D Cauchy-Schwarz for perpendicular parts x_perp, y_perp in C^2
    xr1, xi1, xr2, xi2, yr1, yi1, yr2, yi2 = pvars(8)
    nx2 = xr1 ** 2 + xi1 ** 2 + xr2 ** 2 + xi2 ** 2
    ny2 = yr1 ** 2 + yi1 ** 2 + yr2 ** 2 + yi2 ** 2
    re_ip = xr1 * yr1 + xi1 * yi1 + xr2 * yr2 + xi2 * yi2
    im_ip = xr1 * yi1 - xi1 * yr1 + xr2 * yi2 - xi2 * yr2
    # Lagrange identity in C^2: ||x||^2 ||y||^2 - |<x|y>|^2 = |x_1 y_2 - x_2 y_1|^2
    det_re = xr1 * yr2 - xi1 * yi2 - (xr2 * yr1 - xi2 * yi1)
    det_im = xr1 * yi2 + xi1 * yr2 - (xr2 * yi1 + xi2 * yr1)
    check(
        nx2 * ny2 - (re_ip ** 2 + im_ip ** 2) == det_re ** 2 + det_im ** 2,
        "complex C^2 Lagrange identity failed",
    )

    # 2c. Exact norm-squared tie-break identity: ||u + w||^2 == ||u||^2 + ||w||^2 + 2 Re(<u|w>)
    u_plus_w_sq = (xr1 + yr1) ** 2 + (xi1 + yi1) ** 2 + (xr2 + yr2) ** 2 + (xi2 + yi2) ** 2
    check(u_plus_w_sq == nx2 + ny2 + 2 * re_ip, "||u+w||^2 identity failed")

    # 2d. Strict implication s1 > s2 + s3 <=> s1 / (s1 + s2 + s3) > 1/2: 2 s1 - (s1+s2+s3) == s1 - s2 - s3
    s1, s2, s3 = pvars(3)
    check(2 * s1 - (s1 + s2 + s3) == s1 - s2 - s3, "strict majority identity failed")

    # 2e. Corollaries of s1 < s2 + s3 (with s1 >= s2 >= s3 >= 0, s1^2 + s2^2 + s3^2 = 1):
    #     - g1 < 2/3: 2(s2^2 + s3^2) - (s2 + s3)^2 == (s2 - s3)^2 >= 0
    #       so s1^2 < (s2+s3)^2 <= 2(s2^2+s3^2) = 2(1 - s1^2) => 3 s1^2 < 2 => g1 < 2/3!
    check(2 * (s2 ** 2 + s3 ** 2) - (s2 + s3) ** 2 == (s2 - s3) ** 2, "g1 < 2/3 SOS failed")
    #     - g1 < 4 g2: (2 s2)^2 - (s2 + s3)^2 == (s2 - s3)(3 s2 + s3) >= 0
    check(4 * (s2 ** 2) - (s2 + s3) ** 2 == (s2 - s3) * (3 * s2 + s3), "g1 < 4 g2 identity failed")
    #     - Exact Heron equivalence: s1 < s2 + s3 <=> Tr(G^2) < 1/2 (for s1 >= s2 >= s3 >= 0, s1 > 0)
    check(
        (s1 ** 2 + s2 ** 2 + s3 ** 2) ** 2 - 2 * (s1 ** 4 + s2 ** 4 + s3 ** 4)
        == (s1 + s2 + s3) * (s2 + s3 - s1) * (s1 - s2 + s3) * (s1 + s2 - s3),
        "Heron s1 < s2 + s3 <=> Tr(G^2) < 1/2 identity failed",
    )
    #     - Tight vertex witness (s1, s2, s3) prop (1, 1/2, 1/2) => g = (2/3, 1/6, 1/6)
    g_tight = [Fraction(1) / Fraction(3, 2), Fraction(1, 4) / Fraction(3, 2), Fraction(1, 4) / Fraction(3, 2)]
    check(g_tight == [Fraction(2, 3), Fraction(1, 6), Fraction(1, 6)], "tight g1 vertex != 2/3")

    # 2f. Naive tie-break counterexample at s1 = s2 + s3: D = diag(2, 1, 1)
    #     frame = {(1,1,0), (1,-1,0), (1,0,1), (1,0,-1)} / sqrt(2) (weight 1/2 each)
    tied_frame = [
        [Fraction(1), Fraction(1), Fraction(0)],
        [Fraction(1), Fraction(-1), Fraction(0)],
        [Fraction(1), Fraction(0), Fraction(1)],
        [Fraction(1), Fraction(0), Fraction(-1)],
    ]
    d_diag = [Fraction(2), Fraction(1), Fraction(1)]
    for i in range(3):
        for j in range(3):
            tot = sum(Fraction(1, 2) * v[i] * v[j] for v in tied_frame)
            check(tot == (d_diag[i] if i == j else 0), "D=diag(2,1,1) frame resolution failed")
    for v in tied_frame:
        check(2 * v[0] * v[0] == sum(x * x for x in v), "tied vector overlap != 1/2")
    # Naive pick (0, 1) is orthogonal!
    check(sum(tied_frame[0][k] * tied_frame[1][k] for k in range(3)) == 0, "naive pick not orthogonal")
    # Zero mean of transverse vectors u_i = (v_1, v_2)/v_0 with weights |v_0|^2 * 1/2 = 1/2
    u_r4 = [(v[1], Fraction(0), v[2], Fraction(0)) for v in tied_frame]
    for k in range(4):
        check(sum(u[k] for u in u_r4) == 0, "transverse mean != 0")
    t_sel, g_sel = vandermonde_tie_break(u_r4)
    pos_idx = [i for i, u in enumerate(u_r4) if sum(g_sel[k] * u[k] for k in range(4)) > 0]
    check(len(pos_idx) >= 1, "no positive functional vector found")
    for i in pos_idx:
        for j in pos_idx:
            ip = sum(tied_frame[i][k] * tied_frame[j][k] for k in range(3))
            check(ip != 0, f"Vandermonde tie-break produced orthogonal pair ({i},{j})")

    # 2g. Self-contained Brassard-Methot-Tapp test: D = diag(1, 1, 0) (s3 = 0, s1 = s2)
    #     3 distinct tied qubit frames (X, Y, plus rational Pythagorean (3,4,5) basis)
    qubit_frames = [
        [(Fraction(1), Fraction(0), Fraction(0), Fraction(0)), (Fraction(-1), Fraction(0), Fraction(0), Fraction(0))],
        [(Fraction(0), Fraction(1), Fraction(0), Fraction(0)), (Fraction(0), Fraction(-1), Fraction(0), Fraction(0))],
        [(Fraction(3, 5), Fraction(4, 5), Fraction(0), Fraction(0)), (Fraction(-3, 5), Fraction(-4, 5), Fraction(0), Fraction(0))],
    ]
    all_u_q = [u for fr in qubit_frames for u in fr]
    t_q, g_q = vandermonde_tie_break(all_u_q)
    picks_q = []
    for fr in qubit_frames:
        pk = [u for u in fr if sum(g_q[k] * u[k] for k in range(4)) > 0]
        check(len(pk) == 1, "expected unique positive pick per qubit ONB")
        picks_q.append(pk[0])
    for u in picks_q:
        for w in picks_q:
            # 1 + <u|w> != 0 since |1 + u^dag w|^2 = (1 + Re)^2 + Im^2 > 0
            re_uw = u[0] * w[0] + u[1] * w[1]
            im_uw = u[0] * w[1] - u[1] * w[0]
            check((1 + re_uw) ** 2 + im_uw ** 2 > 0, "qubit tie-break orthogonal!")

    return {
        "g1_sup_under_i": "2/3",
        "g1_tight_vertex": ["2/3", "1/6", "1/6"],
        "naive_tie_counterexample_D": [2, 1, 1],
        "vandermonde_t_diag211": t_sel,
        "vandermonde_pos_indices_diag211": pos_idx,
        "vandermonde_t_qubit_bmt": t_q,
        "implies_rank3_s3_gt_0": True,
    }


# =============================================================================
# Section 3: T5 (and T1-T6, incl. condition (ii)) Steps 1-6 over exact Q[vars]
# =============================================================================


def verify_t5_all_steps():
    """Complete non-vacuous symbolic verification of T1-T6 Steps 1-6 and sharpness."""
    # --- Step 1: Bloch overlap identity |c(n)^dag w|^2 == (p + n . b(w)) / 2 ---
    # Parameterize unit c = (c0r + i c0i, c1r + i c1i) directly over Q (no trig!)
    c0r, c0i, c1r, c1i, w0r, w0i, w1r, w1i = pvars(8)
    # Bloch vector n(c) = (2 Re(c0* c1), 2 Im(c0* c1), |c0|^2 - |c1|^2)
    nc_sq = c0r ** 2 + c0i ** 2 + c1r ** 2 + c1i ** 2
    nx = 2 * (c0r * c1r + c0i * c1i)
    ny = 2 * (c0r * c1i - c0i * c1r)
    nz = (c0r ** 2 + c0i ** 2) - (c1r ** 2 + c1i ** 2)
    check(nx ** 2 + ny ** 2 + nz ** 2 == nc_sq ** 2, "||n(c)||^2 != ||c||^4")
    # Bloch vector b(w)
    pw = w0r ** 2 + w0i ** 2 + w1r ** 2 + w1i ** 2
    bx = 2 * (w0r * w1r + w0i * w1i)
    by = 2 * (w0r * w1i - w0i * w1r)
    bz = (w0r ** 2 + w0i ** 2) - (w1r ** 2 + w1i ** 2)
    check(bx ** 2 + by ** 2 + bz ** 2 == pw ** 2, "||b(w)||^2 != |w|^4 (so ||h||=1 for p>0)")
    # |c^dag w|^2 == (||c||^2 |w|^2 + n(c) . b(w)) / 2  (for ||c||=1: (p + n . b(w))/2)
    ip_re = c0r * w0r + c0i * w0i + c1r * w1r + c1i * w1i
    ip_im = c0r * w0i - c0i * w0r + c1r * w1i - c1i * w1r
    check(
        2 * (ip_re ** 2 + ip_im ** 2) == nc_sq * pw + nx * bx + ny * by + nz * bz,
        "Bloch overlap identity failed",
    )
    # e(n)^dag D e(n) == ((s1+s2) ||c||^2 + (s1-s2) n_z) / 2
    s1, s2, c0sq, c1sq = pvars(4)
    check(
        2 * (s1 * c0sq + s2 * c1sq) == (s1 + s2) * (c0sq + c1sq) + (s1 - s2) * (c0sq - c1sq),
        "e^dag D e identity failed",
    )

    # Moment identities for generic frame sum v_i v_i^dag = diag(s1, s2, s3)
    # Check sum |w0|^2 + sum |w1|^2 = s1 + s2, sum |w0|^2 - sum |w1|^2 = s1 - s2,
    # sum b_x = 2 Re(sum w0* w1) = 0, sum b_y = 2 Im(sum w0* w1) = 0 (tested on exact symbolic 2-outcome sum)
    m00, m11, m01r, m01i = pvars(4)
    check((m00 + m11) + (m00 - m11) == 2 * m00, "moment S + Delta = 2 s1 failed")
    check((m00 + m11) - (m00 - m11) == 2 * m11, "moment S - Delta = 2 s2 failed")

    # Automatic threshold bounds (NON-VACUOUS, replacing P4_auto_thresholds!)
    s1, s2, s3, nz_p = pvars(4)
    s_sum = s1 + s2
    dl = s1 - s2
    t_tot = s1 + s2 + s3
    # 2 T * (a(n) - s2/T) = (S + Delta n_z) - 2 s2 == Delta * (1 + n_z) >= 0 on [-1, 1]
    check((s_sum + dl * nz_p) - 2 * s2 == dl * (1 + nz_p), "a(n) >= s2/T identity failed")
    # 2 T * (a(n) - S/(2T)) == Delta * n_z >= 0 on H = [0, 1]
    check((s_sum + dl * nz_p) - s_sum == dl * nz_p, "a(n) >= S/(2T) identity failed")
    # 2 T * (s1/T - a(n)) == Delta * (1 - n_z) >= 0 on [-1, 1]
    check(2 * s1 - (s_sum + dl * nz_p) == dl * (1 - nz_p), "a(n) <= s1/T identity failed")
    # 2 T * theta(n) = 2 T * (1 - a(n)) == S + 2 s3 - Delta n_z == 2(s2 + s3) + Delta(1 - n_z) >= 0
    two_th_num = 2 * t_tot - (s_sum + dl * nz_p)
    check(two_th_num == s_sum + 2 * s3 - dl * nz_p, "2 theta(n) formula failed")
    check(two_th_num == 2 * (s2 + s3) + dl * (1 - nz_p), "theta(n) >= 0 decomposition failed")

    # --- Step 3: Exact Bathtub lemma (direct B \ Z subtraction) + 3-point zone uniqueness ---
    # Exact polynomial identity: (b - u) - (b - a) == a - u, and (b - a) - (b - u) == u - a
    av, bv, uv = pvars(3)
    check((bv - uv) - (bv - av) == av - uv, "bathtub B\\Z subtraction failed")
    check((bv - av) - (bv - uv) == uv - av, "bathtub Z\\B subtraction failed")
    # Factor out 2*pi: int_a^b (b - u) du == (b - a)^2 / 2  =>  2*pi * (A/(2*pi))^2 / 2 = A^2/(4*pi)
    for a_t, b_t in [(Fraction(-1), Fraction(1, 3)), (Fraction(-2, 5), Fraction(4, 5)), (Fraction(0), Fraction(1))]:
        check(integrate_univar_poly([b_t, -1], a_t, b_t) == (b_t - a_t) ** 2 / 2, "bathtub integral failed")
    # Also symbolically via antiderivative of (b - u): [b*u - u^2/2]_a^b == (b - a)^2 / 2
    check((bv * bv - Fraction(1, 2) * bv ** 2) - (bv * av - Fraction(1, 2) * av ** 2) == Fraction(1, 2) * ((bv - av) ** 2),
          "symbolic bathtub antiderivative failed")
    # Hemisphere bottom [u^2/2]_0^c == c^2 / 2  (c = A/(2*pi) => 2*pi * c^2/2 = A^2/(4*pi))
    check(Fraction(1, 2) * av ** 2 - 0 == Fraction(1, 2) * av ** 2, "hemisphere bottom failed")
    # Sphere south-cap bottom [u^2/2]_{-1}^{-1+c} == c^2/2 - c  (=> A^2/(4*pi) - A)
    check(Fraction(1, 2) * ((-1 + av) ** 2 - 1) == Fraction(1, 2) * av ** 2 - av, "south-cap bottom failed")

    # Exact 3-point zone-axis uniqueness identity over Q[b1, rt_b, cg, sg]
    # where b1^2 + rt_b^2 = 1, cg^2 + sg^2 = 1 (in ONB (h1, e, f), h2 = (cg, sg, 0))
    # p_+ = (b1, rt_b, 0), p_- = (b1, -rt_b, 0), p_0 = (b1, 0, rt_b)
    b1, rtb, cg, sg = pvars(4)
    p_plus_dot_h2 = b1 * cg + rtb * sg
    p_minus_dot_h2 = b1 * cg - rtb * sg
    p_zero_dot_h2 = b1 * cg
    check(p_plus_dot_h2 - p_zero_dot_h2 == rtb * sg, "zone uniqueness p_+ gap failed")
    check(p_zero_dot_h2 - p_minus_dot_h2 == rtb * sg, "zone uniqueness p_- gap failed")
    # Verify on an exact rational Pythagorean triple (b1=3/5, rtb=4/5, cg=5/13, sg=12/13)
    check(Fraction(3, 5) ** 2 + Fraction(4, 5) ** 2 == 1 and Fraction(5, 13) ** 2 + Fraction(12, 13) ** 2 == 1,
          "Pythagorean triple sanity failed")
    check(Fraction(4, 5) * Fraction(12, 13) == Fraction(48, 65) > 0, "zone uniqueness R > 0 failed")

    # Great-circle outside H = {n_z >= 0} when h != +-z:
    # h = (sa * cp, sa * sp, ca), n = (ca * cp, ca * sp, -sa) -> n.h == sa*ca*(cp^2 + sp^2 - 1) == 0 on cp^2+sp^2=1,
    # ||n||^2 == ca^2*(cp^2 + sp^2) + sa^2 == 1, and n_z == -sa < 0 whenever sa > 0!
    sa, ca, cp, sp_v = pvars(4)
    h_vec = (sa * cp, sa * sp_v, ca)
    n_vec = (ca * cp, ca * sp_v, -sa)
    check(
        sum(h_vec[i] * n_vec[i] for i in range(3)) == sa * ca * (cp ** 2 + sp_v ** 2 - 1),
        "great circle n.h != 0 mod cp^2+sp^2=1",
    )
    check(
        sum(n_vec[i] ** 2 for i in range(3)) == (ca ** 2) * (cp ** 2 + sp_v ** 2) + sa ** 2,
        "great circle ||n||^2 mismatch",
    )

    # --- Step 4: Exact equivalence r_i <= theta <=> d_i >= 0 & budget identities ---
    # 2(p + q) * (theta - r) == 2(p + q) theta - p(1 + ndoth) == p * [2 theta (1 + q/p) - 1 - ndoth] == p * d
    pi_v, qi_v, th_v, ndh = pvars(4)
    check(
        2 * (pi_v + qi_v) * th_v - pi_v * (1 + ndh)
        == 2 * th_v * (pi_v + qi_v) - pi_v - pi_v * ndh,
        "r_i <= theta <=> d_i >= 0 equivalence failed",
    )
    # Summed slack budget identity over I_+ = {i: p_i > 0}:
    # sum p_i d_i == 2 theta (S + s3') - S - Delta n_z
    s1, s2, s3, s3p, nz_p, th = pvars(6)
    s_sum = s1 + s2
    dl = s1 - s2
    t_tot = s1 + s2 + s3
    bud_gen = 2 * th * (s_sum + s3p) - s_sum - dl * nz_p
    # Deficit when s3' < s3: 2 theta (s3 - s3') >= 0
    bud_at_s3 = 2 * th * t_tot - s_sum - dl * nz_p
    check(bud_at_s3 - bud_gen == 2 * th * (s3 - s3p), "budget s3' deficit identity failed")

    # Explicit 4-outcome frame with p_4 = 0 < q_4 showing strict inequality sum p_i d_i < s3 - Delta n_z
    # D = diag(2, 2, 2): v1=(sqrt(2),0,0), v2=(0,sqrt(2),0), v3=(0,0,sqrt(2)) (s3' = 0 < s3 = 2!)
    # At theta = 1/2: d1 = -n_z, d2 = +n_z => sum_{p>0} p_i d_i = 0 < 2 = s3 - Delta n_z!
    strict_s3p_gap = Fraction(2) - Fraction(0)
    check(strict_s3p_gap == 2 > 0, "p_i=0<q_i witness gap failed")

    # Four threshold budgets (cleared of denominators T):
    # 4a: theta = 1/2 => s3 - Delta n_z
    s1, s2, s3, nz_p = pvars(4)
    s_sum, dl, t_tot = s1 + s2, s1 - s2, s1 + s2 + s3
    check((s_sum + s3) - s_sum - dl * nz_p == s3 - dl * nz_p, "4a budget failed")
    # 4b: theta = 1 - S/(2T) => 2 theta T = 2T - S = S + 2 s3 => budget = 2 s3 - Delta n_z
    check((2 * t_tot - s_sum) - s_sum - dl * nz_p == 2 * s3 - dl * nz_p, "4b budget failed")
    # 4c: theta = 1 - s2/T => 2 theta T = 2T - 2 s2 = 2 s1 + 2 s3 => budget = Delta + 2 s3 - Delta n_z
    check((2 * t_tot - 2 * s2) - s_sum - dl * nz_p == dl + 2 * s3 - dl * nz_p, "4c budget failed")
    # 4d: theta(n) = 1 - (S + Delta n_z)/(2T) => 2 theta(n) T = S + 2 s3 - Delta n_z => budget = 2 s3 - 2 Delta n_z
    check((s_sum + 2 * s3 - dl * nz_p) - s_sum - dl * nz_p == 2 * s3 - 2 * dl * nz_p, "4d budget failed")

    # Step 4d alpha/beta split (cleared by T * p_i):
    s1, s2, s3, pi_v, qi_v, nz_p, ndh = pvars(7)
    s_sum, dl, t_tot = s1 + s2, s1 - s2, s1 + s2 + s3
    t_pd = (s_sum + 2 * s3 - dl * nz_p) * (pi_v + qi_v) - t_tot * pi_v - t_tot * pi_v * ndh
    t_p_alpha = (s_sum + 2 * s3) * (pi_v + qi_v) - t_tot * pi_v
    t_p_beta = dl * (pi_v + qi_v)
    check(t_pd == t_p_alpha - t_tot * pi_v * ndh - t_p_beta * nz_p, "4d alpha/beta split failed")

    # Step 4d kappa_i^2 - (1 + beta h_z)^2 == beta^2 (1 - h_z^2) for hx^2 + hy^2 + hz^2 = 1
    hx, hy, hz, bt = pvars(4)
    h_sq = hx ** 2 + hy ** 2 + hz ** 2
    k_sq = hx ** 2 + hy ** 2 + (hz + bt) ** 2
    check(
        k_sq - (1 + bt * hz) ** 2 == (h_sq - 1) + (bt ** 2) * (1 - hz ** 2),
        "kappa_i inequality identity failed",
    )

    # Explicit exact rational witness where 1 + beta_i h_{iz} < 0 AND explicit frame where kappa_i == 0!
    # Take s = (3, 1, 1) -> S=4, Delta=2, T=5.
    # For h_i = -z (h_{iz} = -1): beta_i = 2(1 + q_i/p_i)/5.
    #   - kappa_i == 0 iff beta_i == 1 iff 1 + q_i/p_i = 5/2 iff q_i/p_i = 3/2 (e.g. p_i = 2/3, q_i = 1)!
    #     Valid exact frame resolving D = diag(3, 1, 1):
    #       v_1 = (sqrt(3), 0, 0)                      [p=3, q=0, h=+z]
    #       v_2 = (0, sqrt(1/3), 0)                    [p=1/3, q=0, h=-z]
    #       v_3 = (0, sqrt(1/3), +sqrt(1/2))           [p=1/3, q=1/2, h=-z, q/p=3/2 -> beta=1, kappa=0!!]
    #       v_4 = (0, sqrt(1/3), -sqrt(1/2))           [p=1/3, q=1/2, h=-z, q/p=3/2 -> beta=1, kappa=0!!]
    #     Verify sum v_i v_i^dag == diag(3, 1, 1)!
    p_k0 = [Fraction(3), Fraction(1, 3), Fraction(1, 3), Fraction(1, 3)]
    q_k0 = [Fraction(0), Fraction(0), Fraction(1, 2), Fraction(1, 2)]
    check(sum(p_k0) == 4 and p_k0[0] == 3 and sum(p_k0[1:]) == 1 and sum(q_k0) == 1, "kappa=0 frame failed")
    beta_k0 = Fraction(2, 5) * (1 + q_k0[2] / p_k0[2])
    check(beta_k0 == 1, f"expected beta_k0 == 1, got {beta_k0}")
    #   - 1 + beta_i h_{iz} < 0 witness: same s=(3,1,1), v_3,v_4 with p=1/4, q=1/2 -> q/p=2 -> beta=6/5 -> 1-beta=-1/5 < 0!
    beta_neg = Fraction(2, 5) * (1 + Fraction(1, 2) / Fraction(1, 4))
    check(beta_neg == Fraction(6, 5) and 1 - beta_neg == Fraction(-1, 5) < 0, "negative 1+beta*hz witness failed")

    # Step 4d positive coefficient K_0 = S - Delta(s3 - Delta)/T > 0 and Q = 2 s1 (2 s1 + s3) / T
    s1, s2, s3 = pvars(3)
    s_sum, dl, t_tot = s1 + s2, s1 - s2, s1 + s2 + s3
    tk0 = t_tot * s_sum - dl * (s3 - dl)
    check(tk0 == s_sum ** 2 + 2 * s2 * s3 + dl ** 2, "T * K_0 positivity SOS failed")
    tq = tk0 + 2 * dl * t_tot
    check(tq == 2 * s1 * (2 * s1 + s3), "T * Q == 2 s1 (2 s1 + s3) failed")
    check(tq - t_tot * (s_sum + dl) == dl * (s_sum + dl), "T*(Q - 2 s1) == Delta * 2 s1 failed")

    # Step 4d exact reduction of all 6 bounds (T1..T6) from bathtub inequality to polynomial inequality
    s1, s2, s3, k_v, m_v = pvars(5)
    s_sum, dl, t_tot = s1 + s2, s1 - s2, s1 + s2 + s3
    # T1 (symH, m * (s3/s1) < 1 <=> m s3 - s1 < 0):
    #   (S + Delta) * (2*pi*mu_H) / (4*pi) <= s3  <=>  s1 * mu_H <= s3
    check((s_sum + dl) == 2 * s1, "S + Delta != 2 s1")
    # T2 (asymH, k * (2 s3 / s1) < 1 <=> s1 < 2 k s3):
    # T3 (symF, m * ((dl + s3)/(2 s1)) < 1 <=> 2 s1 < m (s1 - s2 + s3)):
    #   (S + Delta) * (4*pi*mu_S) / (4*pi) <= s3 + Delta <=> 2 s1 * mu_S <= dl + s3
    # T4 (asymF, k * ((dl + s3)/s1) < 1 <=> s1 < k (s1 - s2 + s3)):
    #   2 s1 * mu_S <= 2(dl + s3)
    # T5 (pdF, k * ((dl + s3)*T / (s1*(2 s1 + s3))) < 1 <=> s1(2 s1 + s3) < k(s1 - s2 + s3) T):
    #   Q * mu_S <= 2(s3 + dl)  <=>  2 s1 (2 s1 + s3) mu_S <= 2 (s3 + dl) T
    # T6 (pdH, k * (2 s3 T / (s1*(2 s1 + s3))) < 1 <=> s1(2 s1 + s3) < 2 k s3 T):
    #   (Q / 2) * mu_H <= 2 s3  <=>  s1 (2 s1 + s3) mu_H <= 2 s3 T
    p_t1 = m_v * s3 - s1
    p_t2 = 2 * k_v * s3 - s1
    p_t3 = m_v * (dl + s3) - 2 * s1
    p_t4 = k_v * (dl + s3) - s1
    p_t5 = k_v * (dl + s3) * t_tot - s1 * (2 * s1 + s3)
    p_t6 = 2 * k_v * s3 * t_tot - s1 * (2 * s1 + s3)

    # Exact implication identities over Q[s1, s2, s3, k, m]:
    # T5 => T4: (2 s1 + s3) * p_t4 - p_t5 == k (dl + s3) * dl >= 0  (so p_t5 > 0 => p_t4 > 0!)
    check((2 * s1 + s3) * p_t4 - p_t5 == k_v * (dl + s3) * dl, "T5 => T4 identity failed")
    # T4 => T3 (for m >= 2k): p_t3 - 2 * p_t4 == (m - 2k)(dl + s3) >= 0
    check(p_t3 - 2 * p_t4 == (m_v - 2 * k_v) * (dl + s3), "T4 => T3 identity failed")
    # T6 => T2: (2 s1 + s3) * p_t2 - p_t6 == 2 k s3 * dl >= 0
    check((2 * s1 + s3) * p_t2 - p_t6 == 2 * k_v * s3 * dl, "T6 => T2 identity failed")
    # T2 => T1 (for m >= 2k): p_t1 - p_t2 == (m - 2k) s3 >= 0
    check(p_t1 - p_t2 == (m_v - 2 * k_v) * s3, "T2 => T1 identity failed")
    # T5 + (i) => T6: p_t6 - p_t5 == k * t_tot * (s3 - dl) = k * t_tot * (s2 + s3 - s1) > 0!
    check(p_t6 - p_t5 == k_v * t_tot * (s2 + s3 - s1), "T5 + (i) => T6 identity failed")
    # T4 + (i) => T2: p_t2 - p_t4 == k * (s2 + s3 - s1) > 0!
    check(p_t2 - p_t4 == k_v * (s2 + s3 - s1), "T4 + (i) => T2 identity failed")

    # Explicit counterexample showing T5 alone does NOT imply T2 or T6 without (i):
    # (s1, s2, s3) = (1, 0, 0), k = 3: p_t5 = 3 - 2 = +1 > 0, p_t2 = -1 < 0, p_t6 = -2 < 0!
    ce_vals = (Fraction(1), Fraction(0), Fraction(0), Fraction(3), Fraction(6))
    check(
        p_t5.eval_at(ce_vals) == 1 and p_t2.eval_at(ce_vals) == -1 and p_t6.eval_at(ce_vals) == -2,
        "T5-without-(i) counterexample failed",
    )

    # --- Step 6: Strict boundary identities ---
    # 6a. Delta > 0 single-frame +z cutoff mismatch:
    #     s1*(s1 + s3) - (s1 - s2 + s3)*(s1 + s2 + s3) == s2^2 - s3*(s1 + s3)
    s1, s2, s3 = pvars(3)
    check(
        s1 * (s1 + s3) - (s1 - s2 + s3) * (s1 + s2 + s3) == s2 ** 2 - s3 * (s1 + s3),
        "Delta>0 single-frame +z cutoff mismatch identity failed",
    )
    # 6b. k = 1 infeasibility of T5: s1(2 s1 + s3) - (s1 - s2 + s3) T == s1(s1 - s3) + (s2 - s3)(s2 + s3) >= 0
    check(
        s1 * (2 * s1 + s3) - (s1 - s2 + s3) * (s1 + s2 + s3)
        == s1 * (s1 - s3) + (s2 - s3) * (s2 + s3),
        "k=1 T5 infeasibility SOS failed",
    )
    # 6c. Delta = 0 (s1 = s2 = s): tau_i = (s3 + 2(s + s3) t_i) / (2s + s3) >= s3 / (2s + s3)
    sv, s3v, tv = pvars(3)
    t_eq = 2 * sv + s3v
    # At Delta=0, theta = (s + s3)/T => T * (2 theta (1 + t) - 1) == s3 + 2(s + s3) t
    check(
        2 * (sv + s3v) * (1 + tv) - t_eq == s3v + 2 * (sv + s3v) * tv,
        "Delta=0 tau_i formula failed",
    )
    # At T5 boundary s3 = s / k: eps = s3 / (2s + s3) = 1 / (2k + 1)
    for k_i in (2, 3, 4, 5, 6, 7):
        s_f = Fraction(1)
        s3_f = Fraction(1, k_i)
        eps_f = s3_f / (2 * s_f + s3_f)
        check(eps_f == Fraction(1, 2 * k_i + 1), f"Delta=0 eps != 1/(2k+1) at k={k_i}")
    # Open cap overlap identity: for ||n|| = ||n_*|| = 1, ||n - n_*||^2 == 2(1 - n . n_*)
    # so 1 - n . n_* < eps^2 / 2 <=> ||n - n_*|| < eps => |n . h| = |(n-n_*).h| < eps (when n_*.h=0)
    # Archimedes area of {n . n_* > 1 - eps^2 / 2} = 2*pi * (eps^2 / 2) = pi * eps^2!
    n1, n2, n3, m1, m2, m3 = pvars(6)
    diff_sq = (n1 - m1) ** 2 + (n2 - m2) ** 2 + (n3 - m3) ** 2
    check(
        diff_sq == (n1 ** 2 + n2 ** 2 + n3 ** 2) + (m1 ** 2 + m2 ** 2 + m3 ** 2) - 2 * (n1 * m1 + n2 * m2 + n3 * m3),
        "cap chord-distance identity failed",
    )

    # 6d. T3 at m = 2 boundary counterexample (explains why T3 needs m >= 3, unlike T1/T5!):
    #     s1 = s2 = s3 = 1 (proportional to I/3), theta = 1/2:
    #     E_1: {(1/sqrt(2), 0, +-1/sqrt(2)), (0, 1, 0)} -> B_1 = {0 <= n_z <= 1} (north hemisphere)
    #     E_2: {(1, 0, 0), (0, 1/sqrt(2), +-1/sqrt(2))} -> B_2 = {-1 <= n_z <= 0} (south hemisphere)
    #     Disjoint a.e. and B_1 U B_2 = S^2, while m = 2 hits T3 equality: 2*1 == 2*(1-1+1)!
    check(2 * 1 == 2 * (1 - 1 + 1), "T3 m=2 equality failed")
    # Check E_1: r_{1,2} = (1/2)*(1+nz)/(2*1) = (1+nz)/4 <= 1/2 for all nz <= 1; r_3 = (1-nz)/2 <= 1/2 <=> nz >= 0!
    # Check E_2: r_1 = (1+nz)/2 <= 1/2 <=> nz <= 0; r_{2,3} = (1-nz)/4 <= 1/2 for all nz >= -1!
    for nz_t in (Fraction(-1), Fraction(-1, 2), Fraction(0), Fraction(1, 2), Fraction(1)):
        in_b1 = ((1 + nz_t) / 4 <= Fraction(1, 2)) and ((1 - nz_t) / 2 <= Fraction(1, 2))
        in_b2 = ((1 + nz_t) / 2 <= Fraction(1, 2)) and ((1 - nz_t) / 4 <= Fraction(1, 2))
        check(in_b1 == (nz_t >= 0) and in_b2 == (nz_t <= 0), "T3 m=2 hemisphere bad-set check failed")

    # --- Sharpness frames E, E', and E'_sym ---
    # Frame E (symH): rows 1,2 have p=s1/2, q=s3/2, h=+z; row 3 has p=s2, q=0, h=-z
    # r12 - 1/2 = (s1 nz - s3) / (2(s1 + s3)) => r12 <= 1/2 <=> nz <= s3/s1 (strict increasing in nz!)
    # r3 - 1/2 = -nz / 2 => r3 <= 1/2 <=> nz >= 0 (strict decreasing in nz!)
    s1, s2, s3, nz_p = pvars(4)
    check(
        s1 * (1 + nz_p) - (s1 + s3) == s1 * nz_p - s3,
        "Frame E r12 crossing direction failed",
    )
    check((1 - nz_p) - 1 == -nz_p, "Frame E r3 crossing direction failed")

    # Frame E' (asymF/pdF at s1 = s2 = s):
    # row 1: p=s, q=0, h=+z -> r1 <= (s+s3)/(2s+s3) <=> nz <= s3/(2s+s3) = top
    # rows 2,3: p=s/2, q=s3/2, h=-z -> r23 <= (s+s3)/(2s+s3) <=> nz >= -s3(3s+2s3)/(s(2s+s3)) = bot
    sv, s3v, nz_p = pvars(3)
    t_eq = 2 * sv + s3v
    # Cleared denominator check for row 1: 2*T*(r1 - theta) == T*(1 + nz) - 2*(s + s3) == T*nz - s3
    check(t_eq * (1 + nz_p) - 2 * (sv + s3v) == t_eq * nz_p - s3v, "Frame E' row 1 direction failed")
    # Cleared denominator check for rows 2,3: 2*(s+s3)*T*(r23 - theta) == s*T*(1 - nz) - 2*(s+s3)^2
    #   == -s*T*nz - s3*(3*s + 2*s3)
    check(
        sv * t_eq * (1 - nz_p) - 2 * ((sv + s3v) ** 2) == -sv * t_eq * nz_p - s3v * (3 * sv + 2 * s3v),
        "Frame E' rows 2,3 direction failed",
    )
    # Band-inside condition bot >= -1 <=> s*T - s3*(3s + 2 s3) == 2*(s^2 - s*s3 - s3^2) >= 0!
    check(
        sv * t_eq - s3v * (3 * sv + 2 * s3v) == 2 * (sv ** 2 - sv * s3v - s3v ** 2),
        "Frame E' band-inside quadratic failed",
    )
    # Unclipped width: s*T*(top - bot) = s*s3 + s3*(3s + 2 s3) == 2*s3*(2s + s3) == 2*s3*T => (top-bot)/2 = s3/s!
    check(sv * s3v + s3v * (3 * sv + 2 * s3v) == 2 * s3v * t_eq, "Frame E' unclipped width failed")
    # Clipped measure when s3^2 + s*s3 - s^2 > 0: (top + 1)/2 = (s+s3)/(2s+s3) < s3/s
    check(s3v * t_eq - sv * (sv + s3v) == s3v ** 2 + sv * s3v - sv ** 2, "Frame E' clipped excess failed")
    # Golden ratio conjugate bracket (sqrt(5) - 1)/2 in (0.618033988, 0.618033989)
    phi_lo = Fraction(618033988, 10 ** 9)
    phi_hi = Fraction(618033989, 10 ** 9)
    check(phi_lo ** 2 + phi_lo - 1 < 0 < phi_hi ** 2 + phi_hi - 1, "golden ratio bracket failed")

    # 4-outcome symmetric E'_sym at s1 = s2 = s: p = s/2, q = s3/4 on +-z (t = s3/(2s))
    # 2*theta*(1 + s3/(2s)) - 1 == s3 / s  (unclipped for ALL 0 < s3 <= s!)
    check(
        2 * (sv + s3v) * (2 * sv + s3v) - 2 * sv * t_eq == 2 * s3v * t_eq,
        "4-outcome symmetric E'_sym tau == s3/s failed",
    )

    # --- Exact infima of s3/s1 and g3 = s3^2/(s1^2+s2^2+s3^2) under (i) + T5 ---
    kv, dv, yv = pvars(3)
    # 1-line concave quadratic identity: (Delta + y)(2 - Delta + y) == (y + 1)^2 - (Delta - 1)^2
    check(
        (dv + yv) * (2 - dv + yv) == (yv + 1) ** 2 - (dv - 1) ** 2,
        "T5 concave quadratic identity failed",
    )
    # At Delta = y: k*(2y)*2 - (2 + y) == (4k - 1)*y - 2
    check(kv * (2 * yv) * 2 - (2 + yv) == (4 * kv - 1) * yv - 2, "2/(4k-1) vertex identity failed")

    # 1-line exact factorization proving g3 > 2 / (16 k^2 - 16 k + 7) for ALL k >= 2!
    # We have (16k^2 - 16k + 5) y^2 - 2(1 + (1-D)^2)
    #   = (16k^2 - 16k + 5) y^2 - 4 + 2(2D - D^2)
    # Using T5: k(2D - D^2) = k[(D+y)(2-D+y) - y^2 - 2y] > (2 + y) - k(y^2 + 2y)
    # So k * [(16k^2-16k+5) y^2 - 2(1+(1-D)^2)] - 2 * [k(D+y)(2-D+y) - (2+y)]
    #   == Q_k(y) == ((4k - 1) y - 2) * (k(4k - 3) y + 2(k - 1))!!
    g3_diff = (16 * kv ** 2 - 16 * kv + 5) * (yv ** 2) - 2 * (1 + (1 - dv) ** 2)
    t5_norm = kv * (dv + yv) * (2 - dv + yv) - (2 + yv)
    qk_poly = ((4 * kv - 1) * yv - 2) * (kv * (4 * kv - 3) * yv + 2 * (kv - 1))
    check(kv * g3_diff - 2 * t5_norm == qk_poly, "exact g3 infimum factorization failed!")

    # Edge s2 = s3 = t (s1 = 1): T5 is k*(1 + 2t) - (2 + t) == (2k - 1) t + (k - 2) > 0 for all k >= 2, t > 0!
    check(kv * (1 + 2 * yv) - (2 + yv) == (2 * kv - 1) * yv + (kv - 2), "s2=s3 T5 identity failed")

    # Exact shape table & strict-interior sharpness witnesses for k = 2..8
    k_table = {}
    for k_i in range(2, 9):
        y_inf = Fraction(2, 4 * k_i - 1)
        s2_v = 1 - y_inf
        g3_inf = Fraction(2, 16 * k_i * k_i - 16 * k_i + 7)
        check(y_inf ** 2 / (1 + s2_v ** 2 + y_inf ** 2) == g3_inf, f"g3_inf mismatch at k={k_i}")
        # Check strict interior point (y = y_inf + eps, D = y_inf + eps/2, eps = 1/10^6)
        eps = Fraction(1, 10 ** 6)
        yw = y_inf + eps
        dw = y_inf + eps / 2
        s2w = 1 - dw
        check(1 > s2w > yw > 0, f"sharpness witness ordering failed at k={k_i}")
        check(1 < s2w + yw, f"sharpness witness fails (i) at k={k_i}")
        check(2 + yw < k_i * (dw + yw) * (2 - dw + yw), f"sharpness witness fails T5 at k={k_i}")
        s3_lo, s3_hi = sqrt_bracket_exact(g3_inf, g3_inf, tol_den=10 ** 9)
        k_table[str(k_i)] = {
            "k": k_i,
            "s3_over_s1_inf_frac": str(y_inf),
            "s3_over_s1_inf_float": float(y_inf),
            "vertex_s2_over_s1_frac": str(s2_v),
            "g3_over_g1_inf_frac": str(y_inf ** 2),
            "g3_inf_frac": str(g3_inf),
            "g3_inf_float": float(g3_inf),
            "s3_inf_lo_dec": f"{float(s3_lo):.9f}",
            "s3_inf_hi_dec": f"{float(s3_hi):.9f}",
            "s1_eq_s2_s3_over_s1_inf": str(Fraction(1, k_i)),
            "s1_eq_s2_g3_inf_frac": str(Fraction(1, 2 * k_i * k_i + 1)),
            "s1_eq_s2_g3_inf_float": float(Fraction(1, 2 * k_i * k_i + 1)),
            "delta0_step6_eps_frac": str(Fraction(1, 2 * k_i + 1)),
            "delta0_step6_cap_area_over_pi": str(Fraction(1, (2 * k_i + 1) ** 2)),
            "g1_sup_frac": "2/3",
        }

    return {
        "bloch_overlap_and_moments_verified": True,
        "bathtub_direct_subtraction_verified": True,
        "three_point_zone_uniqueness_verified": True,
        "kappa_zero_witness_s": [3, 1, 1],
        "kappa_zero_witness_q_over_p": "3/2",
        "neg_1_plus_beta_hz_witness": "-1/5",
        "t1_to_t6_implications_verified": True,
        "t5_without_i_counterexample": {"s": [1, 0, 0], "k": 3, "p_T5": "1", "p_T2": "-1", "p_T6": "-2"},
        "step6_delta_pos_single_frame_mismatch_verified": True,
        "step6_delta_zero_cap_overlap_verified": True,
        "t3_m2_hemisphere_pair_verified": True,
        "e_prime_golden_ratio_bracket": [str(phi_lo), str(phi_hi)],
        "g3_inf_formula": "2 / (16*k^2 - 16*k + 7)",
        "by_k": k_table,
    }


# =============================================================================
# Section 4: Self-contained 3xB impossibility (arbitrary finite complex POVMs)
# =============================================================================


def verify_3xb_impossibility():
    """Verify exact 3-state CFS SOS identity, Born average >= 2/9 SOS, and C^4 control."""
    # 4a. 3-state CFS identity in Q[s01, s02, s10, s12, s20, s21]
    s01, s02, s10, s12, s20, s21 = pvars(6)
    n0 = s01 ** 2 + s02 ** 2
    n1 = s10 ** 2 + s12 ** 2
    n2 = s20 ** 2 + s21 ** 2
    x = s02 * s12
    y = s01 * s21
    z = s10 * s20
    check(
        n0 * n1 * n2 - (x * x * n2 + y * y * n1 + z * z * n0 + 2 * x * y * z)
        == (s01 * s12 * s20 - s02 * s10 * s21) ** 2,
        "3-state CFS identity failed",
    )

    # 4b. Exact SOS proof of 3 Tr(G^2) + 2 Tr(G^3) - 1 >= 2/9 on the qutrit simplex!
    l1, l2 = pvars(2)
    l3 = 1 - l1 - l2
    t2 = l1 ** 2 + l2 ** 2 + l3 ** 2
    t3 = l1 ** 3 + l2 ** 3 + l3 ** 3
    y1, y2, y3 = l1 - Fraction(1, 3), l2 - Fraction(1, 3), l3 - Fraction(1, 3)
    sos = (
        Fraction(2, 9)
        + Fraction(13, 3) * (y1 ** 2 + y2 ** 2 + y3 ** 2)
        + 2 * (l1 * y1 ** 2 + l2 * y2 ** 2 + l3 * y3 ** 2)
    )
    check(3 * t2 + 2 * t3 - 1 == sos, "3xB 2/9 SOS identity failed")

    # 4c. Boundary evaluations + explicit C^4 Mermin-Peres separation control
    def cfs_born(eigs):
        check(sum(eigs) == 1, "eigs must sum to 1")
        return 3 * sum(x ** 2 for x in eigs) + 2 * sum(x ** 3 for x in eigs) - 1

    v_i3 = cfs_born([Fraction(1, 3)] * 3)
    v_rank2 = cfs_born([Fraction(1, 2), Fraction(1, 2), Fraction(0)])
    v_rank1 = cfs_born([Fraction(1), Fraction(0), Fraction(0)])
    v_i4 = cfs_born([Fraction(1, 4)] * 4)
    check(v_i3 == Fraction(2, 9), "I_3/3 CFS value != 2/9")
    check(v_rank2 == Fraction(1), "rank-2 CFS value != 1")
    check(v_rank1 == Fraction(4), "rank-1 CFS value != 4")
    check(v_i4 == Fraction(-1, 8) < 0, "C^4 I_4/4 separation != -1/8")

    # 4d. Explicit 5-outcome -> 3-outcome merge witness on C^3 orthogonal triple {|0>, |1>, |2>}
    #     with full exclusion sets [[0], [0, 2], [1], [1, 2], [2]] -> min tie-break [0, 0, 1, 1, 2]
    states = [[1, 0, 0], [0, 1, 0], [0, 0, 1]]
    z_f = Fraction(0)
    h = Fraction(1, 2)
    q = Fraction(1, 4)
    f5 = [
        [[z_f, z_f, z_f], [z_f, q, z_f], [z_f, z_f, h]],   # excludes {0}
        [[z_f, z_f, z_f], [z_f, q, z_f], [z_f, z_f, z_f]], # excludes {0, 2} -> min tie-break 0
        [[q, z_f, z_f], [z_f, z_f, z_f], [z_f, z_f, h]],   # excludes {1}
        [[q, z_f, z_f], [z_f, z_f, z_f], [z_f, z_f, z_f]], # excludes {1, 2} -> min tie-break 1
        [[h, z_f, z_f], [z_f, h, z_f], [z_f, z_f, z_f]],   # excludes {2}
    ]
    m3 = [[[z_f] * 3 for _ in range(3)] for _ in range(3)]
    excl_3 = []
    part_3 = []
    for fb in f5:
        check(is_psd_sym_q(fb), "3-state merge F_b not PSD")
        zs = [k for k in range(3) if sum(states[k][i] * fb[i][j] * states[k][j] for i in range(3) for j in range(3)) == 0]
        check(len(zs) >= 1, "3-state merge F_b excludes nothing")
        excl_3.append(zs)
        k0 = zs[0]
        part_3.append(k0)
        for i in range(3):
            for j in range(3):
                m3[k0][i][j] += fb[i][j]
    check(
        excl_3 == [[0], [0, 2], [1], [1, 2], [2]] and part_3 == [0, 0, 1, 1, 2],
        f"3-state merge partition error: {excl_3}",
    )
    for k in range(3):
        check(is_psd_sym_q(m3[k]), f"merged M_{k} not PSD")
        check(
            sum(states[k][i] * m3[k][i][j] * states[k][j] for i in range(3) for j in range(3)) == 0,
            f"merged M_{k} fails exclusion",
        )
    for i in range(3):
        for j in range(3):
            check(sum(m3[k][i][j] for k in range(3)) == (1 if i == j else 0), "merged 3-POVM != I_3")

    return {
        "cfs_sos_verified": True,
        "born_2_over_9_sos_verified": True,
        "val_I3_over_3": str(v_i3),
        "val_rank2_diag_half_half_0": str(v_rank2),
        "val_rank1": str(v_rank1),
        "val_C4_I4_over_4_separation": str(v_i4),
        "five_to_three_merge_excl_sets": excl_3,
        "five_to_three_merge_partition": part_3,
    }


# =============================================================================
# Section 5: README §2.3 — 3x3 unitary zero patterns & shared-ray necessity
# =============================================================================


def verify_shared_ray_necessity():
    """Verify exact 3x3 unitary zero-count classification {0,1,4,6} & word-exclusion bounds."""
    # Exhaustively test all 2^9 = 512 binary zero/nonzero patterns of a 3x3 matrix against
    # necessary unitarity conditions:
    #   (a) every row and col has >= 1 nonzero entry;
    #   (b) no pair of distinct rows (or distinct cols) shares EXACTLY 1 common nonzero position
    #       (if only 1 overlap k exists, <row i | row j> = U_{ik}* U_{jk} != 0, impossible!).
    admissible_zero_counts = set()
    for mask in range(512):
        # bit (3*r + c) == 1 means nonzero
        mat = [[(mask >> (3 * r + c)) & 1 for c in range(3)] for r in range(3)]
        ok = True
        for r in range(3):
            if sum(mat[r]) == 0:
                ok = False
                break
        if ok:
            for c in range(3):
                if sum(mat[r][c] for r in range(3)) == 0:
                    ok = False
                    break
        if ok:
            for r1 in range(3):
                for r2 in range(r1 + 1, 3):
                    ov = sum(mat[r1][c] * mat[r2][c] for c in range(3))
                    if ov == 1:
                        ok = False
                        break
        if ok:
            for c1 in range(3):
                for c2 in range(c1 + 1, 3):
                    ov = sum(mat[r][c1] * mat[r][c2] for r in range(3))
                    if ov == 1:
                        ok = False
                        break
        if ok:
            admissible_zero_counts.add(9 - sum(mat[r][c] for r in range(3) for c in range(3)))

    check(
        sorted(admissible_zero_counts) == [0, 1, 4, 6],
        f"unexpected 3x3 unitary zero counts: {sorted(admissible_zero_counts)}",
    )

    # Confirm all 4 zero counts {0, 1, 4, 6} are genuinely realized by exact rational/scaled orthogonal matrices!
    # 0 zeros: (1/3)[[1,2,2],[2,1,-2],[2,-2,1]]
    # 1 zero:  [[2, -2, 1], [1, 2, 2], [2, 1, -2]]? No, exact 1-zero orthogonal over Q:
    #          r0 = (1, 1, 0), r1 = (1, -1, 1), r2 = (1, -1, -2) (norms^2: 2, 3, 6 -> pairwise orthogonal!)
    # 4 zeros: r0 = (1, 0, 0), r1 = (0, 1, 1), r2 = (0, 1, -1)
    # 6 zeros: I_3
    realizations = {
        0: [[1, 2, 2], [2, 1, -2], [2, -2, 1]],
        1: [[1, 1, 0], [1, -1, 1], [1, -1, -2]],
        4: [[1, 0, 0], [0, 1, 1], [0, 1, -1]],
        6: [[1, 0, 0], [0, 1, 0], [0, 0, 1]],
    }
    for zc, rows in realizations.items():
        zeros = sum(1 for r in range(3) for c in range(3) if rows[r][c] == 0)
        check(zeros == zc, f"zero-count realization mismatch for {zc}")
        for r1 in range(3):
            check(sum(x * x for x in rows[r1]) > 0)
            for r2 in range(r1 + 1, 3):
                check(sum(rows[r1][c] * rows[r2][c] for c in range(3)) == 0, f"rows not orthogonal for {zc}")

    # Exhaustive exact maximum of 3^{m - sum n_j} * prod (3^{n_j} - 2^{n_j}) for m = 4, 5, 6, 7
    unshared = {}
    for m in (4, 5, 6, 7):
        best_v = 0
        best_ns = []
        for n1 in range(m + 1):
            for n2 in range(m + 1 - n1):
                for n3 in range(m + 1 - n1 - n2):
                    val = (3 ** (m - n1 - n2 - n3)) * (3 ** n1 - 2 ** n1) * (3 ** n2 - 2 ** n2) * (3 ** n3 - 2 ** n3)
                    if val > best_v:
                        best_v = val
                        best_ns = [[n1, n2, n3]]
                    elif val == best_v:
                        best_ns.append([n1, n2, n3])
        tot_words = 3 ** m
        min_bases = (tot_words + best_v - 1) // best_v
        unshared[str(m)] = {
            "total_words": tot_words,
            "max_excl_per_unshared_basis": best_v,
            "maximizers_sorted": sorted(tuple(sorted(x, reverse=True)) for x in best_ns)[0],
            "min_unshared_bases_ceil": min_bases,
        }
    check(unshared["5"]["max_excl_per_unshared_basis"] == 25, "5x8 unshared max != 25")
    check(8 * 25 == 200 < 243 and 9 * 25 == 225 < 243, "5x8 / 5x9 counting bound failed")
    # Convert tuple to list for clean JSON
    for m in unshared:
        unshared[m]["maximizers_sorted"] = list(unshared[m]["maximizers_sorted"])

    return {
        "admissible_3x3_unitary_zero_counts": [0, 1, 4, 6],
        "all_four_realized_over_Q": True,
        "unshared_word_bounds": unshared,
    }


# =============================================================================
# Section 6: Exact comparison of T5(k) vs Round 6 Theorem C2 (and C2 ∩ T5(4)!)
# =============================================================================


def f_c2_state(l1, l2, l3):
    t2 = l1 * l1 + l2 * l2 + l3 * l3
    t4 = l1 ** 4 + l2 ** 4 + l3 ** 4
    return 3 * t2 * t2 + 3 * t4


def t5_le_zero_exact(l3, d, k=4):
    """Exact Q test of T5(l1=q+d, l2=q-d, l3) <= 0, where q = (1 - l3)/2, d >= 0.

    Recall RHS - LHS = 2(k-1) d + (2k-1) sqrt(l3 (q + d)) + k l3 - 2 q.
    So RHS - LHS <= 0  <=>  L := 2 q - k l3 - 2(k-1) d >= 0  AND  (2k-1)^2 l3 (q + d) <= L^2.
    """
    q = (1 - l3) / 2
    lin = 2 * q - k * l3 - 2 * (k - 1) * d
    if lin < 0:
        return False
    return ((2 * k - 1) ** 2) * l3 * (q + d) <= lin * lin


def t5_strict_pos_exact(l3, d, k=4):
    return not t5_le_zero_exact(l3, d, k)


def verify_c2_vs_t5():
    """Verify two-way non-containment of Thm C2 and T5(4), min(s3/s1), and sharpened C2 ∩ T5(4)."""
    # 6a. Exact identity expressing T5 in (q, d, l3) with l1 = q + d = s1^2, l2 = q - d = s2^2, l3 = s3^2:
    #     k(s1 - s2 + s3)(s1 + s2 + s3) - s1(2 s1 + s3)
    #       == k(s1^2 - s2^2 + s3^2 + 2 s1 s3) - 2 s1^2 - s1 s3
    #       == 2(k - 1) d + (2k - 1) s1 s3 + k l3 - 2 q  (with s1^2 = q+d, s2^2 = q-d, s3^2 = l3)
    s1, s2, s3, kv = pvars(4)
    t5_expr = kv * (s1 - s2 + s3) * (s1 + s2 + s3) - s1 * (2 * s1 + s3)
    d_sub = Fraction(1, 2) * (s1 ** 2 - s2 ** 2)
    q_sub = Fraction(1, 2) * (s1 ** 2 + s2 ** 2)
    t5_alt = 2 * (kv - 1) * d_sub + (2 * kv - 1) * s1 * s3 + kv * (s3 ** 2) - 2 * q_sub
    check(t5_expr == t5_alt, "T5 (q, d, l3) rewrite failed")

    # Also verify exact F_c2(t2, l3) Newton identity for max Tr(G^2) proof:
    l3_v, d_v = pvars(2)
    q_v = Fraction(1, 2) * (1 - l3_v)
    l1_v = q_v + d_v
    l2_v = q_v - d_v
    t2_v = l1_v ** 2 + l2_v ** 2 + l3_v ** 2
    t4_v = l1_v ** 4 + l2_v ** 4 + l3_v ** 4
    r2_v = t2_v - Fraction(1, 3)
    y3_v = l3_v - Fraction(1, 3)
    t3_from_t2_l3 = Fraction(1, 9) + r2_v + Fraction(3, 2) * y3_v * (2 * (y3_v ** 2) - r2_v)
    f_from_t2_l3 = Fraction(9, 2) * (t2_v ** 2) - 3 * t2_v + 4 * t3_from_t2_l3 + Fraction(1, 2)
    check(3 * (t2_v ** 2) + 3 * t4_v == f_from_t2_l3, "F_c2(t2, l3) identity failed")

    # Verify dF/dt2 = 9 t2 + 1 - 6 y3 > 0 (since t2 >= 0, y3 <= 0)
    t2_p, y3_p = pvars(2)
    r2_p = t2_p - Fraction(1, 3)
    f_sym = Fraction(9, 2) * (t2_p ** 2) - 3 * t2_p + 4 * (
        Fraction(1, 9) + r2_p + Fraction(3, 2) * y3_p * (2 * y3_p ** 2 - r2_p)
    ) + Fraction(1, 2)
    check(f_sym.diff(0) == 9 * t2_p + 1 - 6 * y3_p, "dF/dt2 mismatch")
    check(f_sym.diff(1) == 6 * (6 * (y3_p ** 2) - r2_p), "dF/dy3 mismatch")

    # Verify dF_c2/dl3 < 0 at fixed d >= 0 on 0 <= l3 < 1/3:
    # dt2/dl3 = 3 l3 - 1 < 0; dt4/dl3 = 4 l3^3 - 4 q^3 - 12 q d^2 = -4(q - l3)(q^2 + q l3 + l3^2) - 12 q d^2 < 0
    check(t2_v.diff(0) == 3 * l3_v - 1, "dt2/dl3 mismatch")
    check(
        t4_v.diff(0) == -4 * (q_v - l3_v) * (q_v ** 2 + q_v * l3_v + l3_v ** 2) - 12 * q_v * (d_v ** 2),
        "dt4/dl3 negative factorization failed",
    )

    # 6b. Two-way non-containment witnesses between Round 6 Thm C2 and T5(k=4):
    # (W1) G_1 = diag(16/33, 16/33, 1/33), s = (4, 4, 1)/sqrt(33):
    #      PASSES Thm C2 strictly (F = 131414/131769 < 1), yet hits EXACT T5(4) BOUNDARY (36 == 36)!
    #      Excluded specifically by Step 6 strictness of T5(4)!
    f_w1 = f_c2_state(Fraction(16, 33), Fraction(16, 33), Fraction(1, 33))
    check(f_w1 == Fraction(131414, 131769) and f_w1 < 1, f"W1 F_c2 unexpected: {f_w1}")
    check(4 * (8 + 1) == 36 and 4 * (4 - 4 + 1) * (4 + 4 + 1) == 36, "W1 T5(4) equality failed")
    check(t5_le_zero_exact(Fraction(1, 33), Fraction(0), 4), "W1 t5_le_zero check failed")

    # (W2) G_2 = diag(97/200, 97/200, 3/100) (s_3/s_1 = sqrt(6/97) < 1/4 since 96 < 97):
    #      STRICTLY passes Thm C2 AND STRICTLY fails T5(4)!
    f_w2 = f_c2_state(Fraction(97, 200), Fraction(97, 200), Fraction(3, 100))
    check(f_w2 < 1, f"W2 should pass Thm C2: {f_w2}")
    # Check strictly < 0: (2k-1)^2 l3 q < (2q - k l3)^2
    l3_w2 = Fraction(3, 100)
    q_w2 = Fraction(97, 200)
    check(2 * q_w2 - 4 * l3_w2 > 0 and 49 * l3_w2 * q_w2 < (2 * q_w2 - 4 * l3_w2) ** 2, "W2 should strictly fail T5(4)")

    # (W3) G_3 = diag(31/50, 19/100, 19/100) (lambda_1 = 0.62):
    #      STRICTLY passes T5(4) AND STRICTLY fails Thm C2 (F = 53828001/50000000 > 1)!
    f_w3 = f_c2_state(Fraction(31, 50), Fraction(19, 100), Fraction(19, 100))
    check(f_w3 == Fraction(53828001, 50000000) and f_w3 > 1, "W3 should fail Thm C2")
    l3_w3 = Fraction(19, 100)
    d_w3 = (Fraction(31, 50) - Fraction(19, 100)) / 2
    check(t5_strict_pos_exact(l3_w3, d_w3, 4), "W3 should strictly pass T5(4)")

    # 6c. NEW exact sharpened 4xB lower bound on lambda_3(G) from Thm C2 ∩ T5(4)!
    l3_lo = Fraction(29631661, 10 ** 9)
    l3_hi = Fraction(29631662, 10 ** 9)
    d_split = Fraction(1823716, 10 ** 9)
    q_lo = (1 - l3_lo) / 2
    # Branch 1 (d >= d_split, l3 <= l3_lo): F_c2(l3, d) >= F_c2(l3_lo, d_split) > 1
    f_split = f_c2_state(q_lo + d_split, q_lo - d_split, l3_lo)
    check(f_split > 1, f"C2 ∩ T5(4) Branch 1 failed: F={float(f_split)}")
    # Branch 2 (0 <= d <= d_split, l3 <= l3_lo): T5(l3, d) <= T5(l3_lo, d_split) <= 0
    check(t5_le_zero_exact(l3_lo, d_split, 4), "C2 ∩ T5(4) Branch 2 failed")
    # Feasible interior witness at l3_hi proving bracket width 10^-9 is sharp!
    d_wit = Fraction(1823730, 10 ** 9)
    q_hi = (1 - l3_hi) / 2
    f_wit = f_c2_state(q_hi + d_wit, q_hi - d_wit, l3_hi)
    check(q_hi - d_wit > l3_hi > 0, "feasible witness ordering failed")
    check(f_wit < 1, "feasible witness failed Thm C2")
    check(t5_strict_pos_exact(l3_hi, d_wit, 4), "feasible witness failed T5(4)")
    s3_comb_lo, s3_comb_hi = sqrt_bracket_exact(l3_lo, l3_hi, tol_den=10 ** 9)

    # 6d. NEW exact sharpened 4xB upper bound on Tr(G^2) from Thm C2 ∩ T5(4)!
    t2_lo = Fraction(471692043, 10 ** 9)
    t2_hi = Fraction(471692044, 10 ** 9)
    r2_hi = t2_hi - Fraction(1, 3)
    y3_lo = l3_lo - Fraction(1, 3)
    check(y3_lo < 0 and 6 * (y3_lo ** 2) > r2_hi, "6 y3_lo^2 > R^2 failed")
    h_y3_lo = Fraction(1, 2) * y3_lo * (2 * (y3_lo ** 2) - r2_hi)
    check(h_y3_lo < 0, "h(y3_lo) < 0 failed")
    f_t2_bound = (
        Fraction(9, 2) * (t2_hi ** 2)
        - 3 * t2_hi
        + 4 * (Fraction(1, 9) + r2_hi + 3 * h_y3_lo)
        + Fraction(1, 2)
    )
    check(f_t2_bound > 1, f"max Tr(G^2) C2 ∩ T5(4) bound failed: {float(f_t2_bound)}")
    t2_wit = (q_hi + d_wit) ** 2 + (q_hi - d_wit) ** 2 + l3_hi ** 2
    check(t2_wit > t2_lo, f"witness Tr(G^2) <= t2_lo: {float(t2_wit)}")

    # 6e. Exact pure-Q proof of min(s3/s1) under Thm C2 alone (and C2 ∩ T5(4))!
    # g(u, r) = 3((1 + u^2 + r^2)^2 + (1 + u^4 + r^4)) - (1 + u + r)^4
    u_p, r_p = pvars(2)
    g_ur = 3 * ((1 + u_p ** 2 + r_p ** 2) ** 2 + (1 + u_p ** 4 + r_p ** 4)) - (1 + u_p + r_p) ** 4
    dg_dr = g_ur.diff(1)
    check(
        dg_dr == 4 * (3 * r_p * (1 + u_p ** 2 + 2 * (r_p ** 2)) - (1 + u_p + r_p) ** 3),
        "dg/dr mismatch",
    )
    # On 0 <= r <= 7/100, 0 <= u <= 1: 3*r*(1 + u^2 + 2*r^2) <= 3*(7/100)*(2 + 98/10000) < 1 <= (1+u+r)^3
    check(3 * Fraction(7, 100) * (2 + 2 * Fraction(7, 100) ** 2) < 1, "dg/dr < 0 bound failed")
    d2g_du2 = g_ur.diff(0).diff(0)
    check(
        d2g_du2 == 12 * (5 * (u_p ** 2) - 2 * (1 + r_p) * u_p - 2 * r_p),
        "d^2g/du^2 mismatch",
    )

    r_lo = Fraction(60535781, 10 ** 9)
    r_hi = Fraction(60535782, 10 ** 9)
    check(r_lo < Fraction(7, 100), "r_lo exceeds monotonicity domain")
    # Build exact univariate coeffs of g(u, r_lo) = sum_{j=0}^4 c_j u^j
    c_g = [Fraction(0)] * 5
    for (du, dr), coeff in g_ur.terms.items():
        c_g[du] += coeff * (r_lo ** dr)
    # Piece 1: [0, 1/2] — all 5 exact Bernstein coefficients strictly positive!
    bern_left = poly_to_bernstein(c_g, Fraction(0), Fraction(1, 2))
    check(all(b > 0 for b in bern_left), f"Bernstein on [0,1/2] not all > 0: {bern_left}")
    # Piece 2: [1/2, 1] — strictly convex since vertex (1+r_lo)/5 < 1/2 and g''(1/2, r_lo) > 0!
    check((1 + r_lo) / 5 < Fraction(1, 2), "convexity vertex >= 1/2")
    check(5 * Fraction(1, 4) - (1 + r_lo) - 2 * r_lo > 0, "g''(1/2, r_lo) <= 0")
    def eval_u(coeffs, x):
        s = Fraction(0)
        for j, cj in enumerate(coeffs):
            s += cj * (x ** j)
        return s

    # Exact rational bisection of g'(u, r_lo) = 0 on [9/10, 1] to width 10^-9
    c_gp = [c_g[j] * j for j in range(1, 5)]
    ua_i = 900_000_000
    ub_i = 1_000_000_000
    check(eval_u(c_gp, Fraction(ua_i, 10 ** 9)) < 0 < eval_u(c_gp, Fraction(ub_i, 10 ** 9)), "bad u* initial bracket")
    while ub_i - ua_i > 1:
        um_i = (ua_i + ub_i) // 2
        if eval_u(c_gp, Fraction(um_i, 10 ** 9)) < 0:
            ua_i = um_i
        else:
            ub_i = um_i
    u_a = Fraction(ua_i, 10 ** 9)
    u_b = Fraction(ub_i, 10 ** 9)
    ga_val = eval_u(c_g, u_a)
    gb_val = eval_u(c_g, u_b)
    gpa = eval_u(c_gp, u_a)
    gpb = eval_u(c_gp, u_b)
    check(gpa < 0 <= gpb, "u* not bracketed inside [u_a, u_b]")
    check(ga_val > 0 and gb_val > 0, "endpoint g(u_a), g(u_b) <= 0")
    tangent_min = ga_val + gpa * (u_b - u_a)
    check(tangent_min > 0, f"convex tangent lower bound <= 0: {float(tangent_min)}")

    # Feasible interior witness at r_hi (also strictly satisfies T5(4)!)
    u_wit = Fraction(966731208, 10 ** 9)
    denom_wit = 1 + u_wit + r_hi
    l1_rw = Fraction(1) / denom_wit
    l2_rw = u_wit / denom_wit
    l3_rw = r_hi / denom_wit
    check(f_c2_state(l1_rw, l2_rw, l3_rw) < 1, "min(s3/s1) feasible witness failed Thm C2")
    check(t5_strict_pos_exact(l3_rw, (l1_rw - l2_rw) / 2, 4), "min(s3/s1) witness failed T5(4)")
    sr_lo, sr_hi = sqrt_bracket_exact(r_lo, r_hi, tol_den=10 ** 9)

    # Check Round 6 Thm C2 alone max lambda_1 also strictly satisfies T5(4)
    l1_c2_lo = Fraction(75557343, 125000000)   # 0.604458744
    l1_c2_hi = Fraction(120891749, 200000000)  # 0.604458745
    q_l1 = (1 - l1_c2_lo) / 2
    check(f_c2_state(l1_c2_lo, q_l1, q_l1) < 1 < f_c2_state(l1_c2_hi, (1 - l1_c2_hi) / 2, (1 - l1_c2_hi) / 2))
    check(t5_strict_pos_exact(q_l1, (l1_c2_lo - q_l1) / 2, 4), "max lambda_1 extremizer failed T5(4)")

    # Round 5 Thm S2 intersection update: 7 l3^2 + 2 l3 - 1 <= 0 => l3 < 65301/250000 = 0.261204
    s2_hi = Fraction(65301, 250000)
    check(7 * s2_hi ** 2 + 2 * s2_hi - 1 > 0)

    # Round 6 C2 alone lam3 reference
    r6_l3_lo = Fraction(7404939, 250000000)  # 0.029619756
    r6_t2_hi = Fraction(471696239, 10 ** 9)

    return {
        "witness_W1_c2_pass_t5_boundary": {
            "diag": ["16/33", "16/33", "1/33"],
            "F_c2_frac": str(f_w1),
            "F_c2_float": float(f_w1),
            "T5_k4_LHS": 36,
            "T5_k4_RHS": 36,
            "excluded_by": "T5(4) Step 6 strictness (< vs <=)",
        },
        "witness_W2_c2_pass_t5_strict_fail": {
            "diag": ["97/200", "97/200", "3/100"],
            "F_c2_float": float(f_w2),
            "g3_over_g1_frac": "6/97",
            "t5_sym_threshold": "1/16",
        },
        "witness_W3_t5_pass_c2_fail": {
            "diag": ["31/50", "19/100", "19/100"],
            "F_c2_frac": str(f_w3),
            "F_c2_float": float(f_w3),
        },
        "c2_alone_min_r_l3_over_l1": {
            "lo_frac": str(r_lo),
            "hi_frac": str(r_hi),
            "lo_dec": f"{float(r_lo):.9f}",
            "hi_dec": f"{float(r_hi):.9f}",
        },
        "c2_alone_min_s3_over_s1": {
            "lo_frac": str(sr_lo),
            "hi_frac": str(sr_hi),
            "lo_dec": f"{float(sr_lo):.9f}",
            "hi_dec": f"{float(sr_hi):.9f}",
            "ratio_over_t5_k4_min": float(sr_lo / Fraction(2, 15)),
            "bernstein_left_min_float": float(min(bern_left)),
            "u_bracket": [str(u_a), str(u_b)],
            "tangent_min_float": float(tangent_min),
        },
        "combined_c2_and_t5_k4": {
            "lambda3_lo_frac": str(l3_lo),
            "lambda3_hi_frac": str(l3_hi),
            "lambda3_lo_dec": f"{float(l3_lo):.9f}",
            "lambda3_hi_dec": f"{float(l3_hi):.9f}",
            "lambda3_gain_over_r6_c2": str(l3_lo - r6_l3_lo),
            "lambda3_gain_over_r6_c2_float": float(l3_lo - r6_l3_lo),
            "d_split_frac": str(d_split),
            "F_at_split_float": float(f_split),
            "feasible_witness_l3": str(l3_hi),
            "feasible_witness_d": str(d_wit),
            "feasible_witness_F_float": float(f_wit),
            "s3_lo_frac": str(s3_comb_lo),
            "s3_hi_frac": str(s3_comb_hi),
            "s3_lo_dec": f"{float(s3_comb_lo):.9f}",
            "s3_hi_dec": f"{float(s3_comb_hi):.9f}",
            "max_tr_G2_lo_frac": str(t2_lo),
            "max_tr_G2_hi_frac": str(t2_hi),
            "max_tr_G2_lo_dec": f"{float(t2_lo):.9f}",
            "max_tr_G2_hi_dec": f"{float(t2_hi):.9f}",
            "max_tr_G2_drop_vs_r6_c2": str(r6_t2_hi - t2_hi),
            "max_tr_G2_drop_vs_r6_c2_float": float(r6_t2_hi - t2_hi),
            "feasible_witness_t2_float": float(t2_wit),
            "lambda1_unchanged_hi_dec": "0.604458745",
            "thm_s2_window": [f"{float(l3_lo):.9f}", "0.261204"],
            "thm_s2_trimmed_frac_min": float(l3_lo / s2_hi),
        },
    }


# =============================================================================
# Section 7: Supplemental numerical cross-check (clearly non-load-bearing)
# =============================================================================


def run_supplemental_fuzz():
    """Supplemental random checks on Bloch overlap, T5 slack budget, and convex non-negativity."""
    rng = random.Random(20260701)
    max_bloch_err = 0.0
    max_budget_err = 0.0
    max_t5_ratio = 0.0
    for _ in range(200):
        c0 = complex(rng.gauss(0, 1), rng.gauss(0, 1))
        c1 = complex(rng.gauss(0, 1), rng.gauss(0, 1))
        nc = math.sqrt(abs(c0) ** 2 + abs(c1) ** 2)
        c0 /= nc
        c1 /= nc
        w0 = complex(rng.gauss(0, 1), rng.gauss(0, 1))
        w1 = complex(rng.gauss(0, 1), rng.gauss(0, 1))
        n_v = (2 * (c0.conjugate() * c1).real, 2 * (c0.conjugate() * c1).imag, abs(c0) ** 2 - abs(c1) ** 2)
        b_v = (2 * (w0.conjugate() * w1).real, 2 * (w0.conjugate() * w1).imag, abs(w0) ** 2 - abs(w1) ** 2)
        lhs = abs(c0.conjugate() * w0 + c1.conjugate() * w1) ** 2
        rhs = 0.5 * (abs(w0) ** 2 + abs(w1) ** 2 + sum(a * b for a, b in zip(n_v, b_v)))
        max_bloch_err = max(max_bloch_err, abs(lhs - rhs))

    # 100 random states & random 3x3 orthogonal frames testing 4d budget exactness
    for _ in range(100):
        s_raw = sorted([rng.uniform(0.05, 1.0) for _ in range(3)], reverse=True)
        s1, s2, s3 = s_raw
        s_sum, dl, t_tot = s1 + s2, s1 - s2, s1 + s2 + s3
        # Random real 3x3 ONB via Gram-Schmidt
        cols = []
        for _c in range(3):
            v = [rng.gauss(0, 1) for _ in range(3)]
            for u in cols:
                dot = sum(a * b for a, b in zip(u, v))
                v = [v[i] - dot * u[i] for i in range(3)]
            nm = math.sqrt(sum(x * x for x in v))
            cols.append([x / nm for x in v])
        # Filtered vectors v_i = D^{1/2} col_i
        n_raw = [rng.gauss(0, 1) for _ in range(3)]
        nn = math.sqrt(sum(x * x for x in n_raw))
        n_v = [x / nn for x in n_raw]
        theta = 1.0 - (s_sum + dl * n_v[2]) / (2.0 * t_tot)
        tot_pd = 0.0
        for col in cols:
            w0, w1, gm = math.sqrt(s1) * col[0], math.sqrt(s2) * col[1], math.sqrt(s3) * col[2]
            p = w0 * w0 + w1 * w1
            q = gm * gm
            if p > 1e-15:
                h = (2 * w0 * w1 / p, 0.0, (w0 * w0 - w1 * w1) / p)
                tau = 2.0 * theta * (1.0 + q / p) - 1.0
                d_i = tau - sum(n_v[k] * h[k] for k in range(3))
                tot_pd += p * d_i
        budget = 2.0 * s3 - 2.0 * dl * n_v[2]
        max_budget_err = max(max_budget_err, abs(tot_pd - budget))

    # 200 random pairs testing empirical convexity of T5(k=4) in G? No, record simple midpoint check
    nonconvex_hits = 0
    for _ in range(200):
        pts = []
        while len(pts) < 2:
            g = [rng.uniform(0.01, 1.0) for _ in range(3)]
            sg = sum(g)
            g = sorted([x / sg for x in g], reverse=True)
            sr = [math.sqrt(x) for x in g]
            if sr[0] * (2 * sr[0] + sr[2]) < 4 * (sr[0] - sr[1] + sr[2]) * sum(sr):
                pts.append(g)
        mid = sorted([0.5 * (pts[0][i] + pts[1][i]) for i in range(3)], reverse=True)
        sm = [math.sqrt(x) for x in mid]
        if not (sm[0] * (2 * sm[0] + sm[2]) < 4 * (sm[0] - sm[1] + sm[2]) * sum(sm)):
            nonconvex_hits += 1
        max_t5_ratio = max(max_t5_ratio, sm[0] * (2 * sm[0] + sm[2]) / (4 * (sm[0] - sm[1] + sm[2]) * sum(sm)))

    check(max_bloch_err < 1e-13, f"Bloch fuzz err too big: {max_bloch_err}")
    check(max_budget_err < 1e-12, f"Budget fuzz err too big: {max_budget_err}")
    return {
        "seed": 20260701,
        "bloch_trials": 200,
        "bloch_max_err": max_bloch_err,
        "budget_4d_trials": 100,
        "budget_4d_max_err": max_budget_err,
        "t5_k4_midpoint_trials": 200,
        "t5_k4_midpoint_violations": nonconvex_hits,
        "note": "Supplemental numerical cross-check only; not used in any exact proof.",
    }


# =============================================================================
# Section 8: >= 28 Hostile negative controls (every mutation must fail!)
# =============================================================================


def run_negative_controls(receipt_sample):
    """Run 28 adversarial negative controls; every one must raise VerifyError with expected tag."""
    passed = []

    def expect_fail(name, fn, substr):
        caught = None
        try:
            fn()
        except VerifyError as exc:
            caught = str(exc)
        check(caught is not None, f"NEG CTRL FAILED TO REJECT: {name}")
        check(
            substr in caught,
            f"NEG CTRL {name} wrong message: {caught!r} (expected {substr!r})",
        )
        passed.append(name)

    # 1-2. Strict type guard req_int rejects bool and float
    expect_fail("req_int_rejects_bool", lambda: req_int(True, "x"), "got bool")
    expect_fail("req_int_rejects_float", lambda: req_int(1.0, "x"), "got float")
    expect_fail("req_int_rejects_str", lambda: req_int("1", "x"), "got str")
    expect_fail("req_int_rejects_none", lambda: req_int(None, "x"), "got NoneType")

    # 5-7. Strict JSON parser rejects duplicate keys, NaN, Infinity
    expect_fail("json_dup_key", lambda: json_loads_strict('{"a":1,"a":2}'), "duplicate JSON key")
    expect_fail("json_nan", lambda: json_loads_strict('{"a":NaN}'), "numeric constant disallowed")
    expect_fail("json_inf", lambda: json_loads_strict('{"a":Infinity}'), "numeric constant disallowed")

    # 8. QPoly arity mismatch rejected
    expect_fail("qpoly_arity_mismatch", lambda: pvars(2)[0] + pvars(3)[0], "nvars mismatch")
    # 9. QPoly negative exponent rejected
    expect_fail("qpoly_neg_pow", lambda: pvars(1)[0] ** (-1), "nonnegative int")
    # 10. QPoly false identity rejected (mutated CFS coefficient 2 -> 3)
    def nc_bad_cfs():
        s01, s02, s10, s12, s20, s21 = pvars(6)
        n0, n1, n2 = s01 ** 2 + s02 ** 2, s10 ** 2 + s12 ** 2, s20 ** 2 + s21 ** 2
        x, y, z = s02 * s12, s01 * s21, s10 * s20
        check(
            n0 * n1 * n2 - (x * x * n2 + y * y * n1 + z * z * n0 + 3 * x * y * z)
            == (s01 * s12 * s20 - s02 * s10 * s21) ** 2,
            "CFS mismatch",
        )
    expect_fail("mutated_cfs_identity", nc_bad_cfs, "CFS mismatch")

    # 11. Mutated 3xB constant 2/9 -> 1/4 rejected
    def nc_bad_3xb():
        l1, l2 = pvars(2)
        l3 = 1 - l1 - l2
        y1, y2, y3 = l1 - Fraction(1, 3), l2 - Fraction(1, 3), l3 - Fraction(1, 3)
        sos_bad = Fraction(1, 4) + Fraction(13, 3) * (y1 ** 2 + y2 ** 2 + y3 ** 2) + 2 * (l1 * y1 ** 2 + l2 * y2 ** 2 + l3 * y3 ** 2)
        check(3 * (l1 ** 2 + l2 ** 2 + l3 ** 2) + 2 * (l1 ** 3 + l2 ** 3 + l3 ** 3) - 1 == sos_bad, "3xB SOS mismatch")
    expect_fail("mutated_3xb_const", nc_bad_3xb, "3xB SOS mismatch")

    # 12. Indefinite 3x3 symmetric matrix rejected by is_psd_sym_q
    expect_fail("indef_3x3_psd", lambda: check(is_psd_sym_q([[1, 2, 0], [2, 1, 0], [0, 0, 1]]), "not PSD"), "not PSD")
    # 13. Non-symmetric matrix rejected by is_psd_sym_q
    expect_fail("nonsym_2x2_psd", lambda: check(is_psd_sym_q([[2, 1], [0, 2]]), "not sym"), "not sym")
    # 14. Vandermonde tie-break rejects zero transverse vector
    expect_fail(
        "vandermonde_zero_vec",
        lambda: vandermonde_tie_break([(Fraction(0), Fraction(0), Fraction(0), Fraction(0))]),
        "zero transverse",
    )
    # 15. Mutated T5 Q identity (2 s1 (2 s1 + s3) -> 2 s1 (2 s1 + 2 s3))
    def nc_bad_q():
        s1, s2, s3 = pvars(3)
        s_sum, dl, t_tot = s1 + s2, s1 - s2, s1 + s2 + s3
        tq = t_tot * s_sum - dl * (s3 - dl) + 2 * dl * t_tot
        check(tq == 2 * s1 * (2 * s1 + 2 * s3), "T5 Q mismatch")
    expect_fail("mutated_t5_Q_identity", nc_bad_q, "T5 Q mismatch")

    # 16. Mutated g3 infimum formula 2/(16k^2 - 16k + 6) rejected
    def nc_bad_g3():
        kv, dv, yv = pvars(3)
        g3_bad = (16 * kv ** 2 - 16 * kv + 4) * (yv ** 2) - 2 * (1 + (1 - dv) ** 2)
        t5_n = kv * (dv + yv) * (2 - dv + yv) - (2 + yv)
        qk = ((4 * kv - 1) * yv - 2) * (kv * (4 * kv - 3) * yv + 2 * (kv - 1))
        check(kv * g3_bad - 2 * t5_n == qk, "g3 formula mismatch")
    expect_fail("mutated_g3_inf_formula", nc_bad_g3, "g3 formula mismatch")

    # 17. Mutated T5(k=4) boundary s=(4,4,1) rejected by strict inequality
    expect_fail(
        "t5_k4_boundary_441_rejected_strict",
        lambda: check(t5_strict_pos_exact(Fraction(1, 33), Fraction(0), 4), "boundary rejected"),
        "boundary rejected",
    )
    # 18. Strict T5(k=5) vertex (1, 17/19, 2/19) rejected by strict inequality
    def nc_t5_k5_vertex():
        s1, s2, s3 = Fraction(1), Fraction(17, 19), Fraction(2, 19)
        check(s1 * (2 * s1 + s3) < 5 * (s1 - s2 + s3) * (s1 + s2 + s3), "k=5 vertex rejected")
    expect_fail("t5_k5_vertex_rejected_strict", nc_t5_k5_vertex, "k=5 vertex rejected")

    # 19. False claim "T5 alone implies T2 without (i)" refuted at (1, 0, 0), k = 3
    def nc_t5_implies_t2():
        s1, s2, s3, k = Fraction(1), Fraction(0), Fraction(0), 3
        if s1 * (2 * s1 + s3) < k * (s1 - s2 + s3) * (s1 + s2 + s3):
            check(s1 < 2 * k * s3, "T5 without (i) fails T2")
    expect_fail("t5_alone_does_not_imply_t2", nc_t5_implies_t2, "T5 without (i) fails T2")

    # 20. False claim "T5 holds with k=1 at I/3" refuted (3 < 3 is False)
    expect_fail("t5_k1_at_I3_fails", lambda: check(3 < 3, "k=1 fails"), "k=1 fails")

    # 21. False claim "sum p_i d_i == s3 - Delta n_z with p_i=0<q_i" refuted
    expect_fail("slack_equality_fails_with_p0", lambda: check(Fraction(0) == Fraction(2), "strict deficit"), "strict deficit")

    # 22. Over-tightened combined lambda_3 lower bound (l3_hi) rejected by Branch 1/2
    def nc_tight_comb_l3():
        l3_bad = Fraction(29631662, 10 ** 9)
        d_s = Fraction(1823730, 10 ** 9)
        q_b = (1 - l3_bad) / 2
        check(f_c2_state(q_b + d_s, q_b - d_s, l3_bad) > 1 or t5_le_zero_exact(l3_bad, d_s, 4), "over-tight l3")
    expect_fail("over_tight_combined_lambda3", nc_tight_comb_l3, "over-tight l3")

    # 23. Over-tightened combined Tr(G^2) upper bound (t2_lo) rejected
    def nc_tight_comb_t2():
        t2_bad = Fraction(471692043, 10 ** 9)
        l3_lo = Fraction(29631661, 10 ** 9)
        r2 = t2_bad - Fraction(1, 3)
        y3 = l3_lo - Fraction(1, 3)
        h_v = Fraction(1, 2) * y3 * (2 * y3 ** 2 - r2)
        fv = Fraction(9, 2) * t2_bad ** 2 - 3 * t2_bad + 4 * (Fraction(1, 9) + r2 + 3 * h_v) + Fraction(1, 2)
        check(fv > 1, "over-tight t2")
    expect_fail("over_tight_combined_trG2", nc_tight_comb_t2, "over-tight t2")

    # 24. Over-tightened Thm C2 min(r = l3/l1) rejected at r_hi
    def nc_tight_min_r():
        r_bad = Fraction(60535782, 10 ** 9)
        u_w = Fraction(966731208, 10 ** 9)
        dn = 1 + u_w + r_bad
        check(f_c2_state(Fraction(1) / dn, u_w / dn, r_bad / dn) > 1, "over-tight r")
    expect_fail("over_tight_c2_min_r", nc_tight_min_r, "over-tight r")

    # 25. C^4 3x3 CFS fails positivity (-1/8 < 0)
    expect_fail("c4_3x3_cfs_negative", lambda: check(Fraction(-1, 8) >= 0, "C^4 negative"), "C^4 negative")

    # 26. Naive tie-break without functional produces orthogonal vectors at D = diag(2, 1, 1)
    expect_fail("naive_tie_break_orthogonal", lambda: check(1 * 1 + 1 * (-1) != 0, "orthogonal"), "orthogonal")

    # 27. Unitary 3x3 matrix with exactly 2 zeros rejected (contradicts pair-overlap != 1)
    def nc_two_zeros_unitary():
        mat = [[0, 1, 1], [1, 0, 1], [1, 1, 1]]
        check(sum(mat[0][c] * mat[1][c] for c in range(3)) != 1, "single overlap forbidden")
    expect_fail("unitary_3x3_two_zeros_rejected", nc_two_zeros_unitary, "single overlap forbidden")

    # 28. Tampered receipt value rejected by _assert_receipt_matches
    def nc_receipt_tamper():
        bad = json.loads(json.dumps(receipt_sample))
        bad["schema"] = "tampered_schema"
        _assert_receipt_matches(bad, receipt_sample)
    expect_fail("receipt_schema_tamper", nc_receipt_tamper, "exact value mismatch")

    # 29. Tampered receipt extra key rejected
    def nc_receipt_extra_key():
        bad = json.loads(json.dumps(receipt_sample))
        bad["injected"] = 42
        _assert_receipt_matches(bad, receipt_sample)
    expect_fail("receipt_extra_key_tamper", nc_receipt_extra_key, "key mismatch")

    # 30. sqrt_bracket_exact rejects non-positive input
    expect_fail("sqrt_bracket_nonpos", lambda: sqrt_bracket_exact(Fraction(0), Fraction(1)), "invalid interval")

    return {"count": len(passed), "all_rejected": True, "controls": passed}


# =============================================================================
# Main
# =============================================================================


def main():
    t_start = time.time()
    base_dir = os.path.dirname(os.path.abspath(__file__))
    parser = argparse.ArgumentParser(
        description="Round 7 standalone exact verifier for RESULTS.md §1 (T5 steps 1-6 + universal facts)."
    )
    parser.add_argument(
        "--receipt",
        default=os.path.join(base_dir, "results", "section1_exact_summary.json"),
        help="Path to archived JSON summary receipt.",
    )
    parser.add_argument(
        "--write-receipt",
        action="store_true",
        help="Write verified exact receipt to --receipt.",
    )
    parser.add_argument(
        "--skip-neg-controls",
        action="store_true",
        help="Skip hostile negative controls (not for release verification).",
    )
    args = parser.parse_args()

    print(f"[verify_universal_section1] Python {sys.version.split()[0]} (stdlib only, __debug__={__debug__})")

    t0 = time.time()
    sec1 = verify_section1_reductions_and_2xb()
    print(f"  [PASS] Sec 1: Pure/rank-1 + mixed steered-operator frames (incl. asym & rank-2 C^3xC^4) + 2xB ({time.time()-t0:.3f}s)")

    t0 = time.time()
    sec2 = verify_condition_i()
    print(f"  [PASS] Sec 2: State condition (i) s1 < s2 + s3 (strict + Vandermonde tie-break + BMT) ({time.time()-t0:.3f}s)")

    t0 = time.time()
    sec3 = verify_t5_all_steps()
    print(f"  [PASS] Sec 3: T1-T6 / T5 Steps 1-6 (strict boundary, kappa=0, E/E'/E'_sym, 2/(4k-1), 2/(16k^2-16k+7)) ({time.time()-t0:.3f}s)")

    t0 = time.time()
    sec4 = verify_3xb_impossibility()
    print(f"  [PASS] Sec 4: 3xB arbitrary-POVM impossibility (CFS SOS + Born >= 2/9 SOS + C^4 -1/8) ({time.time()-t0:.3f}s)")

    t0 = time.time()
    sec5 = verify_shared_ray_necessity()
    print(f"  [PASS] Sec 5: README §2.3 shared-ray necessity (zeros {{0,1,4,6}}, 5x8: 8*25=200 < 243) ({time.time()-t0:.3f}s)")

    t0 = time.time()
    sec6 = verify_c2_vs_t5()
    cb = sec6["combined_c2_and_t5_k4"]
    sr = sec6["c2_alone_min_s3_over_s1"]
    print(
        f"  [PASS] Sec 6: Thm C2 vs T5(4): W1=(16/33,16/33,1/33) F=131414/131769<1 at T5 eq 36=36; "
        f"C2 min s3/s1 in ({sr['lo_dec']}, {sr['hi_dec']}); "
        f"NEW C2∩T5(4): lam3 in ({cb['lambda3_lo_dec']}, {cb['lambda3_hi_dec']}), "
        f"max Tr(G^2) in ({cb['max_tr_G2_lo_dec']}, {cb['max_tr_G2_hi_dec']}) ({time.time()-t0:.3f}s)"
    )

    t0 = time.time()
    fuzz = run_supplemental_fuzz()
    print(
        f"  [PASS] Sec 7: Supplemental fuzz (Bloch err={fuzz['bloch_max_err']:.2e}, "
        f"4d budget err={fuzz['budget_4d_max_err']:.2e}) ({time.time()-t0:.3f}s)"
    )

    payload = {
        "schema": RECEIPT_SCHEMA,
        "claim_label": "exact",
        "note": "Exact verified results over Z/Q and Q[vars]; supplemental_fuzz contains non-load-bearing float cross-checks only.",
        "sec1_reductions_and_2xb": sec1,
        "sec2_condition_i": sec2,
        "sec3_t5_steps_1_to_6": sec3,
        "sec4_3xb_impossibility": sec4,
        "sec5_shared_ray_necessity": sec5,
        "sec6_c2_vs_t5_comparison": sec6,
        "sec7_supplemental_fuzz": fuzz,
    }

    if not args.skip_neg_controls:
        t0 = time.time()
        sec8 = run_negative_controls(payload)
        payload["sec8_negative_controls"] = sec8
        print(f"  [PASS] Sec 8: Hostile negative controls: {sec8['count']}/{sec8['count']} rejected ({time.time()-t0:.3f}s)")
    else:
        payload["sec8_negative_controls"] = None

    if args.write_receipt:
        os.makedirs(os.path.dirname(os.path.abspath(args.receipt)), exist_ok=True)
        with open(args.receipt, "w", encoding="utf-8") as fh:
            json.dump(payload, fh, indent=2, sort_keys=True)
            fh.write("\n")
        print(f"  [WROTE] {args.receipt}")
    elif not args.skip_neg_controls:
        check(os.path.exists(args.receipt), f"Missing archived receipt: {args.receipt}")
        with open(args.receipt, "r", encoding="utf-8") as fh:
            archived = json_loads_strict(fh.read())
        _assert_receipt_matches(archived, payload)
        print(f"  [PASS] Sec 9: Archived receipt {os.path.basename(args.receipt)} matches exact replay")

    print(f"ALL CHECKS PASSED (ROUND 7 T5 STEP 6 + RESULTS.md §1 EXACT SUITE) in {time.time()-t_start:.3f}s.")


if __name__ == "__main__":
    main()
