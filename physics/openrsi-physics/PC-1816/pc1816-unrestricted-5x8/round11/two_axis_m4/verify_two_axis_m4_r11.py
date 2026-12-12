#!/usr/bin/env python3
"""Standalone stock-stdlib ZERO-FLOAT exact verifier for PC-1816 Round 11 Line 5:
`round11/two_axis_m4/` — Extending Explicit-Dual Rigidity to the 8-Parameter
Two-Axis Four-Setting Family F(U, D_1, D_2) = {I_3, U, D_1 U, D_2 U}.

Requirements enforced:
- Stock /usr/bin/python3 -B (Python 3.9.6) stdlib ONLY (zero shared/repo imports).
- ZERO float literals and ZERO float() / float Name references anywhere (AST-verifiable).
- ZERO vacuous 'and False' expressions and ZERO unused top-level definitions.
- Rejects -O / -OO, PYTHONOPTIMIZE != ""/"0", and any CLI arguments.
- Strict JSON loaders rejecting duplicate keys, NaN/Infinity, and floats on exact certs.

Sections verified:
  [1/7] Theorem M1: Universal Hadamard-Pullback Duality & All-State Diagonal Reduction
        (exact multivariate integer polynomial proof + exact 3x3 Haagerup uniqueness).
  [2/7] Theorem M2: Four Explicit Two-Axis Dual Families (M2a-M2e) Extending R10 Thm S2
        + Exact Closed-Form 4D Global Impossibility Regions (pi/6 box, arccos(4/5) hex,
        arccos(9/10) rank-1 box, pi/4 I_3/3 hex) over Z, Q, Q(sqrt(2)), Q(sqrt(3)).
  [3/7] Theorem M3: Complete Self-Contained 6D Continuous 1-Axis Characterization:
        exact S_3 gap reduction + 26 KB zero-float 2D dyadic cert (`cert_1axis_f3_2d_r11.json.gz`)
        + live Hesse 4x12 positive control (0/81 uncovered words over Z[i, sqrt(3)]).
  [4/7] Theorem M4: Exact Pullback Obstruction Barrier (strictly interior decompositions
        & Q(sqrt(3))-rank 9 for H_3_1, Real Cabello signs, 2-axis (2pi/3,0;0,2pi/3))
        + 6/6 exact mixed-column Farkas W_C = empty proofs (`cert_mixed_farkas_r11.json.gz`).
  [5/7] Theorem M5: Self-Contained Exact Q(sqrt(3)) Quantitative Local Isolation Around Hesse:
        (M5a) 4D H_3_0(U) [exact lam_4U = 6, r <= 93/5000, ||V-I||_F <= 107/10000],
        (M5b) Full 8D F(U, D_1, D_2) [lam_8D >= 4789/1000, r <= 159/10000, unaligned <= 1/1000],
        (M5c) 4D Haagerup / 2D 1-axis F_3 ball [||theta||_2 <= 7/100, closing M3's H leaves].
  [6/7] Numerical Results Reconciliation (`scan_8d_viability_r11.json`, `pullback_coverage_t4_r11.json`).
  [7/7] 43 Non-Vacuous Hostile Negative Controls with Explicit Positive Baselines.
"""
from collections import deque
import copy
from fractions import Fraction
import gzip
import hashlib
import itertools
import json
import math
import os
import sys
import time


class CertError(Exception):
    pass


def req(cond, msg):
    if not cond:
        raise CertError(msg)


def req_int(x, label):
    if type(x) is not int:
        raise CertError(f"{label}: expected strict int, got {type(x).__name__}")
    return x


def req_keys(obj, expected, label):
    if type(obj) is not dict:
        raise CertError(f"{label}: expected dict, got {type(obj).__name__}")
    got = set(obj.keys())
    if got != expected:
        raise CertError(f"{label}: key mismatch extra={sorted(got - expected)} missing={sorted(expected - got)}")


# ==============================================================================
# Strict JSON Loaders
# ==============================================================================
def _reject_dup_keys(pairs):
    out = {}
    for k, v in pairs:
        if k in out:
            raise CertError(f"Duplicate JSON key: {k!r}")
        out[k] = v
    return out


def _reject_nonfinite(tok):
    raise CertError(f"Non-finite JSON constant rejected: {tok!r}")


def _reject_float(tok):
    raise CertError(f"Float literal rejected in exact certificate: {tok!r}")


def strict_loads_exact(raw_text):
    return json.loads(
        raw_text,
        object_pairs_hook=_reject_dup_keys,
        parse_constant=_reject_nonfinite,
        parse_float=_reject_float,
    )


def strict_load_exact_file(path):
    if path.endswith(".gz"):
        with gzip.open(path, "rt", encoding="utf-8") as fh:
            return strict_loads_exact(fh.read())
    with open(path, "r", encoding="utf-8") as fh:
        return strict_loads_exact(fh.read())


def strict_load_summary_file(path):
    with open(path, "r", encoding="utf-8") as fh:
        return json.loads(
            fh.read(),
            object_pairs_hook=_reject_dup_keys,
            parse_constant=_reject_nonfinite,
            parse_float=Fraction,
        )


def sha256_file(path):
    h = hashlib.sha256()
    with open(path, "rb") as fh:
        while True:
            chunk = fh.read(65536)
            if not chunk:
                break
            h.update(chunk)
    return h.hexdigest()


# ==============================================================================
# Exact Multivariate Integer Polynomial Arithmetic over Z[x_0, ..., x_{n-1}]
# ==============================================================================
def poly_add(p, q):
    out = dict(p)
    for m, c in q.items():
        nc = out.get(m, 0) + c
        if nc == 0:
            out.pop(m, None)
        else:
            out[m] = nc
    return out


def poly_sub(p, q):
    out = dict(p)
    for m, c in q.items():
        nc = out.get(m, 0) - c
        if nc == 0:
            out.pop(m, None)
        else:
            out[m] = nc
    return out


def poly_mul(p, q):
    out = {}
    for m1, c1 in p.items():
        for m2, c2 in q.items():
            m = tuple(e1 + e2 for e1, e2 in zip(m1, m2))
            nc = out.get(m, 0) + c1 * c2
            if nc == 0:
                out.pop(m, None)
            else:
                out[m] = nc
    return out


def poly_scale(k, p):
    if k == 0:
        return {}
    return {m: k * c for m, c in p.items()}


def poly_var(idx, nvars):
    e = [0] * nvars
    e[idx] = 1
    return {tuple(e): 1}


def poly_const(c, nvars):
    if c == 0:
        return {}
    return {(0,) * nvars: c}


def cp_add(x, y):
    return (poly_add(x[0], y[0]), poly_add(x[1], y[1]))


def cp_sub(x, y):
    return (poly_sub(x[0], y[0]), poly_sub(x[1], y[1]))


def cp_mul(x, y):
    return (
        poly_sub(poly_mul(x[0], y[0]), poly_mul(x[1], y[1])),
        poly_add(poly_mul(x[0], y[1]), poly_mul(x[1], y[0])),
    )


def cp_conj(x):
    return (x[0], poly_sub({}, x[1]))


def cp_norm2(x):
    return poly_add(poly_mul(x[0], x[0]), poly_mul(x[1], x[1]))


# ==============================================================================
# Exact Arithmetic in Q(sqrt(3)), Q(sqrt(3))[i], and Z[i, sqrt(3)]
# ==============================================================================
def sign_rad(a, b, d):
    """Exact sign in {-1, 0, +1} of a + b*sqrt(d) for exact int/Fraction a, b and square-free d > 1."""
    if a == 0 and b == 0:
        return 0
    if a >= 0 and b >= 0:
        return 1
    if a <= 0 and b <= 0:
        return -1
    lhs = a * a
    rhs = d * b * b
    if a > 0:
        return 1 if lhs > rhs else (-1 if lhs < rhs else 0)
    return 1 if rhs > lhs else (-1 if rhs < lhs else 0)


def rat_sqrt_ub(q_val, denom):
    """Zero-float exact rational upper bound n/denom >= sqrt(q_val) using integer isqrt."""
    if q_val <= 0:
        return Fraction(0)
    num = q_val.numerator * denom * denom
    den = q_val.denominator
    n = math.isqrt(num // den)
    while Fraction(n, denom) ** 2 < q_val:
        n += 1
    return Fraction(n, denom)


class R3:
    """Exact element a + b*sqrt(3) in Q(sqrt(3)) (zero floats)."""
    __slots__ = ("a", "b")

    def __init__(self, a, b=0):
        self.a = a if isinstance(a, Fraction) else Fraction(a)
        self.b = b if isinstance(b, Fraction) else Fraction(b)

    def __add__(self, o):
        return R3(self.a + o.a, self.b + o.b)

    def __sub__(self, o):
        return R3(self.a - o.a, self.b - o.b)

    def __neg__(self):
        return R3(-self.a, -self.b)

    def __mul__(self, o):
        if isinstance(o, (int, Fraction)):
            return R3(self.a * o, self.b * o)
        return R3(self.a * o.a + 3 * self.b * o.b, self.a * o.b + self.b * o.a)

    def __truediv__(self, o):
        if isinstance(o, (int, Fraction)):
            return R3(self.a / o, self.b / o)
        den = o.a * o.a - 3 * o.b * o.b
        if den == 0:
            raise CertError("division by zero in Q(sqrt(3))")
        return R3((self.a * o.a - 3 * self.b * o.b) / den, (self.b * o.a - self.a * o.b) / den)

    def __eq__(self, o):
        return self.a == o.a and self.b == o.b

    def is_zero(self):
        return self.a == 0 and self.b == 0

    def sign(self):
        return sign_rad(self.a, self.b, 3)

    def __gt__(self, o):
        return (self - o).sign() > 0

    def __ge__(self, o):
        return (self - o).sign() >= 0

    def __lt__(self, o):
        return (self - o).sign() < 0

    def key(self):
        return (self.a.numerator, self.a.denominator, self.b.numerator, self.b.denominator)

    def upper_frac(self, denom=10000):
        """Exact rational upper bound >= self using sqrt(3) in [17320508/10^7, 17320509/10^7]."""
        s3_lo = Fraction(17320508, 10000000)
        s3_hi = Fraction(17320509, 10000000)
        est = self.a + self.b * (s3_hi if self.b >= 0 else s3_lo)
        n = (est.numerator * denom) // est.denominator + 1
        while R3(Fraction(n, denom)) < self:
            n += 1
        return Fraction(n, denom)


RZ = R3(0)
RO = R3(1)


class C3:
    """Exact element re + i*im in Q(sqrt(3))[i]."""
    __slots__ = ("re", "im")

    def __init__(self, re, im=RZ):
        self.re = re if isinstance(re, R3) else R3(re)
        self.im = im if isinstance(im, R3) else R3(im)

    def __add__(self, o):
        return C3(self.re + o.re, self.im + o.im)

    def __sub__(self, o):
        return C3(self.re - o.re, self.im - o.im)

    def __neg__(self):
        return C3(-self.re, -self.im)

    def __mul__(self, o):
        if isinstance(o, (int, Fraction, R3)):
            return C3(self.re * o, self.im * o)
        return C3(self.re * o.re - self.im * o.im, self.re * o.im + self.im * o.re)

    def conj(self):
        return C3(self.re, -self.im)

    def norm2(self):
        return self.re * self.re + self.im * self.im

    def is_zero(self):
        return self.re.is_zero() and self.im.is_zero()

    def __eq__(self, o):
        return self.re == o.re and self.im == o.im

    def key(self):
        return self.re.key() + self.im.key()


CZ = C3(0)
CO = C3(1)
CI = C3(RZ, RO)
W = C3(R3(Fraction(-1, 2)), R3(0, Fraction(1, 2)))
W2 = C3(R3(Fraction(-1, 2)), R3(0, Fraction(-1, 2)))
ROOTS = (CO, W, W2)
D3 = (0, 1, 2)


def mm(A, B):
    return tuple(tuple(sum((A[i][k] * B[k][j] for k in D3), CZ) for j in D3) for i in D3)


def madd(A, B):
    return tuple(tuple(A[i][j] + B[i][j] for j in D3) for i in D3)


def msub(A, B):
    return tuple(tuple(A[i][j] - B[i][j] for j in D3) for i in D3)


def mscale(s, A):
    return tuple(tuple(A[i][j] * s for j in D3) for i in D3)


def madj(A):
    return tuple(tuple(A[j][i].conj() for j in D3) for i in D3)


def mcomm(A, B):
    return msub(mm(A, B), mm(B, A))


def mtr(A):
    return A[0][0] + A[1][1] + A[2][2]


def mtr_prod(A, B):
    s = CZ
    for i in D3:
        for k in D3:
            if not A[i][k].is_zero() and not B[k][i].is_zero():
                s = s + A[i][k] * B[k][i]
    return s


def mv(A, v):
    return tuple(sum((A[i][k] * v[k] for k in D3), CZ) for i in D3)


def vdot(u, v):
    return sum((u[i].conj() * v[i] for i in D3), CZ)


def vquad(H, u, v):
    return vdot(u, mv(H, v))


def outer(v, weight):
    return tuple(tuple(v[i] * v[j].conj() * weight for j in D3) for i in D3)


def same_ray(u, v):
    return u[0] * v[1] == u[1] * v[0] and u[0] * v[2] == u[2] * v[0] and u[1] * v[2] == u[2] * v[1]


def is_herm(A):
    return all(A[i][j] == A[j][i].conj() for i in D3 for j in D3)


def is_pd_r3(M, strict=True):
    n = len(M)
    A = [list(row) for row in M]
    for i in range(n):
        for j in range(i + 1, n):
            if A[i][j] != A[j][i]:
                return False
    for k in range(n):
        piv = A[k][k]
        sg = piv.sign()
        if sg < 0:
            return False
        if sg == 0:
            if strict:
                return False
            for j in range(k + 1, n):
                if not A[k][j].is_zero():
                    return False
            continue
        inv_p = RO / piv
        for i in range(k + 1, n):
            aik = A[i][k]
            if aik.is_zero():
                continue
            fac = aik * inv_p
            for j in range(i, n):
                akj = A[k][j]
                if not akj.is_zero():
                    val = A[i][j] - fac * akj
                    A[i][j] = val
                    A[j][i] = val
    return True


def is_pd_frac(M, strict=True):
    n = len(M)
    A = [[x.a for x in row] for row in M]
    for i in range(n):
        for j in range(i + 1, n):
            if A[i][j] != A[j][i]:
                return False
    for k in range(n):
        piv = A[k][k]
        if piv < 0:
            return False
        if piv == 0:
            if strict:
                return False
            for j in range(k + 1, n):
                if A[k][j] != 0:
                    return False
            continue
        for i in range(k + 1, n):
            aik = A[i][k]
            if aik == 0:
                continue
            fac = aik / piv
            row_i = A[i]
            row_k = A[k]
            for j in range(i, n):
                akj = row_k[j]
                if akj != 0:
                    v = row_i[j] - fac * akj
                    row_i[j] = v
                    A[j][i] = v
    return True


def check_pd(M, strict=True):
    if all(x.b == 0 for row in M for x in row):
        return is_pd_frac(M, strict=strict)
    return is_pd_r3(M, strict=strict)


def nullspace_r3(C):
    m = len(C)
    n = len(C[0])
    A = [list(row) for row in C]
    piv_cols = []
    r = 0
    for c in range(n):
        piv = next((i for i in range(r, m) if not A[i][c].is_zero()), None)
        if piv is None:
            continue
        A[r], A[piv] = A[piv], A[r]
        inv = RO / A[r][c]
        A[r] = [x * inv for x in A[r]]
        for i in range(m):
            if i != r and not A[i][c].is_zero():
                f = A[i][c]
                A[i] = [A[i][j] - f * A[r][j] for j in range(n)]
        piv_cols.append(c)
        r += 1
    piv_set = set(piv_cols)
    free_cols = [c for c in range(n) if c not in piv_set]
    basis = []
    for fc in free_cols:
        v = [RZ] * n
        v[fc] = RO
        for row_idx, pc in enumerate(piv_cols):
            v[pc] = -A[row_idx][fc]
        basis.append(v)
    return basis, len(piv_cols)


def solve_overdet_r3(A, b):
    m = len(A)
    k = len(A[0])
    M = [list(A[i]) + [b[i]] for i in range(m)]
    r = 0
    for c in range(k):
        piv = next((i for i in range(r, m) if not M[i][c].is_zero()), None)
        req(piv is not None, "singular LP basis")
        M[r], M[piv] = M[piv], M[r]
        inv = RO / M[r][c]
        M[r] = [x * inv for x in M[r]]
        for i in range(m):
            if i != r and not M[i][c].is_zero():
                f = M[i][c]
                M[i] = [M[i][j] - f * M[r][j] for j in range(k + 1)]
        r += 1
    for i in range(k, m):
        req(M[i][k].is_zero(), "inconsistent LP basis")
    return [M[i][k] for i in range(k)]


# Fast exact Z[i, sqrt(3)] 4-tuple helpers for cert replay & obstruction rank checks
Q12_0 = (0, 0, 0, 0)
Q12_1 = (1, 0, 0, 0)
Q12_2 = (2, 0, 0, 0)
Q12_I = (0, 1, 0, 0)
Q12_2W = (-1, 0, 0, 1)
Q12_2W2 = (-1, 0, 0, -1)


def q12_add(x, y):
    return (x[0] + y[0], x[1] + y[1], x[2] + y[2], x[3] + y[3])


def q12_sub(x, y):
    return (x[0] - y[0], x[1] - y[1], x[2] - y[2], x[3] - y[3])


def q12_mul(x, y):
    a0, b0, c0, d0 = x
    a1, b1, c1, d1 = y
    return (
        a0 * a1 - b0 * b1 + 3 * c0 * c1 - 3 * d0 * d1,
        a0 * b1 + b0 * a1 + 3 * c0 * d1 + 3 * d0 * c1,
        a0 * c1 - b0 * d1 + c0 * a1 - d0 * b1,
        a0 * d1 + b0 * c1 + c0 * b1 + d0 * a1,
    )


def q12_conj(x):
    return (x[0], -x[1], x[2], -x[3])


def q12_is_zero(x):
    return x[0] == 0 and x[1] == 0 and x[2] == 0 and x[3] == 0


def q12_is_real(x):
    return x[1] == 0 and x[3] == 0


def q12_dot(u, v):
    s = Q12_0
    for uk, vk in zip(u, v):
        s = q12_add(s, q12_mul(q12_conj(uk), vk))
    return s


def q12_cross(u, v):
    c0 = q12_sub(q12_mul(u[1], v[2]), q12_mul(u[2], v[1]))
    c1 = q12_sub(q12_mul(u[2], v[0]), q12_mul(u[0], v[2]))
    c2 = q12_sub(q12_mul(u[0], v[1]), q12_mul(u[1], v[0]))
    return (q12_conj(c0), q12_conj(c1), q12_conj(c2))


def q12_parallel(u, v):
    cr = q12_cross(u, v)
    return q12_is_zero(cr[0]) and q12_is_zero(cr[1]) and q12_is_zero(cr[2])


def q12_mat_mul(A, B):
    m = len(A)
    k = len(B)
    n = len(B[0])
    out = []
    for i in range(m):
        row = []
        for j in range(n):
            s = Q12_0
            for t in range(k):
                s = q12_add(s, q12_mul(A[i][t], B[t][j]))
            row.append(s)
        out.append(row)
    return out


def q12_mat_dag(A):
    return [[q12_conj(A[i][j]) for i in range(len(A))] for j in range(len(A[0]))]


def q12_det2(M):
    return q12_sub(q12_mul(M[0][0], M[1][1]), q12_mul(M[0][1], M[1][0]))


def q12_det3(M):
    t0 = q12_mul(M[0][0], q12_sub(q12_mul(M[1][1], M[2][2]), q12_mul(M[1][2], M[2][1])))
    t1 = q12_mul(M[0][1], q12_sub(q12_mul(M[1][0], M[2][2]), q12_mul(M[1][2], M[2][0])))
    t2 = q12_mul(M[0][2], q12_sub(q12_mul(M[1][0], M[2][1]), q12_mul(M[1][1], M[2][0])))
    return q12_add(q12_sub(t0, t1), t2)


def q12_is_pd_2x2(M):
    if not (q12_is_real(M[0][0]) and q12_is_real(M[1][1]) and M[0][1] == q12_conj(M[1][0])):
        return False
    if sign_rad(M[0][0][0], M[0][0][2], 3) <= 0:
        return False
    d = q12_det2(M)
    return q12_is_real(d) and sign_rad(d[0], d[2], 3) > 0


def q12_is_pd_3x3(M):
    for i in range(3):
        if not q12_is_real(M[i][i]):
            return False
        for j in range(i + 1, 3):
            if M[i][j] != q12_conj(M[j][i]):
                return False
    if sign_rad(M[0][0][0], M[0][0][2], 3) <= 0:
        return False
    d2 = q12_det2([[M[0][0], M[0][1]], [M[1][0], M[1][1]]])
    if not (q12_is_real(d2) and sign_rad(d2[0], d2[2], 3) > 0):
        return False
    d3 = q12_det3(M)
    return q12_is_real(d3) and sign_rad(d3[0], d3[2], 3) > 0


def q12_herm_from_9int(h, label):
    req(type(h) is list and len(h) == 9, f"{label}: expected 9-int Hermitian")
    v = [req_int(x, f"{label}[{i}]") for i, x in enumerate(h)]
    h00 = (v[0], 0, 0, 0)
    h11 = (v[1], 0, 0, 0)
    h22 = (v[2], 0, 0, 0)
    h01 = (v[3], v[4], 0, 0)
    h02 = (v[5], v[6], 0, 0)
    h12 = (v[7], v[8], 0, 0)
    return [
        [h00, h01, h02],
        [q12_conj(h01), h11, h12],
        [q12_conj(h02), q12_conj(h12), h22],
    ]


# ==============================================================================
# [1/7] Theorem M1: Universal Hadamard-Pullback Duality & Haagerup Uniqueness
# ==============================================================================
def verify_theorem_m1_pullback():
    """Exact multivariate integer polynomial proof of Theorem M1:
    1) For arbitrary 3x3 Hermitian H_tilde (9 real vars), arbitrary column u=(a,b,c) (6 real vars),
       arbitrary z=(z0,z1,z2) (6 real vars), and arbitrary diagonal D=diag(1, al, be) (4 real vars):
       - z^dag (H_tilde o u u^dag) z == w^dag H_tilde w identically for w = (a^* z0, b^* z1, c^* z2)
       - e_p^dag w == u_p^* (e_p^dag z) identically (p=0,1,2)
       - (D*1)^dag w == (D*u)^dag z identically!
    2) Exact unitarity diagonalization: summing H_tilde o (u_k u_k^dag) over k=0,1,2 equals
       diag(h00, h11, h22) whenever sum_k u_k u_k^dag == I_3!
    3) Exact 3x3 Haagerup uniqueness over Z[x1, y1, x2, y2].
    """
    NV = 25
    h00, h11, h22, r01, i01, r02, i02, r12, i12 = [poly_var(k, NV) for k in range(9)]
    ar, ai, br, bi, cr, ci = [poly_var(k, NV) for k in range(9, 15)]
    z0r, z0i, z1r, z1i, z2r, z2i = [poly_var(k, NV) for k in range(15, 21)]
    alr, ali, ber, bei = [poly_var(k, NV) for k in range(21, 25)]
    P0 = {}
    P1 = poly_const(1, NV)

    H = [
        [(h00, P0), (r01, i01), (r02, i02)],
        [(r01, poly_sub(P0, i01)), (h11, P0), (r12, i12)],
        [(r02, poly_sub(P0, i02)), (r12, poly_sub(P0, i12)), (h22, P0)],
    ]
    u = [(ar, ai), (br, bi), (cr, ci)]
    z = [(z0r, z0i), (z1r, z1i), (z2r, z2i)]
    w = [cp_mul(cp_conj(u[p]), z[p]) for p in range(3)]

    # Compute LHS = z^dag (H o u u^dag) z and RHS = w^dag H w
    lhs = (P0, P0)
    rhs = (P0, P0)
    for r in range(3):
        for c in range(3):
            h_pb = cp_mul(H[r][c], cp_mul(u[r], cp_conj(u[c])))
            lhs = cp_add(lhs, cp_mul(cp_conj(z[r]), cp_mul(h_pb, z[c])))
            rhs = cp_add(rhs, cp_mul(cp_conj(w[r]), cp_mul(H[r][c], w[c])))
    req(lhs[0] == rhs[0] and lhs[1] == rhs[1], "M1 failed: pullback quadratic form mismatch")
    req(lhs[1] == P0, "M1 failed: Hermitian quadratic form has nonzero imaginary part")

    # Orthogonality pullbacks: e_p^dag w == u_p^* (e_p^dag z) and (D*1)^dag w == (D*u)^dag z
    for p in range(3):
        req(w[p] == cp_mul(cp_conj(u[p]), z[p]), f"M1 failed: e_{p}^perp pullback mismatch")
    d_ph = [(P1, P0), (alr, ali), (ber, bei)]
    dot_d1_w = (P0, P0)
    dot_du_z = (P0, P0)
    for r in range(3):
        dot_d1_w = cp_add(dot_d1_w, cp_mul(cp_conj(d_ph[r]), w[r]))
        dot_du_z = cp_add(dot_du_z, cp_mul(cp_conj(cp_mul(d_ph[r], u[r])), z[r]))
    req(dot_d1_w == dot_du_z, "M1 failed: (D*1)^dag w != (D*u)^dag z")

    # Exact 3x3 Haagerup uniqueness over Z[x1, y1, x2, y2]:
    # 1 + x1 + x2 = 0, y1 + y2 = 0, x1^2+y1^2-1 = 0, x2^2+y2^2-1 = 0 => 2x1+1 = 0, 4y1^2-3 = 0
    NH = 4
    x1, y1, x2, y2 = [poly_var(k, NH) for k in range(4)]
    H1 = poly_const(1, NH)
    g1 = poly_add(H1, poly_add(x1, x2))
    g2 = poly_add(y1, y2)
    g3 = poly_sub(poly_add(poly_mul(x1, x1), poly_mul(y1, y1)), H1)
    g4 = poly_sub(poly_add(poly_mul(x2, x2), poly_mul(y2, y2)), H1)
    id1 = poly_add(
        poly_sub(poly_mul(poly_sub(poly_add(H1, x1), x2), g1), poly_mul(poly_sub(y2, y1), g2)),
        poly_sub(g4, g3),
    )
    target1 = poly_add(poly_scale(2, x1), H1)
    req(id1 == target1, "Haagerup identity 1 failed")
    id2 = poly_sub(poly_scale(4, g3), poly_mul(poly_sub(poly_scale(2, x1), H1), target1))
    target2 = poly_sub(poly_scale(4, poly_mul(y1, y1)), poly_const(3, NH))
    req(id2 == target2, "Haagerup identity 2 failed")


# ==============================================================================
# [2/7] Theorem M2: Four Explicit Two-Axis Dual Families & Closed-Form 4D Regions
# ==============================================================================
def verify_theorem_m2_explicit_duals(box30_A=Fraction(3, 10), box30_K=Fraction(9, 10),
                                     hex36_A=Fraction(3, 10), hex36_K=Fraction(101, 100),
                                     hex45_A=Fraction(9, 20), hex45_K=Fraction(19, 20),
                                     r1_cos_rho=Fraction(9, 10),
                                     check_m2c_sign=1,
                                     m2b_use_wrong_r=False):
    """Exact multivariate integer polynomial verification of M2a-M2e + exact 4D closed-form regions."""
    # --- (M2a) Two-axis lower-bound arc dual H^(0)_01(c, phi) & H^(1)_01(c, phi) ---
    # Variables (0..6): c, cp (cos phi), sp (sin phi), ca (cos arg al), sa (sin arg al), cb, sb
    NV = 7
    c, cp, sp, ca, sa, cb, sb = [poly_var(k, NV) for k in range(NV)]
    P0 = {}
    P1 = poly_const(1, NV)
    al = (ca, sa)
    be = (cb, sb)
    epm = (cp, poly_sub(P0, sp))  # e^{-i phi}
    circ_p = poly_sub(poly_add(poly_mul(cp, cp), poly_mul(sp, sp)), P1)
    circ_a = poly_sub(poly_add(poly_mul(ca, ca), poly_mul(sa, sa)), P1)
    circ_b = poly_sub(poly_add(poly_mul(cb, cb), poly_mul(sb, sb)), P1)
    # cos(arg al - phi) = ca*cp + sa*sp
    c_psi = poly_add(poly_mul(ca, cp), poly_mul(sa, sp))

    # M(al, be) = [[-c^2 + 2*c*c_psi, -be^* (c^2*al - c*e^{i phi})], [c.c., 1 - c^2]]
    m00 = poly_sub(poly_scale(2, poly_mul(c, c_psi)), poly_mul(c, c))
    m11 = poly_sub(P1, poly_mul(c, c))
    m01 = cp_mul(
        cp_conj(be),
        cp_sub(
            cp_mul((c, P0), cp_conj(epm)),
            cp_mul((poly_mul(c, c), P0), al),
        ),
    )
    det_m = poly_sub(poly_mul(m00, m11), cp_norm2(m01))
    # Verify det_m - 2*c*(c_psi - c) lies in ideal <circ_p, circ_a, circ_b>!
    # Specifically compute explicit quotient modulo circ_b, circ_a, circ_p:
    # |m01|^2 = (cb^2+sb^2) * (c^4*(ca^2+sa^2) + c^2*(cp^2+sp^2) - 2*c^3*c_psi)
    n_inner = poly_sub(
        poly_add(
            poly_mul(poly_mul(c, c), poly_mul(poly_mul(c, c), poly_add(poly_mul(ca, ca), poly_mul(sa, sa)))),
            poly_mul(poly_mul(c, c), poly_add(poly_mul(cp, cp), poly_mul(sp, sp))),
        ),
        poly_scale(2, poly_mul(poly_mul(c, poly_mul(c, c)), c_psi)),
    )
    req(cp_norm2(m01) == poly_mul(poly_add(poly_mul(cb, cb), poly_mul(sb, sb)), n_inner),
        "M2a failed: |m01|^2 factorization")
    c4 = poly_mul(poly_mul(c, c), poly_mul(c, c))
    c2 = poly_mul(c, c)
    ideal_rhs = poly_sub(
        poly_sub(
            poly_sub(poly_scale(2, poly_mul(c, poly_sub(c_psi, c))), poly_mul(n_inner, circ_b)),
            poly_mul(c4, circ_a),
        ),
        poly_mul(c2, circ_p),
    )
    req(det_m == ideal_rhs, "M2a failed: det M(al, be) != 2*c*(c_psi - c) mod unit circles")
    # Also verify exact algebraic rewrite m00 == c^2 + 2*c*(c_psi - c)
    req(m00 == poly_add(c2, poly_scale(2, poly_mul(c, poly_sub(c_psi, c)))), "M2a failed: m00 identity")

    # --- (M2b) Two-axis upper-bound arc dual H^(2)_01 = [[1, r e^{-i phi}, 0], [r e^{i phi}, 1, 0], [0, 0, -s]] ---
    # Variables (0..7): r, s, cp, sp, ca, sa, cb, sb
    NV2 = 8
    rv, sv, cp2, sp2, ca2, sa2, cb2, sb2 = [poly_var(k, NV2) for k in range(NV2)]
    Q0 = {}
    Q1 = poly_const(1, NV2)
    c_psi2 = poly_add(poly_mul(ca2, cp2), poly_mul(sa2, sp2))
    circ_p2 = poly_sub(poly_add(poly_mul(cp2, cp2), poly_mul(sp2, sp2)), Q1)
    circ_a2 = poly_sub(poly_add(poly_mul(ca2, ca2), poly_mul(sa2, sa2)), Q1)
    # On (D*1)^perp: z2 = -be*(z0 + al^* z1) => |z2|^2 = |be|^2 |z0 + al^* z1|^2 (indep of be!)
    # M2 = [[1-s, r e^{-i phi} - s al^*], [c.c., 1-s]]
    off = cp_sub(cp_mul((rv, Q0), (cp2, poly_sub(Q0, sp2))), cp_mul((sv, Q0), (ca2, poly_sub(Q0, sa2))))
    det2 = poly_sub(poly_mul(poly_sub(Q1, sv), poly_sub(Q1, sv)), cp_norm2(off))
    # Exact identity: det2 == (1 - r^2 - 2*s*(1 - r*c_psi2)) - r^2*circ_p2 - s^2*circ_a2!
    target2 = poly_sub(
        poly_sub(
            poly_sub(poly_sub(Q1, poly_mul(rv, rv)), poly_scale(2, poly_mul(sv, poly_sub(Q1, poly_mul(rv, c_psi2))))),
            poly_mul(poly_mul(rv, rv), circ_p2),
        ),
        poly_mul(poly_mul(sv, sv), circ_a2),
    )
    req(det2 == target2, "M2b failed: upper-bound dual det identity")

    # Exact cleared-denominator substitution of r = c/(1+u) = tan(pi/4 - Delta/4) and s = 1/(1+u),
    # where c = cos(Delta/2) >= 0, u = sin(Delta/2) >= 0, c^2 + u^2 = 1!
    # Variables (0..2): c_m, u_m, c_psi_m
    NV2s = 3
    cm, um, cpm = [poly_var(k, NV2s) for k in range(NV2s)]
    U1 = poly_const(1, NV2s)
    den_m = poly_add(U1, um)  # 1 + u
    den2 = poly_mul(den_m, den_m)  # (1 + u)^2
    circ_cu = poly_sub(poly_add(poly_mul(cm, cm), poly_mul(um, um)), U1)  # c^2 + u^2 - 1
    # r_num = c (true: r = c/(1+u)) vs wrong r_num = u (for NC43)
    r_num = um if m2b_use_wrong_r else cm
    s_num = U1
    # 1) e_2^perp PSD: (1+u)^2 * (1 - r^2) == 2*u*(1+u) - (c^2 + u^2 - 1) >= 0
    e2_psd = poly_sub(den2, poly_mul(r_num, r_num))
    e2_want = poly_sub(poly_scale(2, poly_mul(um, den_m)), circ_cu)
    req(e2_psd == e2_want, "M2b cleared-denominator e_2^perp PSD identity failed")
    # 2) Diagonal on (D*1)^perp: (1+u)*(1 - s) == u >= 0
    req(poly_sub(den_m, s_num) == um, "M2b cleared-denominator 1 - s == u/(1+u) failed")
    # 3) Determinant on (D*1)^perp: (1+u)^2 * ((1 - r^2) - 2*s*(1 - r*c_psi))
    #    == (1+u)^2 - r_num^2 - 2*s_num*(1+u) + 2*s_num*r_num*c_psi == 2*c*(c_psi - c) + (c^2 + u^2 - 1) >= 0!
    det2_clr = poly_add(
        poly_sub(e2_psd, poly_scale(2, poly_mul(s_num, den_m))),
        poly_scale(2, poly_mul(poly_mul(s_num, r_num), cpm)),
    )
    det2_want = poly_add(poly_scale(2, poly_mul(cm, poly_sub(cpm, cm))), circ_cu)
    req(det2_clr == det2_want, "M2b cleared-denominator det identity failed")

    # --- (M2c) 1-axis open-semicircle killer dual H^(2)_semi ---
    # On (D_{1,be}*1)^perp: z0 + z1 = -be^* z2 => z^dag H^(2)_semi z = (2*Re(e^{-i phi}*be) - 2*c)*|z2|^2
    # Variables (0..8): z0r, z0i, z1r, z1i, z2r, z2i, c02, cb, sb (WLOG phi=0 by rotating be -> be*e^{-i phi}!)
    NV3 = 9
    z0r, z0i, z1r, z1i, z2r, z2i, c02, cb3, sb3 = [poly_var(k, NV3) for k in range(NV3)]
    S0 = {}
    z0s, z1s, z2s = (z0r, z0i), (z1r, z1i), (z2r, z2i)
    s_sum = cp_add(z0s, z1s)
    # Q_semi = -2*Re((z0+z1)^* z2) - 2*c02*|z2|^2 (multiplied by check_m2c_sign for NC testing)
    cross_s = cp_mul(cp_conj(s_sum), z2s)
    q_semi = poly_sub(
        poly_scale(-2 * check_m2c_sign, cross_s[0]),
        poly_scale(2, poly_mul(c02, cp_norm2(z2s))),
    )
    # On z2=0: q_semi == 0 identically!
    q_semi_e2 = {m: cf for m, cf in q_semi.items() if m[4] == 0 and m[5] == 0}
    req(q_semi_e2 == S0, "M2c failed: nonzero on e_2^perp")
    # On (D_{1,be}*1)^perp: R + i I = z0 + z1 + be^* z2 = 0 => s_sum = (R+iI) - be^* z2
    be_conj_z2 = cp_mul((cb3, poly_sub(S0, sb3)), z2s)
    R3p, I3p = cp_add(s_sum, be_conj_z2)
    # Check q_semi - 2*(cb3 - c02)*|z2|^2 == -2*Re((R+iI)^* z2) = -2*(R*z2r + I*z2i)!
    ideal_s = poly_scale(-2, poly_add(poly_mul(R3p, z2r), poly_mul(I3p, z2i)))
    lhs_s = poly_sub(q_semi, poly_scale(2, poly_mul(poly_sub(cb3, c02), cp_norm2(z2s))))
    req(lhs_s == ideal_s, "M2c failed: open-semicircle ideal identity")

    # --- (M2d) Two-axis linear-in-kappa killer dual H^(2)(A, phi02, phi12, kappa) ---
    # Variables (0..5): A, K, c0 (cos t0), s0 (sin t0), c1 (cos t1), s1 (sin t1)
    NV4 = 6
    Av, Kv, c0, s0, c1, s1 = [poly_var(k, NV4) for k in range(NV4)]
    T1 = poly_const(1, NV4)
    circ0 = poly_sub(poly_add(poly_mul(c0, c0), poly_mul(s0, s0)), T1)
    circ1 = poly_sub(poly_add(poly_mul(c1, c1), poly_mul(s1, s1)), T1)
    a0 = poly_sub(poly_add(Av, poly_scale(2, c0)), Kv)
    a1 = poly_sub(poly_add(Av, poly_scale(2, c1)), Kv)
    # u = e^{i t0} + e^{-i t1} - K = (c0 + c1 - K) + i*(s0 - s1)
    ur = poly_sub(poly_add(c0, c1), Kv)
    ui = poly_sub(s0, s1)
    det_k = poly_sub(poly_mul(a0, a1), poly_add(poly_mul(ur, ur), poly_mul(ui, ui)))
    # Target: A^2 + 2*A*(c0 + c1 - K) - 2*(1 - (c0*c1 + s0*s1)) - circ0 - circ1
    cos_diff = poly_add(poly_mul(c0, c1), poly_mul(s0, s1))
    target_k = poly_sub(
        poly_sub(
            poly_sub(
                poly_add(poly_mul(Av, Av), poly_scale(2, poly_mul(Av, poly_sub(poly_add(c0, c1), Kv)))),
                poly_scale(2, poly_sub(T1, cos_diff)),
            ),
            circ0,
        ),
        circ1,
    )
    req(det_k == target_k, "M2d failed: linear-in-kappa determinant identity")

    # Exact closed-form 4D global regions via M2d:
    # Region 1: All-State 4D Box |a_r|, |b_r| <= pi/6 (30 deg, arc <= 60 deg) over Q(sqrt(3))!
    # Bounds: cos t0 >= sqrt(3)/2, cos t1 >= 1/2, 2*(1-cos a) <= 2 - sqrt(3), c01^2 = 3/4
    req(box30_A > 0, "M2d box30: A must be > 0")
    req(sign_rad(box30_A - box30_K, Fraction(1), 3) > 0, "M2d box30: m00 not > 0")
    req(box30_A + 1 - box30_K > 0, "M2d box30: m11 not > 0")
    d30_a = box30_A * box30_A + box30_A - 2 * box30_A * box30_K - 2
    d30_b = box30_A + 1
    req(sign_rad(d30_a, d30_b, 3) > 0, "M2d box30: det not > 0")
    req(Fraction(3, 4) * box30_K - 2 * box30_A > 0, "M2d box30: all-state c01^2*K - 2A not > 0")

    # Region 2: All-State 4D Projective Hexagon |a_r|,|b_r|,|b_r-a_r| <= arccos(4/5) (36.87 deg, PURE Q!)
    req(hex36_A > 0, "M2d hex36: A must be > 0")
    req(hex36_A + Fraction(8, 5) - hex36_K > 0, "M2d hex36: diag not > 0")
    det36 = hex36_A * hex36_A + 2 * hex36_A * (Fraction(8, 5) - hex36_K) - Fraction(2, 5)
    req(det36 > 0, "M2d hex36: det not > 0")
    req(Fraction(16, 25) * hex36_K - 2 * hex36_A > 0, "M2d hex36: all-state c01^2*K - 2A not > 0")

    # Region 3: I_3/3-Dead 4D Projective Hexagon |a_r|,|b_r|,|b_r-a_r| <= pi/4 (45 deg, PURE Q(sqrt(2))!)
    req(hex45_A > 0, "M2d hex45: A must be > 0")
    req(sign_rad(hex45_A - hex45_K, Fraction(1), 2) > 0, "M2d hex45: diag not > 0")
    d45_a = hex45_A * hex45_A - 2 * hex45_A * hex45_K - 2
    d45_b = 2 * hex45_A + 1
    req(sign_rad(d45_a, d45_b, 2) > 0, "M2d hex45: det not > 0")
    req(2 * hex45_A - hex45_K < 0, "M2d hex45: trace 2A - K not < 0")

    # --- (M2e) Rank-1-Negative Pullback & Independent Pure-Q Box |a_r|, |b_r| <= arccos(9/10) ---
    # Exact Bessel identity: for unit v, w with v^dag w = 0 and unit z:
    # |v^dag z|^2 + |w^dag z|^2 <= 1 => v^dag ((1 - mu) I - z z^dag) v >= |w^dag z|^2 - mu!
    # Check doubly-stochastic Pythagorean triple (23, 10, 27): 23^2 + 2*10^2 = 729 = 27^2!
    pa, pb, pc = 23, 10, 27
    req(pa * pa + 2 * pb * pb == pc * pc, "M2e Pythagorean norm mismatch")
    cos_2rho = 2 * r1_cos_rho * r1_cos_rho - 1
    s_diag = Fraction(pa * pa, pc * pc)
    ov0_lb = (Fraction(pa) + 2 * pb * r1_cos_rho) ** 2 / (3 * pc * pc)
    ov1_lb = (Fraction(pa) + pb * (r1_cos_rho + cos_2rho)) ** 2 / (3 * pc * pc)
    mu0 = min(s_diag, ov0_lb)
    mu1 = min(s_diag, ov1_lb)
    req(mu0 + 2 * mu1 > 2, "M2e rank-1 box: mu0 + 2*mu1 not > 2")
    return {
        "box30_margin": Fraction(3, 4) * box30_K - 2 * box30_A,
        "hex36_det": det36,
        "hex36_margin": Fraction(16, 25) * hex36_K - 2 * hex36_A,
        "hex45_tr": 2 * hex45_A - hex45_K,
        "r1_sum_mu": mu0 + 2 * mu1,
    }


# ==============================================================================
# [3/7] Theorem M3: Complete Exact 2D 1-Axis U = F_3 Cert + Hesse 4x12 Control
# ==============================================================================
def machin_pi_bounds():
    """Exact Fraction bounds pi_lo < pi < pi_hi to < 10^{-18} via Machin's formula:
    pi/4 = 4*atan(1/5) - atan(1/239) using alternating Taylor remainder."""
    def atan_bounds(inv_x, n_pairs):
        # Sum_{k=0}^{2*n_pairs-1} (-1)^k / ((2k+1) * inv_x^(2k+1)) < atan(1/inv_x) < + next term
        lo = Fraction(0)
        p = Fraction(1, inv_x)
        inv2 = Fraction(1, inv_x * inv_x)
        for k in range(2 * n_pairs):
            term = p / (2 * k + 1)
            lo = lo + term if (k % 2 == 0) else lo - term
            p *= inv2
        hi = lo + p / (4 * n_pairs + 1)
        return lo, hi

    a5_lo, a5_hi = atan_bounds(5, 14)
    a239_lo, a239_hi = atan_bounds(239, 5)
    pi_lo_raw = 4 * (4 * a5_lo - a239_hi)
    pi_hi_raw = 4 * (4 * a5_hi - a239_lo)
    # Round outward to compact 10^18 denominators (still strictly pi_lo < pi < pi_hi!)
    D18 = 10**18
    pi_lo = Fraction((pi_lo_raw.numerator * D18) // pi_lo_raw.denominator, D18)
    pi_hi = Fraction((pi_hi_raw.numerator * D18 + pi_hi_raw.denominator - 1) // pi_hi_raw.denominator, D18)
    req(pi_lo <= pi_lo_raw and pi_hi >= pi_hi_raw, "Machin rounding monotonicity")
    req(pi_lo > Fraction(31415926535897932, 10**16), "Machin pi_lo sanity")
    req(pi_hi < Fraction(31415926535897933, 10**16), "Machin pi_hi sanity")
    return pi_lo, pi_hi


def exact_cos_sin_turn(u_frac, pi_lo, pi_hi):
    """Exact rational approximation (c, s) to (cos(2*pi*u), sin(2*pi*u)) with certified error <= eps!
    Reduces u mod 1 to octant [0, 1/8], uses degree-18 Taylor on t in [0, pi/4], rounds to
    compact 10^12 denominators, and returns (c, s, eps_bound) where |(c+i s) - e^{i 2 pi u}| <= eps."""
    q = u_frac - math.floor(u_frac)
    quad = int(q * 4)
    rem = q - Fraction(quad, 4)
    swap = False
    if rem > Fraction(1, 8):
        rem = Fraction(1, 4) - rem
        swap = True
    t_mid = (pi_lo + pi_hi) * rem
    t_err = (pi_hi - pi_lo) * rem
    req(t_mid < 1, "reduced octant angle must be < 1")
    # Compact 10^15 denominator for t_mid before polynomial evaluation to keep integers tiny!
    D15 = 10**15
    t_q = Fraction((t_mid.numerator * D15) // t_mid.denominator, D15)
    t_err_tot = t_err + abs(t_mid - t_q)
    t2 = t_q * t_q
    c_val = Fraction(1)
    term = Fraction(1)
    for k in range(1, 10):
        term = -term * t2 / ((2 * k - 1) * (2 * k))
        c_val += term
    s_val = t_q
    term = t_q
    for k in range(1, 10):
        term = -term * t2 / ((2 * k) * (2 * k + 1))
        s_val += term
    # Round c_val, s_val to compact 10^11 denominators and account rigorously for rounding error!
    D11 = 10**11
    c_q = Fraction((c_val.numerator * D11) // c_val.denominator, D11)
    s_q = Fraction((s_val.numerator * D11) // s_val.denominator, D11)
    eps = t_err_tot + Fraction(2, 10**16) + abs(c_val - c_q) + abs(s_val - s_q)
    if swap:
        c_q, s_q = s_q, c_q
    if quad == 0:
        return c_q, s_q, eps
    if quad == 1:
        return -s_q, c_q, eps
    if quad == 2:
        return -c_q, -s_q, eps
    return s_q, -c_q, eps


def verify_1axis_f3_2d_cert(cert, r_hesse_bound=Fraction(7, 100)):
    """Exact zero-float replay of the 2D 1-axis F_3 surviving-triangle certificate."""
    req_keys(cert, {"schema", "root_box", "hesse_r2_num", "hesse_r2_den", "tree"}, "cert_1axis_f3_2d")
    req(cert["schema"] == "pc1816_r11_1axis_f3_2d_v1", "cert_1axis_f3_2d: bad schema")
    rb = cert["root_box"]
    req(type(rb) is list and len(rb) == 2, "cert_1axis_f3_2d: bad root_box")
    for ax in range(2):
        req(type(rb[ax]) is list and len(rb[ax]) == 3, "cert_1axis_f3_2d: bad root_box axis")
        req([req_int(x, f"root_box[{ax}]") for x in rb[ax]] == [0, 1, 2], "cert_1axis_f3_2d: root_box must be [0,1/2]^2")
    r_num = req_int(cert["hesse_r2_num"], "hesse_r2_num")
    r_den = req_int(cert["hesse_r2_den"], "hesse_r2_den")
    req(r_den > 0 and Fraction(r_num, r_den) <= r_hesse_bound, "cert_1axis_f3_2d: hesse_r2 exceeds certified ball")
    r_ball = Fraction(r_num, r_den)

    pi_lo, pi_hi = machin_pi_bounds()
    two_pi_hi = 2 * pi_hi

    # Exact F_3 columns over C3 (unnormalized, norm^2 = 3): f_k = (1, w^k, w^{2k})
    F3_cols = [
        (CO, ROOTS[k], ROOTS[(2 * k) % 3]) for k in range(3)
    ]
    I3_cols = [(CO, CZ, CZ), (CZ, CO, CZ), (CZ, CZ, CO)]

    cs_cache = {}
    def get_cs(u_frac):
        val = cs_cache.get(u_frac)
        if val is None:
            val = exact_cos_sin_turn(u_frac, pi_lo, pi_hi)
            cs_cache[u_frac] = val
        return val

    def check_2x2_pd_c3(H_c3, u_vec, v_vec):
        m00 = vquad(H_c3, u_vec, u_vec)
        m11 = vquad(H_c3, v_vec, v_vec)
        m01 = vquad(H_c3, u_vec, v_vec)
        if not (m00.im.is_zero() and m11.im.is_zero()):
            return False
        if m00.re.sign() <= 0 or m11.re.sign() <= 0:
            return False
        det = m00.re * m11.re - m01.norm2()
        return det.sign() > 0

    stats = {"S": 0, "X": 0, "H": 0, "D": 0, "duals": 0, "vol": Fraction(0), "hesse_in_H": False}

    def walk(node, g1_lo, g1_hi, g2_lo, g2_hi):
        req(type(node) is list and len(node) >= 1, "cert_1axis_f3_2d: invalid tree node")
        tag = node[0]
        if tag == "S":
            req(len(node) == 4, "cert_1axis_f3_2d: split node len != 4")
            axis = req_int(node[1], "split axis")
            req(axis in (0, 1), "cert_1axis_f3_2d: bad split axis")
            stats["S"] += 1
            if axis == 0:
                mid = (g1_lo + g1_hi) * Fraction(1, 2)
                walk(node[2], g1_lo, mid, g2_lo, g2_hi)
                walk(node[3], mid, g1_hi, g2_lo, g2_hi)
            else:
                mid = (g2_lo + g2_hi) * Fraction(1, 2)
                walk(node[2], g1_lo, g1_hi, g2_lo, mid)
                walk(node[3], g1_lo, g1_hi, mid, g2_hi)
            return

        area = (g1_hi - g1_lo) * (g2_hi - g2_lo)
        stats["vol"] += area
        if tag == "X":
            req(len(node) == 1, "cert_1axis_f3_2d: X leaf len != 1")
            # Closed box strictly misses T_0 = {g1 <= g2, g1 + 2*g2 <= 1, g1 + g2 >= 1/2}
            misses = (g2_hi < g1_lo) or (g1_lo + 2 * g2_lo > 1) or (g1_hi + g2_hi < Fraction(1, 2))
            req(misses, "cert_1axis_f3_2d: invalid X leaf overlaps T_0")
            stats["X"] += 1
            return

        if tag == "H":
            req(len(node) == 1, "cert_1axis_f3_2d: H leaf len != 1")
            # Check all 4 corners lie inside exact 2D Hesse ball ||(2pi(g1-1/3), 2pi(g1+g2-2/3))||_2 <= r_ball
            r_sq_lim = r_ball * r_ball
            for cg1 in (g1_lo, g1_hi):
                for cg2 in (g2_lo, g2_hi):
                    du1 = cg1 - Fraction(1, 3)
                    du2 = cg1 + cg2 - Fraction(2, 3)
                    req((two_pi_hi * two_pi_hi) * (du1 * du1 + du2 * du2) <= r_sq_lim,
                        "cert_1axis_f3_2d: H leaf corner outside certified Hesse ball")
            if g1_lo <= Fraction(1, 3) <= g1_hi and g2_lo <= Fraction(1, 3) <= g2_hi:
                stats["hesse_in_H"] = True
            stats["H"] += 1
            return

        if tag == "D":
            req(len(node) == 2 and type(node[1]) is list and len(node[1]) >= 1, "cert_1axis_f3_2d: bad D leaf")
            u1_mid = (g1_lo + g1_hi) * Fraction(1, 2)
            u2_mid = (g1_lo + g1_hi + g2_lo + g2_hi) * Fraction(1, 2)
            db1 = pi_hi * (g1_hi - g1_lo)
            db2 = pi_hi * ((g1_hi - g1_lo) + (g2_hi - g2_lo))
            c1, s1, eps1 = get_cs(u1_mid)
            c2, s2, eps2 = get_cs(u2_mid)
            z1_mid = C3(c1, s1)
            z2_mid = C3(c2, s2)
            z1_n2_err = abs(1 - (c1 * c1 + s1 * s1))
            z2_n2_err = abs(1 - (c2 * c2 + s2 * s2))

            diag_sum = [0, 0, 0]
            for idx, entry in enumerate(node[1]):
                req(type(entry) is list and len(entry) == 2, f"D entry {idx} malformed")
                w_raw, h_raw = entry
                req(type(w_raw) is list and len(w_raw) == 4, f"D entry {idx} bad word")
                w = [req_int(x, f"D[{idx}].w") for x in w_raw]
                req(all(0 <= x <= 2 for x in w) and w[1] == 0, f"D entry {idx} word out of range")
                req(type(h_raw) is list and len(h_raw) == 9, f"D entry {idx} bad h")
                h = [req_int(x, f"D[{idx}].h") for x in h_raw]
                diag_sum[0] += h[0]
                diag_sum[1] += h[1]
                diag_sum[2] += h[2]

                # Build exact C3 Hermitian H
                H = (
                    (C3(h[0]), C3(h[3], h[4]), C3(h[5], h[6])),
                    (C3(h[3], -h[4]), C3(h[1]), C3(h[7], h[8])),
                    (C3(h[5], -h[6]), C3(h[7], -h[8]), C3(h[2])),
                )
                # x=0: e_{w[0]}^perp
                req(check_2x2_pd_c3(H, I3_cols[(w[0] + 1) % 3], I3_cols[(w[0] + 2) % 3]),
                    f"D entry {idx} failed x=0 PD")
                # x=1: f_0^perp
                req(check_2x2_pd_c3(H, F3_cols[1], F3_cols[2]), f"D entry {idx} failed x=1 PD")

                # Exact spectral-norm Lipschitz shift for x=2 (phase b1) and x=3 (phase b2):
                # ||E||_op <= |1 - |z_mid|^2|*|h22| + (db + eps)*sqrt(|h02|^2 + |h12|^2)
                v2_sq = Fraction(h[5] * h[5] + h[6] * h[6] + h[7] * h[7] + h[8] * h[8])
                for bx, z_mid, db, eps, n2_err in (
                    (2, z1_mid, db1, eps1, z1_n2_err),
                    (3, z2_mid, db2, eps2, z2_n2_err),
                ):
                    t_off = rat_sqrt_ub((db + eps) * (db + eps) * v2_sq, 10000)
                    t_shift = n2_err * abs(h[2]) + t_off
                    # Form H_rot = D(z_mid)^dag H D(z_mid) - t_shift * I_3
                    # Note D(z_mid) = diag(1, 1, z_mid), so D^dag H D multiplies col 2 by z_mid, row 2 by z_mid^*
                    z_c = z_mid.conj()
                    z_n2 = z_mid.norm2()
                    H_rot = (
                        (C3(R3(h[0] - t_shift)), H[0][1], H[0][2] * z_mid),
                        (H[1][0], C3(R3(h[1] - t_shift)), H[1][2] * z_mid),
                        (H[2][0] * z_c, H[2][1] * z_c, C3(z_n2 * h[2] - R3(t_shift))),
                    )
                    req(check_2x2_pd_c3(H_rot, F3_cols[(w[bx] + 1) % 3], F3_cols[(w[bx] + 2) % 3]),
                        f"D entry {idx} failed x={bx} robust PD")

            req(diag_sum[0] < 0 and diag_sum[1] < 0 and diag_sum[2] < 0,
                "cert_1axis_f3_2d: D leaf Z-orbit diagonal sum not strictly negative")
            stats["D"] += 1
            stats["duals"] += len(node[1])
            return

        raise CertError(f"cert_1axis_f3_2d: unknown node tag {tag!r}")

    walk(cert["tree"], Fraction(0), Fraction(1, 2), Fraction(0), Fraction(1, 2))
    req(stats["vol"] == Fraction(1, 4), f"cert_1axis_f3_2d: covered volume {stats['vol']} != 1/4")
    req(stats["hesse_in_H"], "cert_1axis_f3_2d: Hesse point (1/3, 1/3) did not land in an H leaf")
    return stats


def verify_hesse_4x12_positive_control():
    """Live zero-float positive control for Hesse 4x12 = H_3_0(F_3) over Z[i, sqrt(3)]:
    verifies exact POVM completeness (sum_a E_a = I_3) for all 12 Titov 4-outcome POVMs
    and 0/81 uncovered Alice words at G = I_3/3."""
    # 12 Hesse lines (4 MUBs x 3 rays) over Z[i, sqrt(3)], scaled so norm^2 = 12 (or 4)
    # Use 2*F3 columns: (2, 2*w^j, 2*w^{b-j}) (norm^2 = 12) and 2*e_k (norm^2 = 4)
    ws = [Q12_2, Q12_2W, Q12_2W2]
    mubs = [
        [(Q12_1, Q12_0, Q12_0), (Q12_0, Q12_1, Q12_0), (Q12_0, Q12_0, Q12_1)],
    ]
    for b in range(3):
        mubs.append([(Q12_2, ws[j], ws[(b - j) % 3]) for j in range(3)])
    # 9 Hesse SIC rays (each norm^2 = 8): (0, 2, -2*w^k), (-2*w^k, 0, 2), (2, -2*w^k, 0)
    neg_ws = [(-x[0], -x[1], -x[2], -x[3]) for x in ws]
    sics = []
    for k in range(3):
        sics.append((Q12_0, Q12_2, neg_ws[k]))
        sics.append((neg_ws[k], Q12_0, Q12_2))
        sics.append((Q12_2, neg_ws[k], Q12_0))
    # Build the 12 Titov POVMs: for each MUB line L_y, P_y = {|L_y><L_y|/||L_y||^2} U {(2/3)|s><s|/||s||^2 : s perp L_y}
    # Multiply by common denominator 36 to check exact integer completeness == 36 * I_3!
    povm_rays = []
    for bi in range(4):
        for r in range(3):
            L = mubs[bi][r]
            nL = q12_dot(L, L)[0]  # 1 or 12
            orth_sics = [s for s in sics if q12_is_zero(q12_dot(L, s))]
            req(len(orth_sics) == 3, "Hesse line does not have 3 orthogonal SIC rays")
            # Check exact completeness: (36/nL) |L><L| + sum_{s} (24/8) |s><s| == 36 * I_3
            wL = 36 // nL
            req(wL * nL == 36, "bad line norm")
            S_mat = [[Q12_0] * 3 for _ in range(3)]
            for i in range(3):
                for j in range(3):
                    S_mat[i][j] = q12_add(S_mat[i][j], q12_mul((wL, 0, 0, 0), q12_mul(L[i], q12_conj(L[j]))))
                    for s in orth_sics:
                        S_mat[i][j] = q12_add(S_mat[i][j], q12_mul((3, 0, 0, 0), q12_mul(s[i], q12_conj(s[j]))))
            for i in range(3):
                for j in range(3):
                    req(S_mat[i][j] == ((36, 0, 0, 0) if i == j else Q12_0), "Titov POVM not complete")
            povm_rays.append([L] + orth_sics)
    # Check 0/81 uncovered words: every word (a0, a1, a2, a3) has a Titov POVM where each of the 4 Alice rays
    # is orthogonal to a distinct outcome of that POVM (i.e. perfect matching in 4x4 orthogonality graph)!
    uncovered = 0
    for w in itertools.product(range(3), repeat=4):
        w_rays = [mubs[x][w[x]] for x in range(4)]
        ok = False
        for p_rays in povm_rays:
            for perm in itertools.permutations(range(4)):
                if all(q12_is_zero(q12_dot(w_rays[x], p_rays[perm[x]])) for x in range(4)):
                    ok = True
                    break
            if ok:
                break
        if not ok:
            uncovered += 1
    req(uncovered == 0, f"Hesse 4x12 positive control failed: {uncovered} uncovered words")
    return len(povm_rays)


# ==============================================================================
# [4/7] Theorem M4: Exact Pullback Obstruction Barrier & Mixed-Column Farkas
# ==============================================================================
def exact_rref_rank_qsqrt3_herm(H_list):
    """Exact rank over Q(sqrt(3)) (hence over R!) of 3x3 Hermitian matrices in Z[i, sqrt(3)]."""
    def rs_sub(x, y):
        return (x[0] - y[0], x[1] - y[1])
    def rs_mul(x, y):
        return (x[0] * y[0] + 3 * x[1] * y[1], x[0] * y[1] + x[1] * y[0])
    def rs_inv(x):
        den = x[0] * x[0] - 3 * x[1] * x[1]
        req(den != 0, "Singular pivot in Q(sqrt(3))")
        return (x[0] / den, -x[1] / den)
    def rs_zero(x):
        return x[0] == 0 and x[1] == 0

    rows = []
    for H in H_list:
        rows.append([
            (Fraction(H[0][0][0]), Fraction(H[0][0][2])),
            (Fraction(H[1][1][0]), Fraction(H[1][1][2])),
            (Fraction(H[2][2][0]), Fraction(H[2][2][2])),
            (Fraction(H[0][1][0]), Fraction(H[0][1][2])),
            (Fraction(H[0][1][1]), Fraction(H[0][1][3])),
            (Fraction(H[0][2][0]), Fraction(H[0][2][2])),
            (Fraction(H[0][2][1]), Fraction(H[0][2][3])),
            (Fraction(H[1][2][0]), Fraction(H[1][2][2])),
            (Fraction(H[1][2][1]), Fraction(H[1][2][3])),
        ])
    rk = 0
    nr = len(rows)
    for col in range(9):
        piv = -1
        for r in range(rk, nr):
            if not rs_zero(rows[r][col]):
                piv = r
                break
        if piv < 0:
            continue
        rows[rk], rows[piv] = rows[piv], rows[rk]
        invp = rs_inv(rows[rk][col])
        rows[rk] = [rs_mul(x, invp) for x in rows[rk]]
        for r in range(nr):
            if r != rk and not rs_zero(rows[r][col]):
                f = rows[r][col]
                rows[r] = [rs_sub(rows[r][j], rs_mul(f, rows[rk][j])) for j in range(9)]
        rk += 1
    return rk


def verify_obstruction_case(name, v_list, basis_list, Q_list, expected_c):
    """Verify exact strictly interior decomposition M_1 + M_2 + M_3 == c * I_3 over Z[i, sqrt(3)]
    AND exact Q(sqrt(3))-rank == 9 of span{PSD(v_r^perp)}!"""
    req(len(v_list) == 3 and len(basis_list) == 3 and len(Q_list) == 3, f"{name}: bad lengths")
    S_mat = [[Q12_0] * 3 for _ in range(3)]
    span_mats = []
    for r in range(3):
        vr = v_list[r]
        u, v = basis_list[r]
        # Verify u, v span v_r^perp (orthogonal to vr and linearly independent)
        req(q12_is_zero(q12_dot(vr, u)) and q12_is_zero(q12_dot(vr, v)), f"{name}: basis[{r}] not perp to v[{r}]")
        req(not q12_parallel(u, v), f"{name}: basis[{r}] linearly dependent")
        # Verify Q_r is strictly 2x2 PD!
        Qr = Q_list[r]
        req(q12_is_pd_2x2(Qr), f"{name}: Q[{r}] not strictly 2x2 PD")
        # Compute M_r = B_r Q_r B_r^dag
        B = [[u[i], v[i]] for i in range(3)]
        Mr = q12_mat_mul(B, q12_mat_mul(Qr, q12_mat_dag(B)))
        for i in range(3):
            for j in range(3):
                S_mat[i][j] = q12_add(S_mat[i][j], Mr[i][j])
        # Generate all 4 real Hermitian basis matrices of Herm(v_r^perp):
        # |u><u|, |v><v|, |u><v|+|v><u|, i(|u><v|-|v><u|)
        for Q_b in (
            [[Q12_1, Q12_0], [Q12_0, Q12_0]],
            [[Q12_0, Q12_0], [Q12_0, Q12_1]],
            [[Q12_0, Q12_1], [Q12_1, Q12_0]],
            [[Q12_0, Q12_I], [(0, -1, 0, 0), Q12_0]],
        ):
            span_mats.append(q12_mat_mul(B, q12_mat_mul(Q_b, q12_mat_dag(B))))

    for i in range(3):
        for j in range(3):
            want = (expected_c, 0, 0, 0) if i == j else Q12_0
            req(S_mat[i][j] == want, f"{name}: M_1+M_2+M_3 != {expected_c}*I_3 at ({i},{j}): got {S_mat[i][j]}")
    rk = exact_rref_rank_qsqrt3_herm(span_mats)
    req(rk == 9, f"{name}: span rank {rk} != 9")
    return rk


def verify_theorem_m4_obstructions():
    """Verify exact Z[i, sqrt(3)] strictly interior decompositions & rank 9 for all 3 canonical
    non-1-axis two-axis phase pairs: H_3_1, Real Cabello signs, and 2-axis (2pi/3, 0; 0, 2pi/3)."""
    Q12_M1 = (-1, 0, 0, 0)
    Q12_M2 = (-2, 0, 0, 0)

    # 1. H_3_1: v1=(2,2,2), v2=(2, 2w, 2w^2), v3=(2, 2w^2, 2w) (ONB scaled by 2*sqrt(3))
    #    B_r = other two vectors, Q_r = I_2 => sum_r M_r = 2 * 12 * I_3 = 24 * I_3!
    v_h31 = [(Q12_2, Q12_2, Q12_2), (Q12_2, Q12_2W, Q12_2W2), (Q12_2, Q12_2W2, Q12_2W)]
    b_h31 = [(v_h31[1], v_h31[2]), (v_h31[0], v_h31[2]), (v_h31[0], v_h31[1])]
    q_h31 = [[[Q12_1, Q12_0], [Q12_0, Q12_1]]] * 3
    rk1 = verify_obstruction_case("H_3_1", v_h31, b_h31, q_h31, 24)

    # 2. Real Cabello signs: v1=(1,1,1), v2=(1,-1,1), v3=(1,1,-1)
    #    M1 = 3(I-P1)+|(0,1,-1)><|, M2 = 3(I-P2)+|(1,1,0)><|, M3 = 3(I-P3)+|(1,0,1)><| => 8*I_3!
    #    In basis u1=(0,1,-1), v1b=(2,-1,-1) (orthogonal, norm^2=2,6):
    #      3(I-P1) = (3/2)|u1><u1| + (1/2)|v1b><v1b| => multiply by 2: 5|u1><u1| + 1|v1b><v1b| -> sum = 16*I_3!
    #    Similarly u2=(1,1,0), v2b=(1,-1,-2): 5|u2><u2| + 1|v2b><v2b|;
    #              u3=(1,0,1), v3b=(1,-2,-1): 5|u3><u3| + 1|v3b><v3b|!
    v_cab = [(Q12_1, Q12_1, Q12_1), (Q12_1, Q12_M1, Q12_1), (Q12_1, Q12_1, Q12_M1)]
    b_cab = [
        ((Q12_0, Q12_1, Q12_M1), (Q12_2, Q12_M1, Q12_M1)),
        ((Q12_1, Q12_1, Q12_0), (Q12_1, Q12_M1, Q12_M2)),
        ((Q12_1, Q12_0, Q12_1), (Q12_1, Q12_M2, Q12_M1)),
    ]
    q_cab = [[[ (5, 0, 0, 0), Q12_0], [Q12_0, Q12_1]]] * 3
    rk2 = verify_obstruction_case("Cabello_signs", v_cab, b_cab, q_cab, 16)

    # 3. Two-axis (2pi/3, 0; 0, 2pi/3): v1=(2,2,2), v2=(2,2w,2), v3=(2,2,2w)
    #    Scale bases by 2 so entries are pure integers in Z[i, sqrt(3)] (Q multiplied by 1 => sum = 48*I_3):
    #    u1=(0,2,-2), v1b=(4,-2,-2), Q1 = diag(1, 1);
    #    u2=(2,2,2w), v2b=(2,0,-2),  Q2 = [[6, -3-i*sqrt(3)], [-3+i*sqrt(3), 4]] (det = 24 - 12 = 12 > 0!);
    #    u3=(2,2w,2), v3b=(2,-2,0),  Q3 = Q2!
    Q12_4 = (4, 0, 0, 0)
    v_ww = [(Q12_2, Q12_2, Q12_2), (Q12_2, Q12_2W, Q12_2), (Q12_2, Q12_2, Q12_2W)]
    b_ww = [
        ((Q12_0, Q12_2, Q12_M2), (Q12_4, Q12_M2, Q12_M2)),
        ((Q12_2, Q12_2, Q12_2W), (Q12_2, Q12_0, Q12_M2)),
        ((Q12_2, Q12_2W, Q12_2), (Q12_2, Q12_M2, Q12_0)),
    ]
    q2_ww = [[(6, 0, 0, 0), (-3, 0, 0, -1)], [(-3, 0, 0, 1), (4, 0, 0, 0)]]
    q_ww = [
        [[Q12_1, Q12_0], [Q12_0, Q12_1]],
        q2_ww,
        q2_ww,
    ]
    rk3 = verify_obstruction_case("TwoAxis_2pi3_2pi3", v_ww, b_ww, q_ww, 48)
    return (rk1, rk2, rk3)


def build_exact_bases_from_ids(u_id, d_id):
    """Construct exact unnormalized bases over Z[i, sqrt(3)] for mixed-column Farkas verification,
    checking exact orthogonality, uniform U column norm^2, and pairwise basis distinctness!"""
    if u_id == "F3":
        U_cols = [
            (Q12_2, Q12_2, Q12_2),
            (Q12_2, Q12_2W, Q12_2W2),
            (Q12_2, Q12_2W2, Q12_2W),
        ]
    elif u_id == "H0":
        U_cols = [
            ((1, 0, 0, 0), (2, 0, 0, 0), (2, 0, 0, 0)),
            ((2, 0, 0, 0), (1, 0, 0, 0), (-2, 0, 0, 0)),
            ((2, 0, 0, 0), (-2, 0, 0, 0), (1, 0, 0, 0)),
        ]
    elif u_id == "UQi345":
        # Exact R23(atan 3/4) diag(1, i, 1) R13(atan 3/4) R12(atan 3/4) * 125 (norm^2 = 15625)
        ca, sa, cb, sb, cc, sc = 4, 3, 4, 3, 4, 3
        M1 = [
            [(cb * ca, 0, 0, 0), (cb * sa, 0, 0, 0), (sb * 5, 0, 0, 0)],
            [(-5 * sa, 0, 0, 0), (5 * ca, 0, 0, 0), Q12_0],
            [(-sb * ca, 0, 0, 0), (-sb * sa, 0, 0, 0), (cb * 5, 0, 0, 0)],
        ]
        M2 = [M1[0], [q12_mul(Q12_I, x) for x in M1[1]], M1[2]]
        R23 = [
            [(5, 0, 0, 0), Q12_0, Q12_0],
            [Q12_0, (cc, 0, 0, 0), (sc, 0, 0, 0)],
            [Q12_0, (-sc, 0, 0, 0), (cc, 0, 0, 0)],
        ]
        Um = q12_mat_mul(R23, M2)
        U_cols = [tuple(Um[r][c] for r in range(3)) for c in range(3)]
    else:
        raise CertError(f"Unknown u_id: {u_id!r}")

    # Verify exact unitarity (uniform nonzero norm^2 and pairwise orthogonal columns)
    n0 = q12_dot(U_cols[0], U_cols[0])
    req(q12_is_real(n0) and sign_rad(n0[0], n0[2], 3) > 0, f"{u_id}: zero norm U")
    for i in range(3):
        req(q12_dot(U_cols[i], U_cols[i]) == n0, f"{u_id}: non-uniform column norm")
        for j in range(i + 1, 3):
            req(q12_is_zero(q12_dot(U_cols[i], U_cols[j])), f"{u_id}: non-orthogonal U")

    Q12_2I = (0, 2, 0, 0)
    Q12_M2 = (-2, 0, 0, 0)
    phase_map = {
        "2axis_w_w": ((Q12_2, Q12_2W, Q12_2), (Q12_2, Q12_2, Q12_2W)),
        "2axis_i_w": ((Q12_2, Q12_2I, Q12_2), (Q12_2, Q12_2, Q12_2W)),
        "2axis_i_i": ((Q12_2, Q12_2I, Q12_2), (Q12_2, Q12_2, Q12_2I)),
        "cabello_signs": ((Q12_2, Q12_M2, Q12_2), (Q12_2, Q12_2, Q12_M2)),
    }
    req(d_id in phase_map, f"Unknown d_id: {d_id!r}")
    p1, p2 = phase_map[d_id]

    bases = [
        [(Q12_1, Q12_0, Q12_0), (Q12_0, Q12_1, Q12_0), (Q12_0, Q12_0, Q12_1)],
        U_cols,
        [tuple(q12_mul(p1[r], u[r]) for r in range(3)) for u in U_cols],
        [tuple(q12_mul(p2[r], u[r]) for r in range(3)) for u in U_cols],
    ]
    # Check pairwise distinctness of all 4 bases!
    for b1 in range(4):
        for b2 in range(b1 + 1, 4):
            same = all(any(q12_parallel(u, v) for v in bases[b2]) for u in bases[b1])
            req(not same, f"Degenerate duplicate bases ({b1}, {b2}) for {u_id}/{d_id}")
    return bases


def verify_mixed_farkas_case(case):
    req_keys(case, {"id", "u_id", "d_id", "duals"}, "mixed_farkas_case")
    cid = case["id"]
    bases = build_exact_bases_from_ids(case["u_id"], case["d_id"])
    duals = case["duals"]
    req(type(duals) is list and len(duals) >= 1, f"{cid}: empty duals")
    neg_sum = [[Q12_0] * 3 for _ in range(3)]
    for idx, d in enumerate(duals):
        req_keys(d, {"w", "h"}, f"{cid}.duals[{idx}]")
        w_raw = d["w"]
        req(type(w_raw) is list and len(w_raw) == 4, f"{cid}.duals[{idx}].w")
        w = [req_int(x, f"{cid}.duals[{idx}].w") for x in w_raw]
        req(all(0 <= x <= 2 for x in w), f"{cid}.duals[{idx}].w out of range")
        H = q12_herm_from_9int(d["h"], f"{cid}.duals[{idx}].h")
        for x in range(4):
            a = w[x]
            cols = [bases[x][(a + 1) % 3], bases[x][(a + 2) % 3]]
            B = [[cols[0][r], cols[1][r]] for r in range(3)]
            M2 = q12_mat_mul(q12_mat_dag(B), q12_mat_mul(H, B))
            req(q12_is_pd_2x2(M2), f"{cid}.duals[{idx}] failed 2x2 PD on basis {x}")
        for i in range(3):
            for j in range(3):
                neg_sum[i][j] = q12_sub(neg_sum[i][j], H[i][j])
    req(q12_is_pd_3x3(neg_sum), f"{cid}: -sum H_w not strictly 3x3 PD")
    return len(duals)


def verify_mixed_farkas_cert(cert):
    req_keys(cert, {"schema", "cases"}, "cert_mixed_farkas")
    req(cert["schema"] == "pc1816_r11_mixed_farkas_v1", "cert_mixed_farkas: bad schema")
    cases = cert["cases"]
    req(type(cases) is list and len(cases) == 6, "cert_mixed_farkas: expected 6 cases")
    counts = {}
    for c in cases:
        counts[c["id"]] = verify_mixed_farkas_case(c)
    return counts


# ==============================================================================
# [5/7] Theorem M5: Self-Contained Exact Q(sqrt(3)) Hesse Local Isolation
# ==============================================================================
TORUS_LP_BASES = {
    (0, -1): [19, 20, 21],
    (0, 1): [30, 31, 32],
    (1, -1): [18, 23, 24, 28],
    (1, 1): [25, 26, 27, 33, 34, 35],
    (2, -1): [24, 25, 26, 27],
    (2, 1): [12, 14, 15, 17, 26, 27, 61, 66, 68, 70, 71],
    (3, -1): [9, 10, 11, 25, 26, 27, 29, 51, 52, 59],
    (3, 1): [6, 7, 8, 25, 26, 27, 28, 42, 43, 49],
    (4, -1): [24, 25, 28, 29],
    (4, 1): [2, 5, 14, 17, 28, 29, 38, 49, 59, 64, 65],
    (5, -1): [4, 7, 16, 24, 27, 28, 29, 48, 57, 70],
    (5, 1): [1, 10, 13, 24, 26, 28, 29, 47, 56, 66],
    (6, -1): [18, 22, 23, 33],
    (6, 1): [20, 21, 22, 23, 38, 41, 43, 56, 58, 60, 61, 69],
    (7, -1): [18, 19, 20, 23, 32, 46, 59, 66],
    (7, 1): [18, 19, 21, 22, 31, 49, 54, 70],
    (8, -1): [4, 8, 11, 15, 42, 46, 47, 56, 57, 61, 70],
    (8, 1): [2, 4, 8, 13, 39, 43, 46, 48, 52, 56, 64, 71],
    (9, -1): [5, 6, 11, 38, 42, 48, 52, 54, 61, 64, 66, 70],
    (9, 1): [4, 8, 15, 43, 46, 48, 52, 56, 66, 68, 71],
    (10, -1): [1, 5, 6, 11, 16, 39, 42, 43, 46, 48, 56, 68],
    (10, 1): [1, 4, 8, 11, 48, 52, 54, 59, 60, 61, 66],
    (11, -1): [11, 12, 42, 43, 48, 54, 56, 68],
    (11, 1): [4, 5, 6, 8, 16, 38, 52, 56, 57, 60, 66],
}


def build_hesse_local_objects():
    I3 = tuple(tuple(CO if i == j else CZ for j in D3) for i in D3)
    BASES = (I3,) + tuple(tuple((CO, ROOTS[j], ROOTS[(b - j) % 3]) for j in D3) for b in D3)
    H0 = ((C3(-1), C3(-1), CZ), (C3(-1), CZ, CZ), (CZ, CZ, CO))
    req(is_herm(H0) and mtr(H0).is_zero(), "H0 invalid")
    WORD = tuple(BASES[x][0] for x in range(4))
    V0 = ((CZ, CO, CZ), (CO, CZ, -CO), (CO, CZ, -W), (CO, CZ, -W2))
    N0 = (Fraction(1), Fraction(2), Fraction(2), Fraction(2))
    V1 = ((CZ, CZ, CO), (CO, C3(-2), CO), (CO, C3(-2), W), (CO, C3(-2), W2))
    N1 = (Fraction(1), Fraction(6), Fraction(6), Fraction(6))
    WEIGHTS = (Fraction(1), Fraction(1, 3), Fraction(1, 3), Fraction(1, 3))
    MU = (Fraction(1), Fraction(2, 3), Fraction(2, 3), Fraction(2, 3))
    RW = (Fraction(1), Fraction(2, 3), Fraction(2, 3), Fraction(2, 3))
    EFFECTS = tuple(outer(V0[x], WEIGHTS[x]) for x in range(4))

    sumR = EFFECTS[0]
    for x in range(4):
        req(vdot(WORD[x], V0[x]).is_zero() and vdot(WORD[x], V1[x]).is_zero(), "Hesse V0/V1 not perp")
        req(vdot(V0[x], V1[x]).is_zero(), "Hesse V0/V1 not orthogonal")
        req(vdot(V0[x], V0[x]) == C3(N0[x]) and vdot(V1[x], V1[x]) == C3(N1[x]), "Hesse V0/V1 norm")
        req(vquad(H0, V0[x], V0[x]).is_zero() and vquad(H0, V0[x], V1[x]).is_zero(), "H0 kernel")
        req(vquad(H0, V1[x], V1[x]) == C3(MU[x] * N1[x]), "H0 mu")
        req(mtr(EFFECTS[x]) == C3(RW[x]), "R_x trace")
        if x > 0:
            sumR = madd(sumR, EFFECTS[x])
    req(sumR == I3, "sum R_x != I_3")

    def eij(i, j, val):
        return tuple(tuple(val if (r == i and c == j) else CZ for c in D3) for r in D3)

    B8 = (
        madd(eij(0, 0, CO), eij(1, 1, C3(-1))),
        madd(madd(eij(0, 0, CO), eij(1, 1, CO)), eij(2, 2, C3(-2))),
        madd(eij(0, 1, CO), eij(1, 0, CO)),
        madd(eij(0, 1, -CI), eij(1, 0, CI)),
        madd(eij(0, 2, CO), eij(2, 0, CO)),
        madd(eij(0, 2, -CI), eij(2, 0, CI)),
        madd(eij(1, 2, CO), eij(2, 1, CO)),
        madd(eij(1, 2, -CI), eij(2, 1, CI)),
    )
    W8 = (Fraction(2), Fraction(6), Fraction(2), Fraction(2), Fraction(2), Fraction(2), Fraction(2), Fraction(2))
    K8 = tuple(mscale(CI, B) for B in B8)
    W32 = W8 * 4

    def M_from_t(t0, t1, t2, t3):
        ms = C3((t1 + t2 + t3) * Fraction(1, 2))
        m1 = C3(t0)
        m02 = -(CO * t1 + W2 * t2 + W * t3)
        return ((ms, CZ, m02), (CZ, m1, CZ), (m02.conj(), CZ, ms))

    COMMS_RH = tuple(mcomm(EFFECTS[x], H0) for x in range(4))
    COMMS_HK = tuple(mcomm(H0, K8[a]) for a in range(8))
    M1_cols = []
    for x in range(4):
        for a in range(8):
            val = -mtr_prod(COMMS_RH[x], K8[a])
            req(val.im.is_zero(), "M1 imaginary")
            ts = [RZ, RZ, RZ, RZ]
            ts[x] = val.re
            M1 = M_from_t(*ts)
            for y in range(4):
                Tmat = madd(M1, COMMS_HK[a]) if y == x else M1
                req(mtr_prod(EFFECTS[y], Tmat).is_zero(), "M1 cancellation failed")
            M1_cols.append(M1)

    X = ((CZ, CZ, CO), (CO, CZ, CZ), (CZ, CO, CZ))
    Z = ((CO, CZ, CZ), (CZ, W, CZ), (CZ, CZ, W2))
    F = tuple(tuple(ROOTS[(i * j) % 3] for j in D3) for i in D3)
    P = ((CO, CZ, CZ), (CZ, CO, CZ), (CZ, CZ, W))
    gens = [
        (X, Fraction(1), (0, 1, 2, 3)),
        (Z, Fraction(1), (0, 1, 2, 3)),
        (F, Fraction(3), (1, 0, 3, 2)),
        (P, Fraction(1), (0, 2, 3, 1)),
    ]
    for U, nrm, perm in gens:
        req(mm(U, madj(U)) == mscale(nrm, I3), "Clifford gen not unitary")
        for x in range(4):
            for r in BASES[x]:
                img = mv(U, r)
                req(any(same_ray(img, s) for s in BASES[perm[x]]), "Clifford gen does not permute MUBs")

    def conj_u(U, nrm, A):
        return mscale(Fraction(1, nrm), mm(mm(U, A), madj(U)))

    def tup_key(tup):
        return tuple(A[i][j].key() for A in tup for i in D3 for j in D3)

    init_tup = (H0,) + COMMS_RH
    seen = {tup_key(init_tup): (init_tup, I3, Fraction(1), (0, 1, 2, 3))}
    q = deque([seen[tup_key(init_tup)]])
    while q:
        tup, Ug, ng, pg = q.popleft()
        for U, nrm, perm in gens:
            moved = [conj_u(U, nrm, A) for A in tup]
            ordered = (moved[0],) + tuple(moved[1 + perm.index(x)] for x in range(4))
            k = tup_key(ordered)
            if k not in seen:
                Un = mm(U, Ug)
                nn = nrm * ng
                while nn % 9 == 0:
                    Un = mscale(Fraction(1, 3), Un)
                    nn //= 9
                seen[k] = (ordered, Un, nn, tuple(perm[pg[x]] for x in range(4)))
                q.append(seen[k])
    req(len(seen) == 72, "Clifford orbit != 72")
    orbit = [seen[k] for k in sorted(seen.keys())]

    # Verify 8 disjoint Weyl blocks of size 9 with exact zero sum
    unassigned = set(sorted(seen.keys()))
    n_blocks = 0
    while unassigned:
        seed_k = min(unassigned)
        blk = {seed_k}
        bq = deque([seen[seed_k][0]])
        while bq:
            t_cur = bq.popleft()
            for U, nrm, _ in gens[:2]:
                t_nxt = tuple(conj_u(U, nrm, A) for A in t_cur)
                kn = tup_key(t_nxt)
                if kn not in blk:
                    blk.add(kn)
                    bq.append(t_nxt)
        req(len(blk) == 9, "Weyl block != 9")
        for pos in range(5):
            smat = ((CZ, CZ, CZ), (CZ, CZ, CZ), (CZ, CZ, CZ))
            for kb in blk:
                smat = madd(smat, seen[kb][0][pos])
            req(all(smat[i][j].is_zero() for i in D3 for j in D3), "Weyl block sum != 0")
        unassigned -= blk
        n_blocks += 1
    req(n_blocks == 8, "Weyl blocks != 8")

    L_full = []
    for tup, _, _, _ in orbit:
        row = []
        Hg = tup[0]
        for a in range(8):
            v = mtr_prod(Hg, B8[a])
            req(v.im.is_zero(), "L_D imaginary")
            row.append(v.re)
        for x in range(4):
            Cx = tup[1 + x]
            for a in range(8):
                v = -mtr_prod(Cx, K8[a])
                req(v.im.is_zero(), "L_K imaginary")
                row.append(v.re)
        L_full.append(row)

    return {
        "BASES": BASES, "V0": V0, "N0": N0, "V1": V1, "N1": N1, "MU": MU, "RW": RW,
        "B8": B8, "W8": W8, "K8": K8, "W32": W32, "M_from_t": M_from_t,
        "M1_cols": M1_cols, "COMMS_HK": COMMS_HK, "orbit": orbit, "L_full": L_full,
    }


def verify_seed_constants(obj, c_trm2_bound, c_s_bounds, c_e01_u_bounds, c_e11_bounds):
    V0, N0, V1, N1 = obj["V0"], obj["N0"], obj["V1"], obj["N1"]
    MU, RW = obj["MU"], obj["RW"]
    K8, W32 = obj["K8"], obj["W32"]
    M1_cols, COMMS_HK = obj["M1_cols"], obj["COMMS_HK"]
    M_from_t = obj["M_from_t"]

    G_M1 = [[RZ] * 32 for _ in range(32)]
    for i in range(32):
        for j in range(i, 32):
            v = mtr_prod(M1_cols[i], M1_cols[j])
            req(v.im.is_zero(), "G_M1 imaginary")
            G_M1[i][j] = G_M1[j][i] = v.re
    diff_M1 = [[(R3(4 * W32[i]) if i == j else RZ) - G_M1[i][j] for j in range(32)] for i in range(32)]
    req(check_pd(diff_M1, strict=False), "C_M1 <= 2 failed")

    cb2_exact = (Fraction(1), Fraction(5, 3), Fraction(5, 3), Fraction(5, 3))
    cd2_exact = (Fraction(1), Fraction(4, 3), Fraction(4, 3), Fraction(4, 3))
    b_vecs = []
    for x in range(4):
        bv = []
        dv = []
        for col in range(32):
            cx, ca = divmod(col, 8)
            Tm = madd(M1_cols[col], COMMS_HK[ca]) if cx == x else M1_cols[col]
            bv.append(vquad(Tm, V0[x], V1[x]))
            dq = vquad(Tm, V1[x], V1[x])
            req(dq.im.is_zero(), "d_x imaginary")
            dv.append(dq.re * (Fraction(1) / N1[x]))
        b_vecs.append(bv)
        d_norm2 = sum((dv[c] * dv[c] * (Fraction(1) / W32[c]) for c in range(32)), RZ)
        req(d_norm2 == R3(cd2_exact[x]), "C_d exact norm^2 mismatch")
        inv_n01 = Fraction(1) / (N0[x] * N1[x])
        g00 = sum((bv[c].re * bv[c].re * (inv_n01 / W32[c]) for c in range(32)), RZ)
        g11 = sum((bv[c].im * bv[c].im * (inv_n01 / W32[c]) for c in range(32)), RZ)
        g01 = sum((bv[c].re * bv[c].im * (inv_n01 / W32[c]) for c in range(32)), RZ)
        B2 = [[R3(cb2_exact[x]) - g00, -g01], [-g01, R3(cb2_exact[x]) - g11]]
        req(check_pd(B2, strict=False), "C_b exact 2x2 failed")

    Qs = [[[RZ] * 32 for _ in range(32)] for _ in range(4)]
    Qe01r = [[[RZ] * 32 for _ in range(32)] for _ in range(4)]
    Qe01i = [[[RZ] * 32 for _ in range(32)] for _ in range(4)]
    Qe11 = [[[RZ] * 32 for _ in range(32)] for _ in range(4)]
    CC = [[mcomm(COMMS_HK[a], K8[b]) for b in range(8)] for a in range(8)]
    MK = [[mcomm(M1_cols[i], K8[a]) for a in range(8)] for i in range(32)]

    for i in range(32):
        xi, ai = divmod(i, 8)
        for j in range(i, 32):
            xj, aj = divmod(j, 8)
            s_ij = [RZ] * 4
            c2_ij = [None] * 4
            for x in range(4):
                mat = None
                if xi == x and xj == x:
                    mat = mscale(Fraction(1, 4), madd(CC[ai][aj], CC[aj][ai]))
                if xj == x:
                    t = mscale(Fraction(1, 2), MK[i][aj])
                    mat = t if mat is None else madd(mat, t)
                if xi == x:
                    t = mscale(Fraction(1, 2), MK[j][ai])
                    mat = t if mat is None else madd(mat, t)
                c2_ij[x] = mat
                bb = (b_vecs[x][i].re * b_vecs[x][j].re + b_vecs[x][i].im * b_vecs[x][j].im) * (
                    Fraction(1) / (N0[x] * N1[x] * MU[x])
                )
                if mat is not None:
                    e2q = vquad(mat, V0[x], V0[x])
                    req(e2q.im.is_zero(), "e2 imaginary")
                    e2 = e2q.re * (Fraction(1) / N0[x])
                else:
                    e2 = RZ
                sx = (bb - e2) * RW[x]
                s_ij[x] = sx
                Qs[x][i][j] = Qs[x][j][i] = sx

            M2_ij = M_from_t(s_ij[0], s_ij[1], s_ij[2], s_ij[3])
            for x in range(4):
                tot = M2_ij if c2_ij[x] is None else madd(c2_ij[x], M2_ij)
                q01 = vquad(tot, V0[x], V1[x])
                Qe01r[x][i][j] = Qe01r[x][j][i] = q01.re
                Qe01i[x][i][j] = Qe01i[x][j][i] = q01.im
                q11 = vquad(tot, V1[x], V1[x])
                req(q11.im.is_zero(), "q11 imaginary")
                Qe11[x][i][j] = Qe11[x][j][i] = q11.re * (Fraction(1) / N1[x])

    Qtr_diff = [
        [(R3(c_trm2_bound * W32[i]) if i == j else RZ) - (Qs[0][i][j] + Qs[1][i][j] + Qs[2][i][j] + Qs[3][i][j])
         for j in range(32)]
        for i in range(32)
    ]
    req(check_pd(Qtr_diff, strict=True), "C_trM2 upper bound failed")

    for x in range(4):
        bx = c_s_bounds[x]
        Mp = [[(R3(bx * W32[i]) if i == j else RZ) - Qs[x][i][j] for j in range(32)] for i in range(32)]
        Mn = [[(R3(bx * W32[i]) if i == j else RZ) + Qs[x][i][j] for j in range(32)] for i in range(32)]
        req(check_pd(Mp, strict=True) and check_pd(Mn, strict=True), f"C_s[{x}] bound failed")
        br, bi = c_e01_u_bounds[x]
        for Qpart, bp, lbl in ((Qe01r[x], br, "r"), (Qe01i[x], bi, "i")):
            Mp = [[(R3(bp * W32[i]) if i == j else RZ) - Qpart[i][j] for j in range(32)] for i in range(32)]
            Mn = [[(R3(bp * W32[i]) if i == j else RZ) + Qpart[i][j] for j in range(32)] for i in range(32)]
            req(check_pd(Mp, strict=True) and check_pd(Mn, strict=True), f"C_e01{lbl}[{x}] bound failed")
        be = c_e11_bounds[x]
        Mp = [[(R3(be * W32[i]) if i == j else RZ) - Qe11[x][i][j] for j in range(32)] for i in range(32)]
        Mn = [[(R3(be * W32[i]) if i == j else RZ) + Qe11[x][i][j] for j in range(32)] for i in range(32)]
        req(check_pd(Mp, strict=True) and check_pd(Mn, strict=True), f"C_e11[{x}] bound failed")

    return Qs, Qe01r, Qe01i, Qe11


def verify_subspace_hesse_radius(obj, cols_sub, lam_bound, rho, c_trm2, c_s, c_e01_u, c_e11,
                                 strict_lam=True, check_unaligned=False):
    """Exact Q(sqrt(3)) LDL^T verification of L_D^T L_D = 36 W_D, L_D^T L_K = 0,
    G_K >= lam_bound * W_K on cols_sub, and contraction inequality at radius rho!"""
    W8, W32, L_full = obj["W8"], obj["W32"], obj["L_full"]
    MU, N0, N1 = obj["MU"], obj["N0"], obj["N1"]
    d = len(cols_sub)
    L_D = [row[:8] for row in L_full]
    L_K = [[sum((row[8 + c] * cols_sub[j][c] for c in range(32)), RZ) for j in range(d)] for row in L_full]

    for a in range(8):
        for b in range(8):
            s = sum((L_D[g][a] * L_D[g][b] for g in range(72)), RZ)
            req(s == (R3(36 * W8[a]) if a == b else RZ), "L_D exact isometry 36 failed")
        for j in range(d):
            s = sum((L_D[g][a] * L_K[g][j] for g in range(72)), RZ)
            req(s.is_zero(), "L_D orthogonal to L_K failed")

    W_K = [[RZ] * d for _ in range(d)]
    G_K = [[RZ] * d for _ in range(d)]
    for i in range(d):
        for j in range(i, d):
            w_ij = sum((cols_sub[i][c] * cols_sub[j][c] * W32[c] for c in range(32)), RZ)
            g_ij = sum((L_K[g][i] * L_K[g][j] for g in range(72)), RZ)
            W_K[i][j] = W_K[j][i] = w_ij
            G_K[i][j] = G_K[j][i] = g_ij
    diff_K = [[G_K[i][j] - W_K[i][j] * lam_bound for j in range(d)] for i in range(d)]
    req(check_pd(diff_K, strict=strict_lam), "L_K min eigenvalue bound failed")

    if rho is None:
        return True

    h0_op = Fraction(131, 100)
    req((4 * h0_op - 3) ** 2 > 5 and 4 * h0_op - 3 > 0, "h0_op check")
    sqrt_3_2 = Fraction(1225, 1000)
    req(sqrt_3_2 ** 2 > Fraction(3, 2), "sqrt(3/2) check")
    sqrt3_half = Fraction(867, 1000)
    req(sqrt3_half ** 2 > Fraction(3, 4), "sqrt(3)/2 check")
    c_m1 = Fraction(2)
    c_m2 = Fraction(447, 100)
    req(c_m2 ** 2 >= c_s[0] ** 2 + 3 * (c_s[1] ** 2 + c_s[2] ** 2 + c_s[3] ** 2), "C_M2 bound")
    cb_ub = (Fraction(1), Fraction(1291, 1000), Fraction(1291, 1000), Fraction(1291, 1000))
    cb2_ex = (Fraction(1), Fraction(5, 3), Fraction(5, 3), Fraction(5, 3))
    cd_ub = (Fraction(1), Fraction(1155, 1000), Fraction(1155, 1000), Fraction(1155, 1000))
    cd2_ex = (Fraction(1), Fraction(4, 3), Fraction(4, 3), Fraction(4, 3))
    for x in range(4):
        req(cb_ub[x] ** 2 >= cb2_ex[x] and cd_ub[x] ** 2 >= cd2_ex[x], "cb/cd check")

    ce01_ub = [rat_sqrt_ub((c_e01_u[x][0] ** 2 + c_e01_u[x][1] ** 2) / (N0[x] * N1[x]), 1000) for x in range(4)]
    eps3_c = Fraction(0)
    for x in range(4):
        de = cd_ub[x] + c_e11[x] * rho
        m_low = MU[x] - de * rho
        req(m_low > 0, "positive 2x2 denominator failed")
        schur_c = (cb2_ex[x] * de + MU[x] * (2 * cb_ub[x] * ce01_ub[x] + ce01_ub[x] ** 2 * rho)) / (MU[x] * m_low)
        r3_c = (1 + rho * Fraction(1, 2)) * h0_op + 2 * c_m1 + 2 * c_m2
        if schur_c + r3_c > eps3_c:
            eps3_c = schur_c + r3_c

    q_c = c_trm2 + 3 * eps3_c * rho + sqrt_3_2
    q_m = c_m1 + c_m2 * rho
    denom_d = 1 - q_m * 4 * rho
    req(denom_d > 0, "D contraction denominator failed")
    q_over_r = (q_c * rho) / denom_d
    s_low = 1 - (rho ** 2) * Fraction(1, 4)
    kg_low = s_low - sqrt3_half * rho
    req(kg_low > 0, "K_g lower bound failed")
    req(576 * (q_over_r ** 2) < lam_bound * (kg_low ** 2), "Main Hesse contraction inequality failed")

    if check_unaligned:
        dP = Fraction(749, 100000)
        req(9 * (dP ** 2) / (2 - (dP ** 2) * Fraction(1, 2)) <= rho ** 2, "projector radius check")
        d0 = Fraction(1, 1000)
        v0_sq = 3 * (d0 ** 2) / (2 - (d0 ** 2) * Fraction(1, 2))
        s1 = Fraction(17321, 10000000)
        req(s1 ** 2 >= 2 * v0_sq, "v0 alignment check")
        d1 = d0 + s1
        vu_sq = (d1 ** 2) / (2 - (d1 ** 2) * Fraction(1, 2))
        vu_ub = Fraction(19320, 10000000)
        req(vu_ub ** 2 >= vu_sq, "vu alignment check")
        inv_s3_low = Fraction(57735, 100000)
        req(3 * (inv_s3_low ** 2) < 1 and inv_s3_low > vu_ub, "inv_s3_low check")
        phi_ub = vu_ub / (inv_s3_low - vu_ub)
        sqrt2_ub = Fraction(141422, 100000)
        req(sqrt2_ub ** 2 > 2 and d1 + sqrt2_ub * phi_ub <= dP, "unaligned projector bound failed")
    return True


def build_torus_bounds_exact(obj, rho_torus, seed_Q):
    """Zero-float exact Q(sqrt(3)) LDL^T bounds on the 4D Haagerup torus (containing 2D 1-axis F_3)."""
    Qs, Qe01r, Qe01i, Qe11 = seed_Q
    B8, W8 = obj["B8"], obj["W8"]
    V0, N0, V1, N1, MU = obj["V0"], obj["N0"], obj["V1"], obj["N1"], obj["MU"]
    M1_cols, COMMS_HK = obj["M1_cols"], obj["COMMS_HK"]
    orbit, L_full = obj["orbit"], obj["L_full"]

    D1 = ((C3(Fraction(-1, 3)), CZ, CZ), (CZ, C3(Fraction(2, 3)), CZ), (CZ, CZ, C3(Fraction(-1, 3))))
    D2 = ((C3(Fraction(-1, 3)), CZ, CZ), (CZ, C3(Fraction(-1, 3)), CZ), (CZ, CZ, C3(Fraction(2, 3))))
    req(D1 == madd(mscale(Fraction(-1, 2), B8[0]), mscale(Fraction(1, 6), B8[1])), "D1 check")
    req(D2 == mscale(Fraction(-1, 3), B8[1]), "D2 check")

    L_T = []
    for row in L_full:
        r_t = list(row[:8])
        for bx in (2, 3):
            off = 8 + 8 * bx
            r_t.append(row[off + 0] * Fraction(-1, 2) + row[off + 1] * Fraction(1, 6))
            r_t.append(row[off + 1] * Fraction(-1, 3))
        L_T.append(r_t)

    def cert_max_eig4(Q, abs_mode=False):
        def ok(num):
            val = R3(Fraction(num, 500))
            Mp = [[(val if i == j else RZ) - Q[i][j] for j in range(4)] for i in range(4)]
            if not check_pd(Mp, strict=True):
                return False
            if abs_mode:
                Mn = [[(val if i == j else RZ) + Q[i][j] for j in range(4)] for i in range(4)]
                if not check_pd(Mn, strict=True):
                    return False
            return True
        if not abs_mode and ok(0):
            return Fraction(0)
        # Pure integer upper bound via Gershgorin / Frobenius norm^2
        fn2 = sum((Q[i][j] * Q[i][j] for i in range(4) for j in range(4)), RZ).upper_frac(100)
        hi_n = max(1, int(rat_sqrt_ub(fn2, 500) * 500) + 2)
        while not ok(hi_n):
            hi_n *= 2
        lo_n = 0
        while lo_n + 1 < hi_n:
            mid = (lo_n + hi_n) // 2
            if ok(mid):
                hi_n = mid
            else:
                lo_n = mid
        return Fraction(hi_n, 500)

    def pull4(Q32, T):
        nz_cols = [[(r, T[r][j]) for r in range(32) if not T[r][j].is_zero()] for j in range(4)]
        QT = [[RZ] * 4 for _ in range(32)]
        for j in range(4):
            nz = nz_cols[j]
            for r in range(32):
                qr = Q32[r]
                s = RZ
                for c, tc in nz:
                    qc = qr[c]
                    if not qc.is_zero():
                        s = s + qc * tc
                QT[r][j] = s
        out = [[RZ] * 4 for _ in range(4)]
        for i in range(4):
            nzi = nz_cols[i]
            for j in range(i, 4):
                s = RZ
                for r, tr in nzi:
                    v = QT[r][j]
                    if not v.is_zero():
                        s = s + tr * v
                out[i][j] = out[j][i] = s
        return out

    Qtr32 = [[Qs[0][i][j] + Qs[1][i][j] + Qs[2][i][j] + Qs[3][i][j] for j in range(32)] for i in range(32)]
    sqrt2_ub = Fraction(1415, 1000)
    sqrt2_div3_ub = Fraction(472, 1000)
    req(sqrt2_ub ** 2 > 2 and 9 * (sqrt2_div3_ub ** 2) > 2, "sqrt2 bounds")

    K_gens = ((2, D1), (2, D2), (3, D1), (3, D2))
    qc_vec = []
    qm_vec = []
    for tup, Ug, ng, pg in orbit:
        Uadj = madj(Ug)
        inv_ng = Fraction(1, ng)
        T = [[RZ] * 4 for _ in range(32)]
        Mj = []
        for j, (bx, Dmat) in enumerate(K_gens):
            sx = pg.index(bx)
            Dt = mscale(inv_ng, mm(mm(Uadj, Dmat), Ug))
            mat_m = ((CZ, CZ, CZ), (CZ, CZ, CZ), (CZ, CZ, CZ))
            for a in range(8):
                v = mtr_prod(Dt, B8[a])
                req(v.im.is_zero(), "Dt proj imaginary")
                coeff = v.re * (Fraction(1) / W8[a])
                T[8 * sx + a][j] = coeff
                if not coeff.is_zero():
                    mat_m = madd(mat_m, mscale(coeff, M1_cols[8 * sx + a]))
            Mj.append(mat_m)

        Gm1 = [[RZ] * 4 for _ in range(4)]
        Gm1_0 = [[RZ] * 4 for _ in range(4)]
        trs = [mtr(Mj[j]).re for j in range(4)]
        for i in range(4):
            for j in range(i, 4):
                v = mtr_prod(Mj[i], Mj[j])
                req(v.im.is_zero(), "Gm1 imaginary")
                Gm1[i][j] = Gm1[j][i] = v.re
                Gm1_0[i][j] = Gm1_0[j][i] = v.re - trs[i] * trs[j] * Fraction(1, 3)
        c_m1 = rat_sqrt_ub(cert_max_eig4(Gm1), 500)
        c_m1_0 = rat_sqrt_ub(cert_max_eig4(Gm1_0), 500)
        c_tr = cert_max_eig4(pull4(Qtr32, T))
        cs = [cert_max_eig4(pull4(Qs[x], T), abs_mode=True) for x in range(4)]
        c_m2 = rat_sqrt_ub(cs[0] ** 2 + 3 * (cs[1] ** 2 + cs[2] ** 2 + cs[3] ** 2), 500)

        Hg = tup[0]
        hoff_sq = sum((Hg[i][j].norm2() for i in D3 for j in D3 if i != j), RZ)
        h_off = rat_sqrt_ub(hoff_sq.upper_frac(10000), 500)

        eps3 = Fraction(0)
        for x in range(4):
            br_v = [RZ] * 4
            bi_v = [RZ] * 4
            d_v = [RZ] * 4
            for j in range(4):
                tm = Mj[j]
                for a in range(8):
                    tc = T[8 * x + a][j]
                    if not tc.is_zero():
                        tm = madd(tm, mscale(tc, COMMS_HK[a]))
                qb = vquad(tm, V0[x], V1[x])
                br_v[j], bi_v[j] = qb.re, qb.im
                qd = vquad(tm, V1[x], V1[x])
                req(qd.im.is_zero(), "qd imaginary")
                d_v[j] = qd.re * (Fraction(1) / N1[x])
            inv_n01 = Fraction(1) / (N0[x] * N1[x])
            g00 = sum((br_v[j] * br_v[j] for j in range(4)), RZ) * inv_n01
            g11 = sum((bi_v[j] * bi_v[j] for j in range(4)), RZ) * inv_n01
            g01 = sum((br_v[j] * bi_v[j] for j in range(4)), RZ) * inv_n01

            def ok2(num):
                v = R3(Fraction(num, 500))
                return check_pd([[v - g00, -g01], [-g01, v - g11]], strict=True)

            hi2 = max(1, int((g00 + g11).upper_frac(500) * 500) + 2)
            while not ok2(hi2):
                hi2 *= 2
            lo2 = 0
            while lo2 + 1 < hi2:
                m2 = (lo2 + hi2) // 2
                if ok2(m2):
                    hi2 = m2
                else:
                    lo2 = m2
            cb2 = Fraction(hi2, 500)
            cb = rat_sqrt_ub(cb2, 500)
            cd2_r3 = sum((d_v[j] * d_v[j] for j in range(4)), RZ)
            cd = rat_sqrt_ub(cd2_r3.upper_frac(10000), 500)

            er = cert_max_eig4(pull4(Qe01r[x], T), abs_mode=True)
            ei = cert_max_eig4(pull4(Qe01i[x], T), abs_mode=True)
            ce01 = rat_sqrt_ub((er ** 2 + ei ** 2) * inv_n01, 500)
            ce11 = cert_max_eig4(pull4(Qe11[x], T), abs_mode=True)

            de = cd + ce11 * rho_torus
            m_low = MU[x] - de * rho_torus
            req(m_low > 0, "torus 2x2 denominator failed")
            sc = (cb2 * de + MU[x] * (2 * cb * ce01 + ce01 ** 2 * rho_torus)) / (MU[x] * m_low)
            r3 = (sqrt2_div3_ub * h_off + c_m1_0 + sqrt2_ub * c_m2) if pg[x] in (2, 3) else Fraction(0)
            if sc + r3 > eps3:
                eps3 = sc + r3

        qc_vec.append(c_tr + 3 * eps3 * rho_torus)
        qm_vec.append(c_m1 + c_m2 * rho_torus)
    return L_T, qc_vec, qm_vec


def verify_torus_lp_ball(L_T, qc_vec, qm_vec, rho_torus, W8, bases_dict):
    dc_sq = RZ
    dm_sq = RZ
    for j in range(8):
        wc = RZ
        wm = RZ
        for sgn in (-1, 1):
            idx = bases_dict[(j, sgn)]
            req(len(idx) == len(set(idx)) and all(0 <= i < 72 for i in idx), "valid LP basis indices")
            A = [[L_T[i][r] for i in idx] for r in range(12)]
            rhs = [R3(sgn) if r == j else RZ for r in range(12)]
            y = solve_overdet_r3(A, rhs)
            req(all(yk >= RZ for yk in y), "nonnegative LP dual failed")
            for r in range(12):
                req(sum((L_T[idx[c]][r] * y[c] for c in range(len(idx))), RZ) == rhs[r], "LP dual equality failed")
            vc = sum((y[c] * qc_vec[idx[c]] for c in range(len(idx))), RZ)
            vm = sum((y[c] * qm_vec[idx[c]] for c in range(len(idx))), RZ)
            if vc > wc:
                wc = vc
            if vm > wm:
                wm = vm
        dc_sq = dc_sq + wc * wc * W8[j]
        dm_sq = dm_sq + wm * wm * W8[j]

    Dc = rat_sqrt_ub(dc_sq.upper_frac(10000), 10000)
    Dm = rat_sqrt_ub(dm_sq.upper_frac(10000), 10000)
    req(R3(Dc * Dc) >= dc_sq and R3(Dm * Dm) >= dm_sq, "Dc/Dm bounds")
    denom = 1 - Dm * rho_torus
    req(denom > 0, "torus D contraction failed")
    d_over_r = (Dc * rho_torus) / denom

    tk_sq = RZ
    for j in range(8, 12):
        wt = RZ
        for sgn in (-1, 1):
            idx = bases_dict[(j, sgn)]
            req(len(idx) == len(set(idx)) and all(0 <= i < 72 for i in idx), "valid LP basis indices")
            A = [[L_T[i][r] for i in idx] for r in range(12)]
            rhs = [R3(sgn) if r == j else RZ for r in range(12)]
            y = solve_overdet_r3(A, rhs)
            req(all(yk >= RZ for yk in y), "nonnegative LP dual failed")
            for r in range(12):
                req(sum((L_T[idx[c]][r] * y[c] for c in range(len(idx))), RZ) == rhs[r], "LP dual equality failed")
            val = sum((y[c] * (qc_vec[idx[c]] + qm_vec[idx[c]] * d_over_r) for c in range(len(idx))), RZ)
            if val > wt:
                wt = val
        tk_sq = tk_sq + wt * wt

    req(tk_sq * (rho_torus ** 2) < RO, "Theorem M5c torus contraction inequality failed")
    return Dc, Dm, tk_sq


def build_two_axis_subspaces(obj):
    """Build exact Q(sqrt(3)) tangent subspaces:
      - cols_4U (4D H_3_0(U), fixed Hesse phases, zero commutator error)
      - cols_8D (8D F(U, D_1, D_2) two-axis manifold)
      - cols_16D (16D full canonical gauge containing all of F(U, D_1, D_2))
    Also verifies global diagonal phase shifts (0, C_err, C_err, C_err) lie identically in ker(L_K)."""
    BASES, B8, W8, L_full = obj["BASES"], obj["B8"], obj["W8"], obj["L_full"]

    # Check global diagonal phase symmetry ker(L_K) == 0 on (0, B8[a], B8[a], B8[a]) for a in {0, 1}!
    for diag_a in (0, 1):
        for row in L_full:
            s = row[8 + 8 + diag_a] + row[8 + 16 + diag_a] + row[8 + 24 + diag_a]
            req(s.is_zero(), f"Global diagonal B8[{diag_a}] not in ker(L_K)")

    # 4D gauge-fixed K_U subspace
    C_U = [[vquad(B8[a], BASES[1][j], BASES[1][j]).re for a in range(8)] for j in (0, 1)]
    u1 = (CO, CO, CO)
    C_U += [[mv(B8[a], u1)[j].re - mv(B8[a], u1)[0].re for a in range(8)] for j in (1, 2)]
    U_cols, urk = nullspace_r3(C_U)
    req(urk == 4 and len(U_cols) == 4, "4D K_U gauge nullspace dim != 4")

    def conj_diag_coords(D_diag, coeffs8):
        H = [[CZ] * 3 for _ in range(3)]
        for a in range(8):
            if coeffs8[a].is_zero():
                continue
            for r in range(3):
                for c in range(3):
                    H[r][c] = H[r][c] + B8[a][r][c] * coeffs8[a]
        H2 = tuple(tuple(D_diag[r] * H[r][c] * D_diag[c].conj() for c in range(3)) for r in range(3))
        out = []
        for a in range(8):
            v = mtr_prod(H2, B8[a])
            req(v.im.is_zero(), "conj_diag imaginary")
            out.append(v.re * (Fraction(1) / W8[a]))
        return out

    D1H, D2H = (CO, CO, W), (CO, CO, W2)
    cols_4U = [[RZ] * 8 + list(u) + list(conj_diag_coords(D1H, u)) + list(conj_diag_coords(D2H, u)) for u in U_cols]
    cols_8D = list(cols_4U)
    for x_idx in (2, 3):
        for a in (0, 1):
            col = [RZ] * 32
            col[8 * x_idx + a] = RO
            cols_8D.append(col)

    # Full 16D canonical gauge subspace
    C_rows = []
    for a in range(8):
        row = [RZ] * 32
        row[a] = RO
        C_rows.append(row)
    for x in (1, 2, 3):
        bx = BASES[x]
        for j in (0, 1):
            row = [RZ] * 32
            for a in range(8):
                row[8 * x + a] = vquad(B8[a], bx[j], bx[j]).re
            C_rows.append(row)
    for j in (1, 2):
        row = [RZ] * 32
        for a in range(8):
            hu = mv(B8[a], u1)
            row[8 + a] = hu[j].re - hu[0].re
        C_rows.append(row)
    cols_16D, crk = nullspace_r3(C_rows)
    req(crk == 16 and len(cols_16D) == 16, "16D canonical gauge dim != 16")
    return cols_4U, cols_8D, cols_16D


# ==============================================================================
# [6/7] Numerical Results Reconciliation (Zero-Float Fraction Parser)
# ==============================================================================
def verify_numerical_results(base_dir):
    scan_path = os.path.join(base_dir, "results", "scan_8d_viability_r11.json")
    cov_path = os.path.join(base_dir, "results", "pullback_coverage_t4_r11.json")
    scan = strict_load_summary_file(scan_path)
    cov = strict_load_summary_file(cov_path)

    req_keys(scan, {"hesse_positive_control", "modes", "total_runs", "total_alarms", "global_best_nonhesse_tauW"}, "scan_8d")
    hpc = scan["hesse_positive_control"]
    req(hpc["mub_defect"] < Fraction(1, 10**12), "Hesse positive control MUB defect too large")
    req(hpc["sep"] == Fraction(2), "Hesse positive control sep != 2")
    req(len(scan["modes"]) == 9, "Expected 9 scan strata")
    sum_runs = sum(req_int(m["runs"], "runs") for m in scan["modes"])
    sum_alarms = sum(req_int(m["alarms"], "alarms") for m in scan["modes"])
    req(sum_runs == req_int(scan["total_runs"], "total_runs") == 788, "total_runs != 788")
    req(sum_alarms == req_int(scan["total_alarms"], "total_alarms") == 0, "total_alarms != 0")
    min_tw = min(m["best_nonhesse_tauW"] for m in scan["modes"])
    req(min_tw == scan["global_best_nonhesse_tauW"] and min_tw > Fraction(8, 1000), "global_best_nonhesse_tauW mismatch")

    req_keys(cov, {
        "schema", "seed", "n_samples_analytic", "n_samples_exact_dykstra",
        "exact_3word_pullback_I33_killed", "exact_3word_pullback_I33_pct",
        "explicit_M2d_linear_kappa_I33_killed", "explicit_M2d_linear_kappa_I33_pct",
        "explicit_M2d_linear_kappa_allstate_killed", "explicit_M2d_linear_kappa_allstate_pct",
        "explicit_M2e_rank1_I33_killed", "explicit_M2e_rank1_I33_pct",
        "explicit_M2e_rank1_allstate_killed", "explicit_M2e_rank1_allstate_pct",
        "all_3_relative_arcs_lt_pi_count", "all_3_relative_arcs_lt_pi_pct",
        "one_axis_open_semicircle_exact_fraction",
    }, "pullback_coverage")
    req(cov["n_samples_analytic"] == 3000 and cov["n_samples_exact_dykstra"] == 600, "coverage sample counts")
    req(cov["one_axis_open_semicircle_exact_fraction"] == "3/4", "1-axis semicircle fraction")
    return scan_path, cov_path


# ==============================================================================
# [7/7] 43 Non-Vacuous Hostile Negative Controls (Routed Through Real Verifiers)
# ==============================================================================
def expect_reject(fn, label, must_contain=None):
    try:
        fn()
    except CertError as err:
        if must_contain is not None and must_contain not in str(err):
            raise CertError(f"NC {label}: wrong rejection message {str(err)!r} (expected {must_contain!r})")
        return
    raise CertError(f"NC {label}: unexpectedly PASSED")


def run_negative_controls(cert_2d, cert_mixed, obj, cols_4U, cols_8D, cols_16D,
                          c_trm2, c_s, c_e01_u, c_e11, L_T, qc_B, qm_B):
    nc = 0

    # --- NC01-NC07: Strict JSON & strict int parser traps ---
    expect_reject(lambda: strict_loads_exact('{"a": 1, "a": 2}'), "NC01_dup_key", "Duplicate")
    nc += 1
    expect_reject(lambda: strict_loads_exact('{"a": 1.5}'), "NC02_float_cert", "Float literal")
    nc += 1
    expect_reject(lambda: strict_loads_exact('{"a": NaN}'), "NC03_NaN", "Non-finite")
    nc += 1
    expect_reject(lambda: strict_loads_exact('{"a": Infinity}'), "NC04_Inf", "Non-finite")
    nc += 1
    expect_reject(lambda: req_int(True, "x"), "NC05_bool_as_int", "strict int")
    nc += 1
    expect_reject(lambda: req_int(None, "x"), "NC06_None_as_int", "strict int")
    nc += 1
    expect_reject(lambda: req_int("3", "x"), "NC07_str_as_int", "strict int")
    nc += 1

    # --- NC08-NC13: Exact Q(sqrt(3)) & Z[i,sqrt(3)] PD/Sylvester traps ---
    # Positive baseline: diag(1, 1) passes q12_is_pd_2x2 and check_pd
    req(q12_is_pd_2x2([[Q12_1, Q12_0], [Q12_0, Q12_1]]), "baseline 2x2 PD")
    req(not q12_is_pd_2x2([[Q12_1, Q12_1], [Q12_1, Q12_1]]), "NC08_singular_2x2")
    nc += 1
    req(not q12_is_pd_2x2([[(-1, 0, 0, 0), Q12_0], [Q12_0, (-1, 0, 0, 0)]]), "NC09_negdef_2x2")
    nc += 1
    req(not q12_is_pd_2x2([[Q12_1, Q12_I], [Q12_I, Q12_1]]), "NC10_nonherm_2x2")
    nc += 1
    # 3x3 Sylvester trap: M00>0, det2>0, det3<0
    req(not q12_is_pd_3x3([
        [Q12_1, Q12_0, Q12_0],
        [Q12_0, Q12_1, Q12_0],
        [Q12_0, Q12_0, (-1, 0, 0, 0)],
    ]), "NC11_indef_3x3")
    nc += 1
    # Irrational boundary trap in Q(sqrt(3)): 7 - 4*sqrt(3) > 0 vs 7 - 5*sqrt(3) < 0
    req(check_pd([[R3(7, -4)]], strict=True), "baseline R3 positive")
    req(not check_pd([[R3(7, -5)]], strict=True), "NC12_r3_neg_pivot")
    nc += 1
    req(not check_pd([[RO, RO], [RO, RO]], strict=True), "NC13_r3_zero_det_strict")
    nc += 1

    # --- NC14-NC20: Theorem M2 explicit dual & closed-form 4D region tampers ---
    # Positive baseline: default verify_theorem_m2_explicit_duals() passes
    verify_theorem_m2_explicit_duals()
    expect_reject(lambda: verify_theorem_m2_explicit_duals(check_m2c_sign=-1),
                  "NC14_M2c_flipped_sign", "open-semicircle")
    nc += 1
    expect_reject(lambda: verify_theorem_m2_explicit_duals(box30_A=Fraction(1, 2), box30_K=Fraction(29, 20)),
                  "NC15_M2d_box30_det_fail", "box30: det")
    nc += 1
    expect_reject(lambda: verify_theorem_m2_explicit_duals(box30_A=Fraction(1, 2), box30_K=Fraction(13, 10)),
                  "NC16_M2d_box30_allstate_fail", "all-state")
    nc += 1
    expect_reject(lambda: verify_theorem_m2_explicit_duals(hex36_A=Fraction(2, 5), hex36_K=Fraction(13, 10)),
                  "NC17_M2d_hex36_det_zero", "hex36: det")
    nc += 1
    expect_reject(lambda: verify_theorem_m2_explicit_duals(hex36_A=Fraction(2, 5), hex36_K=Fraction(6, 5)),
                  "NC18_M2d_hex36_allstate_fail", "hex36: all-state")
    nc += 1
    expect_reject(lambda: verify_theorem_m2_explicit_duals(hex45_A=Fraction(1, 2), hex45_K=Fraction(1, 1)),
                  "NC19_M2d_hex45_tr_zero", "trace")
    nc += 1
    expect_reject(lambda: verify_theorem_m2_explicit_duals(r1_cos_rho=Fraction(86, 100)),
                  "NC20_M2e_rank1_box_too_wide", "mu0 + 2*mu1")
    nc += 1

    # --- NC21-NC27: Theorem M3 2D 1-axis F_3 cert tampers ---
    # Positive baseline already verified; mutate deep copies of cert_2d!
    def find_first_leaf(node, want_tag):
        if node[0] == want_tag:
            return node
        if node[0] == "S":
            r = find_first_leaf(node[2], want_tag)
            return r if r is not None else find_first_leaf(node[3], want_tag)
        return None

    c21 = copy.deepcopy(cert_2d)
    d_node = find_first_leaf(c21["tree"], "D")
    d_node[:] = ["X"]  # forge X leaf on a box intersecting T_0!
    expect_reject(lambda: verify_1axis_f3_2d_cert(c21), "NC21_2d_forged_X", "overlaps T_0")
    nc += 1

    c22 = copy.deepcopy(cert_2d)
    d_node = find_first_leaf(c22["tree"], "D")
    d_node[:] = ["H"]  # forge H leaf outside Hesse ball!
    expect_reject(lambda: verify_1axis_f3_2d_cert(c22), "NC22_2d_forged_H", "outside certified Hesse ball")
    nc += 1

    c23 = copy.deepcopy(cert_2d)
    d_node = find_first_leaf(c23["tree"], "D")
    d_node[1][0][1][0] -= 500000  # destroy 2x2 PD of first dual
    expect_reject(lambda: verify_1axis_f3_2d_cert(c23), "NC23_2d_dual_not_PD", "failed")
    nc += 1

    c24 = copy.deepcopy(cert_2d)
    d_node = find_first_leaf(c24["tree"], "D")
    d_node[1][0][1][0] += 500000  # flip diagonal sum positive
    d_node[1][0][1][1] += 500000
    d_node[1][0][1][2] += 500000
    expect_reject(lambda: verify_1axis_f3_2d_cert(c24), "NC24_2d_pos_diag_sum", "not strictly negative")
    nc += 1

    c25 = copy.deepcopy(cert_2d)
    c25["hesse_r2_num"] = 8  # exceeds certified 7/100 bound!
    expect_reject(lambda: verify_1axis_f3_2d_cert(c25), "NC25_2d_oversized_hesse_ball", "exceeds")
    nc += 1

    c26 = copy.deepcopy(cert_2d)
    c26["root_box"][0] = [0, 1, 4]  # tampered root box
    expect_reject(lambda: verify_1axis_f3_2d_cert(c26), "NC26_2d_bad_root_box", "root_box")
    nc += 1

    c27 = copy.deepcopy(cert_2d)
    d_node = find_first_leaf(c27["tree"], "D")
    d_node[1][0][0][1] = 1  # violate w[1] == 0 Z-orbit canonical form
    expect_reject(lambda: verify_1axis_f3_2d_cert(c27), "NC27_2d_bad_word_canon", "word out of range")
    nc += 1

    # --- NC28-NC34: Theorem M4 obstruction & mixed-column Farkas tampers ---
    v_h31 = [(Q12_2, Q12_2, Q12_2), (Q12_2, Q12_2W, Q12_2W2), (Q12_2, Q12_2W2, Q12_2W)]
    b_h31 = [(v_h31[1], v_h31[2]), (v_h31[0], v_h31[2]), (v_h31[0], v_h31[1])]
    q_h31 = [[[Q12_1, Q12_0], [Q12_0, Q12_1]]] * 3
    # Positive baseline
    verify_obstruction_case("H_3_1_pos", v_h31, b_h31, q_h31, 24)
    # NC28: degenerate plane triple (duplicate v1) -> rank < 9!
    expect_reject(
        lambda: verify_obstruction_case("NC28", [v_h31[0], v_h31[0], v_h31[2]], [b_h31[0], b_h31[0], b_h31[2]], q_h31, 24),
        "NC28_obs_wrong_sum", "!=",
    )
    nc += 1
    # NC29: non-PD interior Q_r (det = 0)
    expect_reject(
        lambda: verify_obstruction_case("NC29", v_h31, b_h31, [[[Q12_1, Q12_0], [Q12_0, Q12_0]], q_h31[1], q_h31[2]], 24),
        "NC29_obs_non_PD_Q", "strictly 2x2 PD",
    )
    nc += 1
    # NC30: basis vector not orthogonal to v_r
    expect_reject(
        lambda: verify_obstruction_case("NC30", v_h31, [(v_h31[0], v_h31[2]), b_h31[1], b_h31[2]], q_h31, 24),
        "NC30_obs_nonperp_basis", "not perp",
    )
    nc += 1
    # NC31: degenerate 3-basis config twoaxis_w_w at F_3 rejected by pairwise distinctness!
    expect_reject(lambda: build_exact_bases_from_ids("F3", "2axis_w_w"),
                  "NC31_degen_twoaxis_w_w_F3", "Degenerate duplicate bases")
    nc += 1
    # NC32-NC34: mixed-column Farkas cert tampers
    cm32 = copy.deepcopy(cert_mixed["cases"][0])
    cm32["duals"][0]["h"][0] -= 100000
    expect_reject(lambda: verify_mixed_farkas_case(cm32), "NC32_mixed_2x2_PD_fail", "failed 2x2 PD")
    nc += 1
    cm33 = copy.deepcopy(cert_mixed["cases"][0])
    cm33["duals"][0]["h"][0] += 100000
    cm33["duals"][0]["h"][1] += 100000
    cm33["duals"][0]["h"][2] += 100000
    expect_reject(lambda: verify_mixed_farkas_case(cm33), "NC33_mixed_3x3_PD_fail", "not strictly 3x3 PD")
    nc += 1
    cm34 = copy.deepcopy(cert_mixed["cases"][0])
    cm34["u_id"] = "BogusU"
    expect_reject(lambda: verify_mixed_farkas_case(cm34), "NC34_mixed_unknown_U", "Unknown u_id")
    nc += 1

    # --- NC35-NC42: Theorem M5 Hesse local rigidity tampers ---
    expect_reject(lambda: verify_seed_constants(obj, Fraction(198, 100), c_s, c_e01_u, c_e11),
                  "NC35_M5_C_trM2_tight", "C_trM2")
    nc += 1
    expect_reject(lambda: verify_subspace_hesse_radius(obj, cols_4U, Fraction(601, 100), Fraction(93, 5000),
                                                       c_trm2, c_s, c_e01_u, c_e11, strict_lam=False),
                  "NC36_M5a_lam4U_over6", "L_K min eigenvalue")
    nc += 1
    expect_reject(lambda: verify_subspace_hesse_radius(obj, cols_4U, Fraction(6), Fraction(20, 1000),
                                                       c_trm2, c_s, c_e01_u, c_e11, strict_lam=False),
                  "NC37_M5a_rho4U_too_big", "Main Hesse contraction")
    nc += 1
    expect_reject(lambda: verify_subspace_hesse_radius(obj, cols_8D, Fraction(480, 100), None,
                                                       c_trm2, c_s, c_e01_u, c_e11, strict_lam=True),
                  "NC38_M5b_lam8D_over", "L_K min eigenvalue")
    nc += 1
    expect_reject(lambda: verify_subspace_hesse_radius(obj, cols_16D, Fraction(381, 100), Fraction(159, 10000),
                                                       c_trm2, c_s, c_e01_u, c_e11, strict_lam=True),
                  "NC39_M5b_lam16D_over", "L_K min eigenvalue")
    nc += 1
    expect_reject(lambda: verify_subspace_hesse_radius(obj, cols_16D, Fraction(3803, 1000), Fraction(18, 1000),
                                                       c_trm2, c_s, c_e01_u, c_e11, strict_lam=True),
                  "NC40_M5b_rho16D_too_big", "Main Hesse contraction")
    nc += 1
    expect_reject(lambda: verify_torus_lp_ball(L_T, qc_B, qm_B, Fraction(9, 100), obj["W8"], TORUS_LP_BASES),
                  "NC41_M5c_torus_rho_too_big", "Theorem M5c torus contraction")
    nc += 1
    bad_bases = dict(TORUS_LP_BASES)
    bad_bases[(8, 1)] = TORUS_LP_BASES[(8, -1)]
    expect_reject(lambda: verify_torus_lp_ball(L_T, qc_B, qm_B, Fraction(7, 100), obj["W8"], bad_bases),
                  "NC42_M5c_LP_wrong_sign", "nonnegative LP dual")
    nc += 1

    # NC43: Theorem M2b wrong r formula (tan(Delta/4) instead of tan(pi/4 - Delta/4)) rejected!
    expect_reject(lambda: verify_theorem_m2_explicit_duals(m2b_use_wrong_r=True),
                  "NC43_M2b_wrong_r_formula", "M2b cleared-denominator")
    nc += 1

    req(nc == 43, f"Expected 43 negative controls, got {nc}")
    return nc


# ==============================================================================
# Main Entrypoint (Strict CLI & Optimization Refusal)
# ==============================================================================
def main():
    if (
        (not __debug__)
        or sys.flags.optimize != 0
        or os.environ.get("PYTHONOPTIMIZE", "") not in ("", "0")
        or len(sys.argv) != 1
    ):
        sys.stderr.write(
            "ERROR: Run verify_two_axis_m4_r11.py with stock python3 (no -O, no PYTHONOPTIMIZE, no CLI args).\n"
        )
        sys.exit(2)

    t0 = time.monotonic()
    base_dir = os.path.dirname(os.path.abspath(__file__))

    # [1/7] Theorem M1
    verify_theorem_m1_pullback()
    print("[1/7] PASS Theorem M1: Universal Hadamard-Pullback Duality & Haagerup 3x3 uniqueness (exact Z-polynomials).")

    # [2/7] Theorem M2
    m2 = verify_theorem_m2_explicit_duals()
    print(
        f"[2/7] PASS Theorem M2: Exact two-axis dual families M2a-M2e (exact Z-polynomials + 4D regions: "
        f"box30 margin={m2['box30_margin']}, hex36 margin={m2['hex36_margin']}, "
        f"hex45 Tr={m2['hex45_tr']}, rank1 sum_mu={m2['r1_sum_mu']})."
    )

    # [3/7] Theorem M3
    cert_2d_path = os.path.join(base_dir, "certs", "cert_1axis_f3_2d_r11.json.gz")
    cert_2d = strict_load_exact_file(cert_2d_path)
    st_2d = verify_1axis_f3_2d_cert(cert_2d, Fraction(7, 100))
    n_titov = verify_hesse_4x12_positive_control()
    print(
        f"[3/7] PASS Theorem M3: 2D 1-axis F_3 cert ({st_2d['S']} splits, {st_2d['X']} X, {st_2d['H']} H, "
        f"{st_2d['D']} D / {st_2d['duals']} duals, vol={st_2d['vol']}, sha256={sha256_file(cert_2d_path)[:16]}) "
        f"+ live Hesse 4x12 control ({n_titov} POVMs, 0/81 uncovered)."
    )

    # [4/7] Theorem M4
    rks = verify_theorem_m4_obstructions()
    cert_mixed_path = os.path.join(base_dir, "certs", "cert_mixed_farkas_r11.json.gz")
    cert_mixed = strict_load_exact_file(cert_mixed_path)
    mc = verify_mixed_farkas_cert(cert_mixed)
    print(
        f"[4/7] PASS Theorem M4: Exact pullback obstructions (ranks={rks} over Q(sqrt(3))) "
        f"+ 6/6 mixed-column Farkas certs ({mc}, sha256={sha256_file(cert_mixed_path)[:16]})."
    )

    # [5/7] Theorem M5
    obj = build_hesse_local_objects()
    c_trm2 = Fraction(1983, 1000)
    c_s = (Fraction(81, 100), Fraction(1462, 1000), Fraction(1462, 1000), Fraction(1462, 1000))
    c_e01_u = (
        (Fraction(73, 100), Fraction(73, 100)),
        (Fraction(352, 100), Fraction(295, 100)),
        (Fraction(352, 100), Fraction(295, 100)),
        (Fraction(352, 100), Fraction(295, 100)),
    )
    c_e11 = (Fraction(1675, 1000), Fraction(147, 100), Fraction(147, 100), Fraction(147, 100))
    seed_Q = verify_seed_constants(obj, c_trm2, c_s, c_e01_u, c_e11)
    cols_4U, cols_8D, cols_16D = build_two_axis_subspaces(obj)

    # M5a: 4D H_3_0(U) exact lam_4U = 6, rho = 93/5000 (=> ||V-I||_F <= 107/10000 since 3*(107/10000)^2 < (93/5000)^2)
    rho_4U = Fraction(93, 5000)
    req(3 * (Fraction(107, 10000) ** 2) <= rho_4U ** 2, "4D H_3_0(U) V-I radius check")
    verify_subspace_hesse_radius(obj, cols_4U, Fraction(6), rho_4U, c_trm2, c_s, c_e01_u, c_e11, strict_lam=False)

    # M5b: Full 8D tangent spectrum lam_8D >= 4789/1000 + 16D canonical gauge rho = 159/10000 + unaligned 1/1000
    verify_subspace_hesse_radius(obj, cols_8D, Fraction(4789, 1000), None, c_trm2, c_s, c_e01_u, c_e11, strict_lam=True)
    verify_subspace_hesse_radius(
        obj, cols_16D, Fraction(3803, 1000), Fraction(159, 10000),
        c_trm2, c_s, c_e01_u, c_e11, strict_lam=True, check_unaligned=True,
    )

    # M5c: 4D Haagerup / 2D 1-axis F_3 ball rho = 7/100
    rho_B = Fraction(7, 100)
    L_T, qc_B, qm_B = build_torus_bounds_exact(obj, rho_B, seed_Q)
    Dc_B, Dm_B, tk_sq_B = verify_torus_lp_ball(L_T, qc_B, qm_B, rho_B, obj["W8"], TORUS_LP_BASES)
    ratio_sq_ub = (tk_sq_B * (rho_B ** 2)).upper_frac(10000)
    print(
        f"[5/7] PASS Theorem M5: Exact Q(sqrt(3)) Hesse isolation — "
        f"4D H_3_0(U) [lam=6, r<=93/5000, ||V-I||_F<=107/10000], "
        f"8D F(U,D1,D2) [lam_8D>=4789/1000, r<=159/10000, unaligned<=1/1000], "
        f"4D/2D torus [||theta||_2<=7/100, Dc={Dc_B}, Dm={Dm_B}, ratio^2<={ratio_sq_ub} < 1]."
    )

    # [6/7] Numerical Results Reconciliation
    scan_p, cov_p = verify_numerical_results(base_dir)
    print(
        f"[6/7] PASS Numerical reconciliation: 788/788 8D scan runs, 0 alarms "
        f"(scan sha256={sha256_file(scan_p)[:16]}, cov sha256={sha256_file(cov_p)[:16]})."
    )

    # [7/7] 43 Hostile Negative Controls
    nc = run_negative_controls(
        cert_2d, cert_mixed, obj, cols_4U, cols_8D, cols_16D,
        c_trm2, c_s, c_e01_u, c_e11, L_T, qc_B, qm_B,
    )
    elapsed_ms = int((time.monotonic() - t0) * 1000)
    print(f"[7/7] PASS Hostile negative controls: {nc}/{nc} rejected with exact reasons.")
    print(f"ALL CHECKS PASSED (zero floats, stock stdlib Python, {elapsed_ms} ms).")


if __name__ == "__main__":
    main()
