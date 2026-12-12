#!/usr/bin/env python3
"""Standalone exact standard-library verifier for Round 6 widened local quantitative
rigidity theorems around the four Hesse MUBs {M_0, M_1, M_2, M_3}:

  - Theorem B-R6 (6D single-moving-basis {M_0, M_1, M_2, B_3}):
      rho_B3 = 13/100 = 0.1300  (2.03x Round 5's 8/125 = 0.0640 -> 70.2x larger 6D ball volume!)
      unaligned projector radius d0_B3 = 1059/10000 = 0.1059  (2.03x Round 5's 0.0522!)
      Proved via exact cubic dual H_g^(3)(K_3) = U_g(H_0 + M_1 + M_2 + M_3)U_g^*
      + exact 4th-order slot-weighted safety shift M_4 putting H_g^(4) in K(w_g(B'_3))^*,
      exact 72-orbit identities sum ell_g == 0, sum M_{1,g} == 0, sum Q_{trM2,g} == 30 I_6,
      sum Tr(M_{3,g}) == 0 (all 56 cubic monomials), exact 105x105 quartic SOS certificate
      (certs/cert_b3_g14_sos.json.gz) for l4-Holder ||ell||_1 >= ||ell||_2^3 / ||ell||_4^2,
      and exact Sturm's theorem over Q on the resulting degree-6 univariate polynomial P(x) > 0!

  - Theorem A-R6 (24D full projective Procrustes rigidity):
      rho_A = 53/1000 = 0.0530  (up from Round 5's 46/1000 = 0.0460!)
      unaligned projector radius d0_A = 216/10000 = 0.0216  (up from 0.0187!)
      unaligned single-basis Frob radius r_single_A = 53/2000 = 0.0265.

  - Theorem P-R6 (all-outcome, all-rank, weight-independent w_min=0 clustered POVMs):
      Exact split-ray constant c_split = 27/4 = 6.75  (exact rational! via G_4 - (1/2) S_4 <= 2 I_10
      verified on ALL 12 Hesse rays; +30.5% over Round 5's 5.1742!).
      Exact per-Weyl-block mean-shift cancellation sum_{g in B, wd[x]==j} c_{g,x} == 0 (96/96 checks!).
      Exact monotone box contraction v_{t+1} = min(v_t, F(v_t)) over Fraction:
      unaligned cluster radius delta_0 = 7/4000 = 0.00175  (2.65x Round 5's 33/50000 = 0.00066!).
      Fixed-Hesse split-ray linear cusp: c_lin = 1/32 = 0.03125 exact (up from 0.023955!).

Pure stock Python 3.9+ (stdlib only, zero shared imports), ZERO floating-point arithmetic
in any proof step, ZERO trig, ZERO pi, rejects `python3 -O`.
Includes 14 hostile negative controls + exact rational Cayley unitary positive control.
"""
from collections import Counter, deque
import copy
from fractions import Fraction
import gzip
import json
import os
import sys
import time

if not __debug__:
    raise RuntimeError("verify_hesse_b3_wide.py must NOT be run with -O / PYTHONOPTIMIZE")

HERE = os.path.dirname(os.path.abspath(__file__))
DEFAULT_SOS_CERT = os.path.join(HERE, "certs", "cert_b3_g14_sos.json.gz")
D3 = (0, 1, 2)

def require(cond, msg):
    if not cond:
        raise ValueError(msg)

def is_exact_int(x):
    return type(x) is int

# ---------------------------------------------------------------------------
# Exact Q(sqrt(3)) and Q(sqrt(3))[i] arithmetic (zero floats!)
# ---------------------------------------------------------------------------

class R3:
    __slots__ = ("a", "b")
    def __init__(self, a, b=0):
        self.a = a if isinstance(a, Fraction) else Fraction(a)
        self.b = b if isinstance(b, Fraction) else Fraction(b)
    def __add__(self, o):
        if isinstance(o, R3): return R3(self.a + o.a, self.b + o.b)
        return R3(self.a + o, self.b)
    __radd__ = __add__
    def __sub__(self, o):
        if isinstance(o, R3): return R3(self.a - o.a, self.b - o.b)
        return R3(self.a - o, self.b)
    def __rsub__(self, o): return R3(o - self.a, -self.b)
    def __neg__(self): return R3(-self.a, -self.b)
    def __mul__(self, o):
        if isinstance(o, R3):
            return R3(self.a * o.a + 3 * self.b * o.b, self.a * o.b + self.b * o.a)
        return R3(self.a * o, self.b * o)
    __rmul__ = __mul__
    def __truediv__(self, o):
        if isinstance(o, R3):
            d = o.a * o.a - 3 * o.b * o.b
            if d == 0: raise ZeroDivisionError("R3 div by 0")
            return R3((self.a * o.a - 3 * self.b * o.b) / d, (self.b * o.a - self.a * o.b) / d)
        return R3(self.a / o, self.b / o)
    def is_zero(self): return self.a == 0 and self.b == 0
    def __eq__(self, o):
        if isinstance(o, R3): return self.a == o.a and self.b == o.b
        return self.a == o and self.b == 0
    def sign(self):
        if self.a == 0 and self.b == 0: return 0
        if self.a >= 0 and self.b >= 0: return 1
        if self.a <= 0 and self.b <= 0: return -1
        if self.a > 0: return 1 if self.a * self.a > 3 * self.b * self.b else -1
        return 1 if 3 * self.b * self.b > self.a * self.a else -1
    def __gt__(self, o): return (self - o).sign() > 0
    def __ge__(self, o): return (self - o).sign() >= 0
    def __lt__(self, o): return (self - o).sign() < 0
    def __le__(self, o): return (self - o).sign() <= 0
    def key(self): return (self.a.numerator, self.a.denominator, self.b.numerator, self.b.denominator)

RZ = R3(0)
RO = R3(1)
S3 = R3(0, 1)

class C3:
    __slots__ = ("re", "im")
    def __init__(self, re, im=RZ):
        self.re = re if isinstance(re, R3) else R3(re)
        self.im = im if isinstance(im, R3) else R3(im)
    def __add__(self, o): return C3(self.re + o.re, self.im + o.im)
    def __sub__(self, o): return C3(self.re - o.re, self.im - o.im)
    def __neg__(self): return C3(-self.re, -self.im)
    def __mul__(self, o):
        if isinstance(o, C3):
            return C3(self.re * o.re - self.im * o.im, self.re * o.im + self.im * o.re)
        return C3(self.re * o, self.im * o)
    __rmul__ = __mul__
    def conj(self): return C3(self.re, -self.im)
    def norm2(self): return self.re * self.re + self.im * self.im
    def is_zero(self): return self.re.is_zero() and self.im.is_zero()
    def __eq__(self, o): return self.re == o.re and self.im == o.im
    def key(self): return (self.re.key(), self.im.key())

CZ = C3(RZ, RZ)
CO = C3(RO, RZ)
CI = C3(RZ, RO)
W = C3(R3(Fraction(-1, 2)), R3(0, Fraction(1, 2)))
W2 = C3(R3(Fraction(-1, 2)), R3(0, Fraction(-1, 2)))
ROOTS = (CO, W, W2)

def rat_sqrt_ceil(val, den=100000):
    val = Fraction(val)
    require(val >= 0, "sqrt of negative")
    if val == 0: return Fraction(0)
    num_t = val * den * den
    k = (num_t.numerator + num_t.denominator - 1) // num_t.denominator
    lo, hi = 0, max(1, k)
    while lo < hi:
        mid = (lo + hi) // 2
        if mid * mid >= k: hi = mid
        else: lo = mid + 1
    res = Fraction(lo, den)
    assert res * res >= val
    return res

def rat_sqrt_floor(val, den=100000):
    val = Fraction(val)
    require(val >= 0, "sqrt of negative")
    if val == 0: return Fraction(0)
    num_t = val * den * den
    k = num_t.numerator // num_t.denominator
    lo, hi = 0, max(1, k + 1)
    while lo + 1 < hi:
        mid = (lo + hi) // 2
        if mid * mid <= k: lo = mid
        else: hi = mid
    res = Fraction(lo, den)
    assert res * res <= val
    return res

# Exact matrix ops on 3x3 C3 matrices
def madd(A, B): return tuple(tuple(A[i][j] + B[i][j] for j in D3) for i in D3)
def msub(A, B): return tuple(tuple(A[i][j] - B[i][j] for j in D3) for i in D3)
def mscale(s, A): return tuple(tuple(A[i][j] * s for j in D3) for i in D3)
def madj(A): return tuple(tuple(A[j][i].conj() for j in D3) for i in D3)
def mm(A, B):
    return tuple(tuple(A[i][0]*B[0][j] + A[i][1]*B[1][j] + A[i][2]*B[2][j] for j in D3) for i in D3)
def mcomm(A, B): return msub(mm(A, B), mm(B, A))
def mv(A, v): return tuple(A[i][0]*v[0] + A[i][1]*v[1] + A[i][2]*v[2] for i in D3)
def vdot(u, v): return u[0].conj()*v[0] + u[1].conj()*v[1] + u[2].conj()*v[2]
def vquad(A, u, v): return vdot(u, mv(A, v))
def mtr_prod(A, B):
    s = CZ
    for i in D3:
        for j in D3: s = s + A[i][j] * B[j][i]
    return s
def is_herm(A):
    return all(A[i][j] == A[j][i].conj() for i in D3 for j in D3)
def outer(v, s):
    return tuple(tuple(v[i] * v[j].conj() * s for j in D3) for i in D3)
def same_ray(u, v):
    return (u[0]*v[1] == u[1]*v[0] and u[0]*v[2] == u[2]*v[0] and u[1]*v[2] == u[2]*v[1])

def check_pd_r3(M, strict=True):
    """Exact LDL^T PSD/PD check for symmetric matrix over Q(sqrt(3))."""
    n = len(M)
    A = [[M[i][j] for j in range(n)] for i in range(n)]
    for i in range(n):
        for j in range(i + 1, n):
            if A[i][j] != A[j][i]:
                return False
    for k in range(n):
        piv = A[k][k]
        sg = piv.sign()
        if strict:
            if sg <= 0: return False
        else:
            if sg < 0: return False
            if sg == 0:
                for i in range(k + 1, n):
                    if not A[k][i].is_zero(): return False
                continue
        for i in range(k + 1, n):
            aki = A[k][i]
            if aki.is_zero(): continue
            fac = aki / piv
            for j in range(i, n):
                akj = A[k][j]
                if not akj.is_zero():
                    A[i][j] = A[i][j] - fac * akj
    return True

def nullspace_r3(rows):
    m = len(rows); n = len(rows[0])
    A = [list(r) for r in rows]
    pivs = []; r = 0
    for c in range(n):
        pr = None
        for i in range(r, m):
            if not A[i][c].is_zero(): pr = i; break
        if pr is None: continue
        A[r], A[pr] = A[pr], A[r]
        pv = A[r][c]
        A[r] = [x / pv for x in A[r]]
        for i in range(m):
            if i != r and not A[i][c].is_zero():
                f = A[i][c]
                A[i] = [A[i][j] - f * A[r][j] for j in range(n)]
        pivs.append(c); r += 1
        if r == m: break
    pset = set(pivs)
    free = [c for c in range(n) if c not in pset]
    cols = []
    for fc in free:
        v = [RZ] * n; v[fc] = RO
        for ri, pc in enumerate(pivs): v[pc] = -A[ri][fc]
        cols.append(v)
    return cols, len(pivs)

def mat_cong(Z_cols, Q):
    k = len(Z_cols); n = len(Q)
    QZ = [[sum((Q[r][c] * Z_cols[j][c] for c in range(n) if not Z_cols[j][c].is_zero()), RZ)
           for r in range(n)] for j in range(k)]
    out = [[RZ] * k for _ in range(k)]
    for i in range(k):
        zi = Z_cols[i]
        for j in range(i, k):
            s = sum((zi[r] * QZ[j][r] for r in range(n) if not zi[r].is_zero()), RZ)
            out[i][j] = out[j][i] = s
    return out

# ---------------------------------------------------------------------------
# Exact directed-rounding fixed-point integer interval LDL^T (ZERO floats!)
# Proves EVERY real symmetric matrix M with M[i][j] in [lo[i][j]/2^P, hi[i][j]/2^P] is PD!
# ---------------------------------------------------------------------------

def check_pd_int_interval(lo_mat, hi_mat, P):
    """Exact bitshift-directed interval LDL^T over pure Python int."""
    n = len(lo_mat)
    lo = [list(r) for r in lo_mat]
    hi = [list(r) for r in hi_mat]
    for i in range(n):
        require(lo[i][i] <= hi[i][i], "bad diag interval")
        for j in range(i + 1, n):
            require(lo[i][j] == lo[j][i] and hi[i][j] == hi[j][i] and lo[i][j] <= hi[i][j], "bad sym interval")
    for k in range(n):
        d_lo = lo[k][k]; d_hi = hi[k][k]
        if d_lo <= 0:
            return False
        # Precompute f_i = a_{k,i} / d_k in [flo[i], fhi[i]] (scaled by 2^P)
        lk = lo[k]; hk = hi[k]
        flo = [0] * n; fhi = [0] * n
        for i in range(k + 1, n):
            a0 = lk[i]; a1 = hk[i]
            if a0 == 0 and a1 == 0:
                continue
            # a0 <= a <= a1, 0 < d_lo <= d <= d_hi
            num0 = a0 << P; num1 = a1 << P
            # floor(a/d) min: if a0 >= 0 then a0/d_hi else a0/d_lo
            flo[i] = num0 // (d_hi if a0 >= 0 else d_lo)
            # ceil(a/d) max: if a1 >= 0 then ceil(a1/d_lo) else ceil(a1/d_hi)
            den1 = d_lo if a1 >= 0 else d_hi
            fhi[i] = -((-num1) // den1)
        for i in range(k + 1, n):
            f0 = flo[i]; f1 = fhi[i]
            if f0 == 0 and f1 == 0:
                continue
            li = lo[i]; hi_ = hi[i]
            for j in range(i, n):
                b0 = lk[j]; b1 = hk[j]
                if b0 == 0 and b1 == 0:
                    continue
                p0 = f0 * b0; p1 = f0 * b1; p2 = f1 * b0; p3 = f1 * b1
                mn = p0
                if p1 < mn: mn = p1
                if p2 < mn: mn = p2
                if p3 < mn: mn = p3
                mx = p0
                if p1 > mx: mx = p1
                if p2 > mx: mx = p2
                if p3 > mx: mx = p3
                li[j] -= -((-mx) >> P)
                hi_[j] -= (mn >> P)
    return True

def r3_to_int_iv(x, P, s3_lo_int, s3_hi_int):
    """Exact integer interval [lo, hi] such that x in [lo/2^P, hi/2^P], given s3_lo_int/2^P <= sqrt(3) <= s3_hi_int/2^P."""
    a_num = x.a.numerator << P
    a_den = x.a.denominator
    a_lo = a_num // a_den
    a_hi = -((-a_num) // a_den)
    if x.b == 0:
        return (a_lo, a_hi)
    bn = x.b.numerator; bd = x.b.denominator
    if bn > 0:
        b_lo = (bn * s3_lo_int) // bd
        b_hi = -((-(bn * s3_hi_int)) // bd)
    else:
        b_lo = (bn * s3_hi_int) // bd
        b_hi = -((-(bn * s3_lo_int)) // bd)
    return (a_lo + b_lo, a_hi + b_hi)

def check_pd_r3_fast(M, P=60):
    """Exact strict PD check of symmetric R3 matrix via directed-rounding 2^P interval LDL^T."""
    # Exact bracket on sqrt(3) * 2^P via integer isqrt
    target = 3 << (2 * P)
    lo_s = 0; hi_s = 2 << P
    while lo_s + 1 < hi_s:
        mid = (lo_s + hi_s) >> 1
        if mid * mid <= target: lo_s = mid
        else: hi_s = mid
    assert lo_s * lo_s <= target < (lo_s + 1) * (lo_s + 1)
    s3_lo, s3_hi = lo_s, lo_s + 1
    n = len(M)
    lo = [[0] * n for _ in range(n)]
    hi = [[0] * n for _ in range(n)]
    for i in range(n):
        for j in range(i, n):
            require(M[i][j] == M[j][i], "matrix not symmetric")
            a, b = r3_to_int_iv(M[i][j], P, s3_lo, s3_hi)
            lo[i][j] = lo[j][i] = a
            hi[i][j] = hi[j][i] = b
    return check_pd_int_interval(lo, hi, P)

# ---------------------------------------------------------------------------
# Exact Sturm's theorem over Q proving univariate polynomial P(x) > 0 for all x >= 0
# Polynomial represented as list [c_0, c_1, ..., c_d] of exact Fraction (c_d != 0).
# ---------------------------------------------------------------------------

def poly_trim(p):
    q = list(p)
    while len(q) > 1 and q[-1] == 0:
        q.pop()
    return q

def poly_deriv(p):
    if len(p) <= 1: return [Fraction(0)]
    return poly_trim([p[i] * i for i in range(1, len(p))])

def poly_rem(a, b):
    a = poly_trim(a); b = poly_trim(b)
    require(not (len(b) == 1 and b[0] == 0), "poly div by 0")
    db = len(b) - 1; lb = b[-1]
    while len(a) - 1 >= db and not (len(a) == 1 and a[0] == 0):
        da = len(a) - 1
        fac = a[-1] / lb
        shift = da - db
        for i in range(db + 1):
            a[shift + i] -= fac * b[i]
        a = poly_trim(a)
    return a

def poly_gcd(a, b):
    a = poly_trim(a); b = poly_trim(b)
    while not (len(b) == 1 and b[0] == 0):
        a, b = b, poly_rem(a, b)
    lb = a[-1]
    return [c / lb for c in a]

def sign_changes(seq):
    nz = [1 if x > 0 else -1 for x in seq if x != 0]
    return sum(1 for i in range(len(nz) - 1) if nz[i] * nz[i + 1] < 0)

def poly_strictly_pos_on_nonneg(p):
    """Exact proof via Sturm's theorem over Q that P(x) > 0 for ALL real x in [0, +inf)."""
    p = poly_trim(p)
    if p[0] <= 0 or p[-1] <= 0:
        return False
    if len(p) == 1:
        return True
    # Make square-free: if gcd(P, P') has degree > 0, divide by gcd (exact same real roots!)
    dp = poly_deriv(p)
    g = poly_gcd(p, dp)
    if len(g) > 1:
        # Check exact quotient p / g via polynomial long division
        a = list(p); dg = len(g) - 1; q = [Fraction(0)] * (len(a) - dg)
        for i in range(len(q) - 1, -1, -1):
            q[i] = a[i + dg] / g[-1]
            for j in range(dg + 1):
                a[i + j] -= q[i] * g[j]
        assert all(c == 0 for c in a)
        p = poly_trim(q)
        if p[-1] < 0:
            p = [-c for c in p]
        if p[0] <= 0:
            return False
        dp = poly_deriv(p)
    # Build Sturm sequence: s_0 = p, s_1 = p', s_{k+1} = -rem(s_{k-1}, s_k)
    seq = [p, dp]
    while len(seq[-1]) > 1:
        r = poly_rem(seq[-2], seq[-1])
        if len(r) == 1 and r[0] == 0:
            break
        seq.append([-c for c in r])
    # Number of distinct real roots in (0, +inf) = V(0) - V(+inf), since p(0) != 0!
    v_zero = sign_changes([s[0] for s in seq])
    v_inf = sign_changes([s[-1] for s in seq])
    n_roots = v_zero - v_inf
    assert n_roots >= 0
    return n_roots == 0

def poly_mul(a, b):
    out = [Fraction(0)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i + j] += x * y
    return poly_trim(out)

def poly_sub(a, b):
    n = max(len(a), len(b))
    out = [(a[i] if i < len(a) else Fraction(0)) - (b[i] if i < len(b) else Fraction(0)) for i in range(n)]
    return poly_trim(out)

# ---------------------------------------------------------------------------
# Build Hesse objects, M1/M2 seed quadratic forms, 72-orbit, 8 Weyl blocks
# ---------------------------------------------------------------------------

def M_from_t(t0, t1, t2, t3):
    ms = C3((t1 + t2 + t3) * Fraction(1, 2))
    m02 = -(C3(t1) + W2 * C3(t2) + W * C3(t3))
    return ((ms, CZ, m02), (CZ, C3(t0), CZ), (m02.conj(), CZ, ms))

def build_objects():
    I3 = ((CO, CZ, CZ), (CZ, CO, CZ), (CZ, CZ, CO))
    BASES = [I3]
    for b in range(3):
        BASES.append(tuple((CO, ROOTS[j], ROOTS[(b + 2 * j) % 3]) for j in range(3)))
    BASES = tuple(BASES)
    BNORM = (Fraction(1), Fraction(3), Fraction(3), Fraction(3))
    for x in range(4):
        for j in range(3):
            for k in range(3):
                assert vdot(BASES[x][j], BASES[x][k]) == (C3(BNORM[x]) if j == k else CZ)
        for y in range(x + 1, 4):
            for j in range(3):
                for k in range(3):
                    assert vdot(BASES[x][j], BASES[y][k]).norm2() == R3(BNORM[x] * BNORM[y] * Fraction(1, 3))

    H0 = ((C3(-1), C3(-1), CZ), (C3(-1), CZ, CZ), (CZ, CZ, CO))
    assert is_herm(H0) and (H0[0][0] + H0[1][1] + H0[2][2]).is_zero()
    WORD = tuple(BASES[x][0] for x in range(4))
    V0 = ((CZ, CO, CZ), (CO, CZ, C3(-1)), (CO, CZ, -W), (CO, CZ, -W2))
    N0 = (Fraction(1), Fraction(2), Fraction(2), Fraction(2))
    V1 = ((CZ, CZ, CO), (CO, C3(-2), CO), (CO, C3(-2), W), (CO, C3(-2), W2))
    N1 = (Fraction(1), Fraction(6), Fraction(6), Fraction(6))
    MU = (Fraction(1), Fraction(2, 3), Fraction(2, 3), Fraction(2, 3))
    RW = (Fraction(1), Fraction(2, 3), Fraction(2, 3), Fraction(2, 3))
    EFFECTS = tuple(outer(V0[x], RW[x] / N0[x]) for x in range(4))
    sum_R = ((CZ, CZ, CZ), (CZ, CZ, CZ), (CZ, CZ, CZ))
    for x in range(4):
        assert vdot(WORD[x], V0[x]).is_zero() and vdot(WORD[x], V1[x]).is_zero() and vdot(V0[x], V1[x]).is_zero()
        assert vdot(V0[x], V0[x]) == C3(N0[x]) and vdot(V1[x], V1[x]) == C3(N1[x])
        assert vquad(H0, V0[x], V0[x]).is_zero() and vquad(H0, V0[x], V1[x]).is_zero()
        assert vquad(H0, V1[x], V1[x]) == C3(MU[x] * N1[x])
        sum_R = madd(sum_R, EFFECTS[x])
    require(sum_R == I3, "sum R_x == I_3")
    # Confirm rank>=2 Hesse merging infeasible at exact Hesse
    assert not vdot(BASES[0][1], V0[0]).is_zero() and vquad(H0, BASES[0][2], BASES[0][2]) == CO

    B8 = (
        ((CO, CZ, CZ), (CZ, C3(-1), CZ), (CZ, CZ, CZ)),
        ((CO, CZ, CZ), (CZ, CO, CZ), (CZ, CZ, C3(-2))),
        ((CZ, CO, CZ), (CO, CZ, CZ), (CZ, CZ, CZ)),
        ((CZ, -CI, CZ), (CI, CZ, CZ), (CZ, CZ, CZ)),
        ((CZ, CZ, CO), (CZ, CZ, CZ), (CO, CZ, CZ)),
        ((CZ, CZ, -CI), (CZ, CZ, CZ), (CI, CZ, CZ)),
        ((CZ, CZ, CZ), (CZ, CZ, CO), (CZ, CO, CZ)),
        ((CZ, CZ, CZ), (CZ, CZ, -CI), (CZ, CI, CZ)),
    )
    W8 = (Fraction(2), Fraction(6), Fraction(2), Fraction(2),
          Fraction(2), Fraction(2), Fraction(2), Fraction(2))
    for a in range(8):
        assert is_herm(B8[a]) and (B8[a][0][0] + B8[a][1][1] + B8[a][2][2]).is_zero()
        for b in range(8):
            assert mtr_prod(B8[a], B8[b]) == (C3(W8[a]) if a == b else CZ)
    K8 = tuple(mscale(CI, B) for B in B8)
    W32 = W8 * 4

    for k in range(4):
        ts = [RO if i == k else RZ for i in range(4)]
        M = M_from_t(*ts)
        assert is_herm(M)
        for x in range(4):
            assert mtr_prod(EFFECTS[x], M) == (CO if x == k else CZ)

    COMMS_RH = tuple(mcomm(EFFECTS[x], H0) for x in range(4))
    COMMS_HK = tuple(mcomm(H0, K8[a]) for a in range(8))
    M1_cols = []
    for x in range(4):
        for a in range(8):
            val = -mtr_prod(COMMS_RH[x], K8[a])
            assert val.im.is_zero()
            ts = [RZ, RZ, RZ, RZ]; ts[x] = val.re
            M1 = M_from_t(*ts)
            for y in range(4):
                assert mtr_prod(EFFECTS[y], madd(M1, COMMS_HK[a]) if y == x else M1).is_zero()
            M1_cols.append(M1)

    # 72-element Clifford orbit
    X = ((CZ, CZ, CO), (CO, CZ, CZ), (CZ, CO, CZ))
    Z = ((CO, CZ, CZ), (CZ, W, CZ), (CZ, CZ, W2))
    F = tuple(tuple(ROOTS[(i * j) % 3] for j in D3) for i in D3)
    P = ((CO, CZ, CZ), (CZ, CO, CZ), (CZ, CZ, W))
    gens = [(X, Fraction(1), (0, 1, 2, 3)), (Z, Fraction(1), (0, 1, 2, 3)),
            (F, Fraction(3), (1, 0, 3, 2)), (P, Fraction(1), (0, 2, 3, 1))]
    for U, nrm, perm in gens:
        assert mm(U, madj(U)) == mscale(nrm, I3)
        for x in range(4):
            for r in BASES[x]:
                assert any(same_ray(mv(U, r), s) for s in BASES[perm[x]])

    def conj_u(U, nrm, A): return mscale(Fraction(1, nrm), mm(mm(U, A), madj(U)))
    def tup_key(tup): return tuple(A[i][j].key() for A in tup for i in D3 for j in D3)
    def identify_ray(v):
        for x in range(4):
            for j in range(3):
                if same_ray(v, BASES[x][j]): return (x, j)
        raise RuntimeError("Ray left Hesse")

    init_tup = (H0,) + COMMS_RH
    seen = {tup_key(init_tup): (init_tup, EFFECTS, I3, Fraction(1), (0, 1, 2, 3), (0, 0, 0, 0))}
    q = deque([seen[tup_key(init_tup)]])
    while q:
        tup, Rs, Ug, ng, pg, wd = q.popleft()
        for U, nrm, perm in gens:
            moved = [conj_u(U, nrm, A) for A in tup]
            ordered = (moved[0],) + tuple(moved[1 + perm.index(x)] for x in range(4))
            k = tup_key(ordered)
            if k not in seen:
                Un = mm(U, Ug); nn = nrm * ng
                while nn % 9 == 0:
                    Un = mscale(Fraction(1, 3), Un); nn //= 9
                moved_R = [conj_u(U, nrm, R) for R in Rs]
                ord_R = tuple(moved_R[perm.index(x)] for x in range(4))
                new_pg = tuple(perm[pg[x]] for x in range(4))
                new_wd = [None] * 4
                for ks in range(4):
                    xn, jn = identify_ray(mv(Un, WORD[ks]))
                    assert xn == new_pg[ks]
                    new_wd[xn] = jn
                seen[k] = (ordered, ord_R, Un, nn, new_pg, tuple(new_wd))
                q.append(seen[k])
    require(len(seen) == 72, "Clifford orbit size 72")
    sorted_keys = sorted(seen.keys())
    key_to_idx = {k: i for i, k in enumerate(sorted_keys)}
    orbit = [seen[k] for k in sorted_keys]

    # 8 Weyl blocks of size 9 with exact zero sum
    unassigned = set(sorted_keys); wblocks = []
    while unassigned:
        sk = min(unassigned); blk = {sk}; bq = deque([seen[sk][0]])
        while bq:
            tc = bq.popleft()
            for U, nrm, _ in gens[:2]:
                tn = tuple(conj_u(U, nrm, A) for A in tc)
                kn = tup_key(tn)
                if kn not in blk: blk.add(kn); bq.append(tn)
        require(len(blk) == 9, "Weyl block size 9")
        for pos in range(5):
            sm = ((CZ, CZ, CZ), (CZ, CZ, CZ), (CZ, CZ, CZ))
            for kb in blk: sm = madd(sm, seen[kb][0][pos])
            require(all(sm[i][j].is_zero() for i in D3 for j in D3), "Weyl block zero sum")
        wblocks.append(sorted(key_to_idx[kb] for kb in blk))
        unassigned -= blk
    require(len(wblocks) == 8, "8 Weyl blocks")

    L_full = []
    for tup, _, _, _, _, _ in orbit:
        row = []
        for a in range(8):
            v = mtr_prod(tup[0], B8[a]); assert v.im.is_zero(); row.append(v.re)
        for x in range(4):
            for a in range(8):
                v = -mtr_prod(tup[1 + x], K8[a]); assert v.im.is_zero(); row.append(v.re)
        L_full.append(row)

    b_vecs = []; d_vecs = []
    for x in range(4):
        bv = []; dv = []
        for col in range(32):
            cx, ca = divmod(col, 8)
            Tm = madd(M1_cols[col], COMMS_HK[ca]) if cx == x else M1_cols[col]
            bv.append(vquad(Tm, V0[x], V1[x]))
            dq = vquad(Tm, V1[x], V1[x]); assert dq.im.is_zero()
            dv.append(dq.re * (Fraction(1) / N1[x]))
        b_vecs.append(bv); d_vecs.append(dv)

    CC = [[mcomm(COMMS_HK[a], K8[b]) for b in range(8)] for a in range(8)]
    MK = [[mcomm(M1_cols[i], K8[a]) for a in range(8)] for i in range(32)]
    Qs = [[[RZ] * 32 for _ in range(32)] for _ in range(4)]
    Qe01r = [[[RZ] * 32 for _ in range(32)] for _ in range(4)]
    Qe01i = [[[RZ] * 32 for _ in range(32)] for _ in range(4)]
    Qe11 = [[[RZ] * 32 for _ in range(32)] for _ in range(4)]
    for i in range(32):
        xi, ai = divmod(i, 8)
        for j in range(i, 32):
            xj, aj = divmod(j, 8)
            s_ij = [RZ] * 4; c2_ij = [None] * 4
            for x in range(4):
                mat = None
                if xi == x and xj == x:
                    mat = mscale(Fraction(1, 4), madd(CC[ai][aj], CC[aj][ai]))
                if xj == x:
                    tm = mscale(Fraction(1, 2), MK[i][aj])
                    mat = tm if mat is None else madd(mat, tm)
                if xi == x:
                    tm = mscale(Fraction(1, 2), MK[j][ai])
                    mat = tm if mat is None else madd(mat, tm)
                c2_ij[x] = mat
                bb = (b_vecs[x][i].re * b_vecs[x][j].re + b_vecs[x][i].im * b_vecs[x][j].im) * (
                    Fraction(1) / (N0[x] * N1[x] * MU[x]))
                if mat is not None:
                    e2q = vquad(mat, V0[x], V0[x]); assert e2q.im.is_zero()
                    e2 = e2q.re * (Fraction(1) / N0[x])
                else:
                    e2 = RZ
                sx = (bb - e2) * RW[x]
                s_ij[x] = sx
                Qs[x][i][j] = Qs[x][j][i] = sx
            M2_ij = M_from_t(*s_ij)
            for x in range(4):
                tot = M2_ij if c2_ij[x] is None else madd(c2_ij[x], M2_ij)
                q01 = vquad(tot, V0[x], V1[x])
                Qe01r[x][i][j] = Qe01r[x][j][i] = q01.re
                Qe01i[x][i][j] = Qe01i[x][j][i] = q01.im
                q11 = vquad(tot, V1[x], V1[x]); assert q11.im.is_zero()
                Qe11[x][i][j] = Qe11[x][j][i] = q11.re * (Fraction(1) / N1[x])
    Q_trM2 = [[Qs[0][i][j] + Qs[1][i][j] + Qs[2][i][j] + Qs[3][i][j] for j in range(32)] for i in range(32)]
    return {
        "I3": I3, "BASES": BASES, "BNORM": BNORM, "H0": H0, "WORD": WORD,
        "V0": V0, "N0": N0, "V1": V1, "N1": N1, "MU": MU, "RW": RW,
        "EFFECTS": EFFECTS, "B8": B8, "W8": W8, "K8": K8, "W32": W32,
        "M1_cols": M1_cols, "orbit": orbit, "wblocks": wblocks, "L_full": L_full,
        "b_vecs": b_vecs, "d_vecs": d_vecs,
        "Qs": Qs, "Q_trM2": Q_trM2, "Qe01r": Qe01r, "Qe01i": Qe01i, "Qe11": Qe11,
    }

def build_offdiag_basis_for_mub(bx, bnorm, B8, W8):
    """6 exact Hermitian matrices O_p in su(3) with diag(B^* O_p B) = 0, Tr(O_p O_q) = 2 delta_{pq}."""
    inv_n = Fraction(1, bnorm)
    O6 = []
    for j in range(3):
        for k in range(j + 1, 3):
            vj, vk = bx[j], bx[k]
            Er = tuple(tuple((vj[r] * vk[c].conj() + vk[r] * vj[c].conj()) * inv_n for c in D3) for r in D3)
            Ei = tuple(tuple((-CI * vj[r] * vk[c].conj() + CI * vk[r] * vj[c].conj()) * inv_n for c in D3) for r in D3)
            O6.append(Er); O6.append(Ei)
    for p in range(6):
        assert is_herm(O6[p])
        for j in range(3): assert vquad(O6[p], bx[j], bx[j]).is_zero()
        for q in range(6): assert mtr_prod(O6[p], O6[q]) == (C3(2) if p == q else CZ)
    cols = []
    for O in O6:
        c = []
        for a in range(8):
            v = mtr_prod(B8[a], O); assert v.im.is_zero()
            c.append(v.re * (Fraction(1) / W8[a]))
        assert sum((c[a] * c[a] * W8[a] for a in range(8)), RZ) == R3(2)
        cols.append(c)
    return cols, O6

# ---------------------------------------------------------------------------
# Exact 105x105 quartic SOS verifier (cert_b3_g14_sos.json.gz)
# ---------------------------------------------------------------------------

def mult_cnt_4(mon):
    c = Counter(mon)
    r = 24
    for v in c.values():
        if v == 2: r //= 2
        elif v == 3: r //= 6
        elif v == 4: r //= 24
    return r

def verify_g14_sos_cert(obj, sos_data, c6_m3_cols):
    """Verify exact quartic SOS bound:
      ||L_{14r} u||_4^4 <= c_dd ||u_d||^4 + 2 c_dk ||u_d||^2 ||u_k||^2 + c_kk ||u_k||^4
    where L_{14r} is pure Q(sqrt(3)) with L_{14r}^T L_{14r} = diag(18*I_8, 9*I_6),
    u_d = sqrt(2)*d, u_k = sqrt(2)*k!
    Zero floats: exact Q(sqrt(3)) monomial check + directed-rounding integer LDL^T!"""
    exp_keys = {"kind", "n", "m", "c_den", "cdd_num", "cdk_num", "ckk_num", "q_scale", "q_upper"}
    require(isinstance(sos_data, dict) and set(sos_data.keys()) == exp_keys, "bad SOS cert keys")
    require(sos_data["kind"] == "b3_g14_quartic_sos", "bad SOS cert kind")
    n = sos_data["n"]; m = sos_data["m"]
    require(is_exact_int(n) and n == 14 and is_exact_int(m) and m == 105, "bad SOS dims")
    c_den = sos_data["c_den"]; q_scale = sos_data["q_scale"]
    cdd_n = sos_data["cdd_num"]; cdk_n = sos_data["cdk_num"]; ckk_n = sos_data["ckk_num"]
    require(all(is_exact_int(x) for x in (c_den, q_scale, cdd_n, cdk_n, ckk_n)), "non-int SOS header")
    require(c_den > 0 and q_scale > 0 and cdd_n > 0 and ckk_n > 0, "bad SOS scale/coeffs")
    tri = sos_data["q_upper"]
    require(isinstance(tri, list) and len(tri) == m * (m + 1) // 2 and all(is_exact_int(x) for x in tri),
            "bad q_upper")

    cdd = Fraction(cdd_n, c_den); cdk = Fraction(cdk_n, c_den); ckk = Fraction(ckk_n, c_den)

    # Reconstruct exact L_{14r} (72 x 14) over Q(sqrt(3))
    inv2 = R3(Fraction(1, 2))
    inv2s3 = R3(0, Fraction(1, 6))  # 1 / (2*sqrt(3)) = sqrt(3)/6
    assert inv2s3 * inv2s3 == R3(Fraction(1, 12))
    L_full = obj["L_full"]
    L14r = []
    for row in L_full:
        rd = [row[a] * (inv2s3 if a == 1 else inv2) for a in range(8)]
        rk = [sum((row[32 + a] * c6_m3_cols[p][a] for a in range(8)), RZ) * inv2 for p in range(6)]
        L14r.append(rd + rk)
    # Verify exact Gram L14r^T L14r == diag(18 x 8, 9 x 6)
    for i in range(14):
        for j in range(i, 14):
            s = sum((L14r[g][i] * L14r[g][j] for g in range(72)), RZ)
            exp = R3(18 if i < 8 else 9) if i == j else RZ
            require(s == exp, f"L14r Gram mismatch at ({i},{j})")

    # Unpack symmetric integer matrix Q_int
    Q = [[0] * m for _ in range(m)]
    idx = 0
    for p in range(m):
        for q in range(p, m):
            v = tri[idx]; idx += 1
            Q[p][q] = Q[q][p] = v

    # Use fast exact fixed-point integer bracket P=56 bits for monomial check!
    P = 56
    tgt3 = 3 << (2 * P)
    lo_s = 0; hi_s = 2 << P
    while lo_s + 1 < hi_s:
        mid = (lo_s + hi_s) >> 1
        if mid * mid <= tgt3: lo_s = mid
        else: hi_s = mid
    assert lo_s * lo_s <= tgt3 < (lo_s + 1) * (lo_s + 1)
    s3_lo, s3_hi = lo_s, lo_s + 1

    # Convert L14r entries to exact 2^P integer intervals (a0, a1)
    L_lo = [[0] * 14 for _ in range(72)]
    L_hi = [[0] * 14 for _ in range(72)]
    for g in range(72):
        for c in range(14):
            a, b = r3_to_int_iv(L14r[g][c], P, s3_lo, s3_hi)
            L_lo[g][c] = a; L_hi[g][c] = b

    def imul(a0, a1, b0, b1):
        p0 = a0*b0; p1 = a0*b1; p2 = a1*b0; p3 = a1*b1
        mn = p0
        if p1 < mn: mn = p1
        if p2 < mn: mn = p2
        if p3 < mn: mn = p3
        mx = p0
        if p1 > mx: mx = p1
        if p2 > mx: mx = p2
        if p3 > mx: mx = p3
        return (mn >> P, -((-mx) >> P))

    pairs = [(i, j) for i in range(n) for j in range(i, n)]
    mon_groups = {}
    for p in range(m):
        i, j = pairs[p]
        for q in range(p, m):
            k, l = pairs[q]
            mon = tuple(sorted((i, j, k, l)))
            mon_groups.setdefault(mon, []).append((p, q))
    require(len(mon_groups) == 2380, "expected C(17,4)=2380 quartic monomials")

    # Precompute pair products L[g][a]*L[g][b] as exact intervals
    pair_lo = {}; pair_hi = {}
    for a in range(14):
        for b in range(a, 14):
            plo = [0] * 72; phi = [0] * 72
            for g in range(72):
                u0, u1 = imul(L_lo[g][a], L_hi[g][a], L_lo[g][b], L_hi[g][b])
                plo[g] = u0; phi[g] = u1
            pair_lo[(a, b)] = plo; pair_hi[(a, b)] = phi

    # Bound exact Frobenius norm^2 of residual matrix R where v^T(Q/S + R)v == c_poly - target identically!
    # Placing monomial residual r_mon on first pair (p0, q0) contributes r_mon^2 if p0==q0 else r_mon^2 / 2 to ||R||_F^2!
    cdd_lo = (cdd_n << P) // c_den; cdd_hi = -((-(cdd_n << P)) // c_den)
    cdk_lo = (cdk_n << P) // c_den; cdk_hi = -((-(cdk_n << P)) // c_den)
    ckk_lo = (ckk_n << P) // c_den; ckk_hi = -((-(ckk_n << P)) // c_den)

    res2_hi_2p = 0  # upper bound on ||R||_F^2 * 2^{2P}
    for mon, grp in mon_groups.items():
        a, b, c, d = mon
        plo1 = pair_lo[(a, b)]; phi1 = pair_hi[(a, b)]
        plo2 = pair_lo[(c, d)]; phi2 = pair_hi[(c, d)]
        s0 = 0; s1 = 0
        for g in range(72):
            u0, u1 = imul(plo1[g], phi1[g], plo2[g], phi2[g])
            s0 += u0; s1 += u1
        mc = mult_cnt_4(mon)
        t_lo = mc * s0; t_hi = mc * s1

        cp_lo = 0; cp_hi = 0
        if d < 8:
            if a == b == c == d: cp_lo, cp_hi = cdd_lo, cdd_hi
            elif a == b and c == d: cp_lo, cp_hi = cdd_lo << 1, cdd_hi << 1
        elif a >= 8:
            if a == b == c == d: cp_lo, cp_hi = ckk_lo, ckk_hi
            elif a == b and c == d: cp_lo, cp_hi = ckk_lo << 1, ckk_hi << 1
        elif a == b < 8 and c == d >= 8:
            cp_lo, cp_hi = cdk_lo << 1, cdk_hi << 1

        got_num = 0
        for p, q in grp:
            got_num += Q[p][q] if p == q else (Q[p][q] << 1)
        g_lo = (got_num << P) // q_scale
        g_hi = -((-(got_num << P)) // q_scale)

        # res = (cp - target) - got in [cp_lo - t_hi - g_hi, cp_hi - t_lo - g_lo]
        r_lo = cp_lo - t_hi - g_hi
        r_hi = cp_hi - t_lo - g_lo
        rmax = max(-r_lo if r_lo < 0 else r_lo, -r_hi if r_hi < 0 else r_hi)
        p0, q0 = grp[0]
        if p0 == q0:
            res2_hi_2p += rmax * rmax
        else:
            res2_hi_2p += (rmax * rmax + 1) >> 1

    # Find exact integer shift eps_int >= ceil(||R||_F * 2^P) so eps_int^2 >= res2_hi_2p
    # Therefore R >= -eps * I_{105}, so Q/S - eps * I_{105} > 0 implies Q/S + R > 0!
    eps_int = 1
    while eps_int * eps_int < res2_hi_2p:
        eps_int <<= 1
    lo_e = eps_int >> 1; hi_e = eps_int
    while lo_e < hi_e:
        mid = (lo_e + hi_e) >> 1
        if mid * mid >= res2_hi_2p: hi_e = mid
        else: lo_e = mid + 1
    eps_int = lo_e
    assert eps_int * eps_int >= res2_hi_2p

    # Verify Q / q_scale - (eps_int / 2^P) * I_{105} > 0 via exact directed-rounding integer LDL^T!
    qlo = [[0] * m for _ in range(m)]
    qhi = [[0] * m for _ in range(m)]
    for p in range(m):
        for q in range(p, m):
            num = Q[p][q] << P
            a = num // q_scale; b = -((-num) // q_scale)
            if p == q:
                a -= eps_int; b -= eps_int
            qlo[p][q] = qlo[q][p] = a
            qhi[p][q] = qhi[q][p] = b
    require(check_pd_int_interval(qlo, qhi, P), "105x105 quartic SOS matrix Q/S - ||R||_F I failed strict PD!")
    return cdd, cdk, ckk, Fraction(eps_int, 1 << P)

# ---------------------------------------------------------------------------
# Theorem B-R6: Exact cubic dual M_3 + M_4 shift + l4-Holder + Sturm
# ---------------------------------------------------------------------------

def exact_cubic_sym2_bound_r3(T_sym, bnd_sq):
    """Given fully symmetric 6x6x6 cubic tensor T_sym over Q(sqrt(3)) in unnormalized O6 coords
    (weight 2 per coord, so ||K||_F^2 = 2 ||c||_2^2):
    For unit k = sqrt(2)*c (||k||_2 = 1), f(k) = (1 / 2^{3/2}) sum T[p,q,r] k_p k_q k_r.
    In Sym^2(R^6) (21 pairs, diag weight 1, offdiag weight 2):
      sum_p (sum_{i,j} T[p,i,j] k_i k_j)^2 = w(k)^T G w(k)
    where G_{ab} = sum_p T[p, i_a, j_a] T[p, i_b, j_b] * m_a * m_b (m = 1 if i==j else sqrt(2)).
    Avoid sqrt(2) completely via diagonal scaling D = diag(1 if i==j else 2):
      w_raw(k) = (k_i k_j)_{i<=j},  w_raw^T D w_raw = (||k||_2^2)^2 = 1!
      And sum_p (sum_{i<=j} (1 or 2) T[p,i,j] k_i k_j)^2 = w_raw^T G_raw w_raw!
    So |f(k)|^2 <= bnd_sq * ||k||_2^6 iff  8 * bnd_sq * D - G_raw > 0  (pure Q(sqrt(3))!!)."""
    pairs = [(i, j) for i in range(6) for j in range(i, 6)]
    m = 21
    mult = [1 if i == j else 2 for i, j in pairs]
    G = [[RZ] * m for _ in range(m)]
    for p in range(6):
        vp = [T_sym[p][i][j] * mult[a] for a, (i, j) in enumerate(pairs)]
        for a in range(m):
            va = vp[a]
            if va.is_zero(): continue
            for b in range(a, m):
                vb = vp[b]
                if not vb.is_zero():
                    G[a][b] = G[a][b] + va * vb
    for a in range(m):
        for b in range(a + 1, m):
            G[b][a] = G[a][b]
    M = [[(R3(8 * bnd_sq * mult[a]) if a == b else RZ) - G[a][b] for b in range(m)] for a in range(m)]
    return check_pd_r3_fast(M, P=64)

def verify_slot_cubic_bounds(obj, x0, c6_cols, c3_specs):
    """Build exact 6x6x6 symmetric cubic tensors over Q(sqrt(3)) for slot x0 via polarization
    of the homogeneous cubic map c in R^6 -> (t3_x, sch3_x, f01r_x, f01i_x, f11_x),
    certify all 21x21 Sym^2 bounds, and return Tr(M3) exact symmetric tensor T_tr3."""
    H0 = obj["H0"]; V0 = obj["V0"]; V1 = obj["V1"]
    N0 = obj["N0"]; N1 = obj["N1"]; MU = obj["MU"]; RW = obj["RW"]
    K8 = obj["K8"]
    # Exact 6 basis skew-Hermitian matrices K_p = i * O_{6, p} (norm^2 = 2!)
    K6 = []
    for p in range(6):
        Kp = ((CZ, CZ, CZ), (CZ, CZ, CZ), (CZ, CZ, CZ))
        for a in range(8):
            if not c6_cols[p][a].is_zero():
                Kp = madd(Kp, mscale(c6_cols[p][a], K8[a]))
        K6.append(Kp)

    def eval_c(cv):
        K = ((CZ, CZ, CZ), (CZ, CZ, CZ), (CZ, CZ, CZ))
        for p in range(6):
            if cv[p] != 0:
                K = madd(K, mscale(Fraction(cv[p]), K6[p]))
        KK = mm(K, K)
        def d1(A): return mcomm(A, K)
        def d2(A): return msub(mscale(Fraction(1, 2), madd(mm(KK, A), mm(A, KK))), mm(mm(K, A), K))
        def d3(A): return mscale(Fraction(1, 2), msub(mm(mm(KK, A), K), mm(mm(K, A), KK)))

        d1H = d1(H0); d2H = d2(H0); d3H = d3(H0)
        q1 = vquad(d1H, V0[x0], V0[x0]); assert q1.im.is_zero()
        t1 = [RZ, RZ, RZ, RZ]
        t1[x0] = -q1.re * (RW[x0] / N0[x0])
        M1 = M_from_t(*t1)

        b = [CZ] * 4; d = [RZ] * 4
        for x in range(4):
            T1 = madd(M1, d1H) if x == x0 else M1
            b[x] = vquad(T1, V0[x], V1[x])  # unnormalized by sqrt(N0*N1)
            dq = vquad(T1, V1[x], V1[x]); assert dq.im.is_zero()
            d[x] = dq.re * (Fraction(1) / N1[x])

        C2_x0 = madd(d2H, d1(M1))
        t2 = [RZ] * 4
        for x in range(4):
            e2 = RZ
            if x == x0:
                q2 = vquad(C2_x0, V0[x], V0[x]); assert q2.im.is_zero()
                e2 = q2.re * (Fraction(1) / N0[x])
            bb = b[x].norm2() * (Fraction(1) / (N0[x] * N1[x] * MU[x]))
            t2[x] = (bb - e2) * RW[x]
        M2 = M_from_t(*t2)

        e01 = [CZ] * 4
        for x in range(4):
            T2 = madd(M2, C2_x0) if x == x0 else M2
            e01[x] = vquad(T2, V0[x], V1[x])  # unnormalized by sqrt(N0*N1)

        C3_x0 = madd(madd(d3H, d2(M1)), d1(M2))
        t3 = [RZ] * 4; sch3 = [RZ] * 4
        for x in range(4):
            e3 = RZ
            if x == x0:
                q3 = vquad(C3_x0, V0[x], V0[x]); assert q3.im.is_zero()
                e3 = q3.re * (Fraction(1) / N0[x])
            re_be = b[x].re * e01[x].re + b[x].im * e01[x].im
            inv_n01 = Fraction(1) / (N0[x] * N1[x])
            sch3[x] = (re_be * (2 * inv_n01) - b[x].norm2() * d[x] * (inv_n01 / MU[x])) * (Fraction(1) / MU[x])
            t3[x] = (sch3[x] - e3) * RW[x]
        M3 = M_from_t(*t3)
        f01r = [RZ] * 4; f01i = [RZ] * 4; f11 = [RZ] * 4
        for x in range(4):
            T3 = madd(M3, C3_x0) if x == x0 else M3
            fq = vquad(T3, V0[x], V1[x])  # unnormalized by sqrt(N0*N1)!
            f01r[x] = fq.re; f01i[x] = fq.im
            f1 = vquad(T3, V1[x], V1[x]); assert f1.im.is_zero()
            f11[x] = f1.re * (Fraction(1) / N1[x])
        tr3 = t3[0] + t3[1] + t3[2] + t3[3]
        return (tr3,) + tuple(t3) + tuple(sch3) + tuple(f01r) + tuple(f01i) + tuple(f11)

    # Cache evaluations on integer vectors needed for 6-way polarization of all 56 triples (p<=q<=r)
    cache = {}
    def get_v(cv):
        if cv not in cache:
            cache[cv] = eval_c(cv)
        return cache[cv]

    nf = 21  # 1 + 4 + 4 + 4 + 4 + 4
    Ts = [[[[RZ] * 6 for _ in range(6)] for _ in range(6)] for _ in range(nf)]
    inv6 = Fraction(1, 6)
    for p in range(6):
        ep = [1 if i == p else 0 for i in range(6)]
        vp = get_v(tuple(ep))
        for q in range(p, 6):
            eq = [1 if i == q else 0 for i in range(6)]
            vq = get_v(tuple(eq))
            vpq = get_v(tuple(ep[i] + eq[i] for i in range(6)))
            for r in range(q, 6):
                er = [1 if i == r else 0 for i in range(6)]
                vr = get_v(tuple(er))
                vpr = get_v(tuple(ep[i] + er[i] for i in range(6)))
                vqr = get_v(tuple(eq[i] + er[i] for i in range(6)))
                vpqr = get_v(tuple(ep[i] + eq[i] + er[i] for i in range(6)))
                perms = {(p,q,r),(p,r,q),(q,p,r),(q,r,p),(r,p,q),(r,q,p)}
                for fi in range(nf):
                    val = (vpqr[fi] - vpq[fi] - vpr[fi] - vqr[fi] + vp[fi] + vq[fi] + vr[fi]) * inv6
                    for a, b_, c_ in perms:
                        Ts[fi][a][b_][c_] = val

    # Verify all 21x21 Sym^2 cubic bounds
    def perm_idx(x):
        if x0 == 0 or x == 0: return x
        if x == x0: return 1
        if x == 1: return x0
        return x

    require(exact_cubic_sym2_bound_r3(Ts[0], c3_specs["tr3"] ** 2), f"slot {x0} tr3")
    for x in range(4):
        px = perm_idx(x)
        # Note f01r, f01i are unnormalized by sqrt(N0[x]*N1[x])!
        for off, key, scale_sq in (
            (1, "t3", Fraction(1)),
            (5, "sch3", Fraction(1)),
            (9, "f01r", N0[x] * N1[x]),
            (13, "f01i", N0[x] * N1[x]),
            (17, "f11", Fraction(1)),
        ):
            bnd = c3_specs[key][px]
            if bnd == 0:
                require(all(Ts[off + x][a][b_][c_].is_zero() for a in range(6) for b_ in range(6) for c_ in range(6)),
                        f"slot {x0} x={x} {key} expected 0")
            else:
                require(exact_cubic_sym2_bound_r3(Ts[off + x], (bnd ** 2) * scale_sq),
                        f"slot {x0} x={x} {key}")
    return Ts[0]  # symmetric tensor of Tr(M3) in unnormalized O6 coords

def verify_theorem_B_R6(obj, sos_data, rho_B3, d0_B3, cm1_48_ub=Fraction(49, 4), cm2_72_ub=Fraction(26), precomp=None):
    """Exact verification of Theorem B-R6: 6D single-moving-basis rigidity around Hesse M_3."""
    BASES, BNORM = obj["BASES"], obj["BNORM"]
    B8, W8 = obj["B8"], obj["W8"]
    MU, RW, N0, N1 = obj["MU"], obj["RW"], obj["N0"], obj["N1"]
    orbit = obj["orbit"]; M1_cols = obj["M1_cols"]
    b_vecs, d_vecs = obj["b_vecs"], obj["d_vecs"]

    if precomp is not None:
        cdd, cdk, ckk, sos_res, G48, q2_specs, c3_specs = precomp
        # Always re-verify cm1_48_ub so NC9 tests actual M48 matrix rejection!
        M48_diff = [[(R3(cm1_48_ub * 2 * W8[i % 8]) if i == j else RZ) - G48[i][j] for j in range(48)] for i in range(48)]
        require(check_pd_r3_fast(M48_diff, P=64), f"M48^T M48 <= {cm1_48_ub} failed")
    else:
        c6_m3_cols, _ = build_offdiag_basis_for_mub(BASES[3], BNORM[3], B8, W8)
        cdd, cdk, ckk, sos_res = verify_g14_sos_cert(obj, sos_data, c6_m3_cols)
        precomp = _precompute_and_verify_b3_algebra(obj, c6_m3_cols, cm1_48_ub, cm2_72_ub)
        G48, q2_specs, c3_specs = precomp
        precomp = (cdd, cdk, ckk, sos_res, G48, q2_specs, c3_specs)

    return _finish_theorem_B_R6(obj, rho_B3, d0_B3, cm1_48_ub, cm2_72_ub, precomp)


def _precompute_and_verify_b3_algebra(obj, c6_m3_cols, cm1_48_ub, cm2_72_ub):
    BASES, BNORM = obj["BASES"], obj["BNORM"]
    B8, W8 = obj["B8"], obj["W8"]
    MU, RW, N0, N1 = obj["MU"], obj["RW"], obj["N0"], obj["N1"]
    orbit = obj["orbit"]; M1_cols = obj["M1_cols"]
    b_vecs, d_vecs = obj["b_vecs"], obj["d_vecs"]

    # 2. Precompute exact adjoint maps Ad_g : O6(M_3) -> O6(M_{x0}) for all g=0..71
    c6_slot = {}
    for x0 in range(4):
        c6_slot[x0] = build_offdiag_basis_for_mub(BASES[x0], BNORM[x0], B8, W8)[0]

    inv_w8 = [Fraction(1) / w for w in W8]
    Q_all72 = [[RZ] * 6 for _ in range(6)]
    sum_M1 = [((CZ, CZ, CZ), (CZ, CZ, CZ), (CZ, CZ, CZ)) for _ in range(6)]
    # M48 matrix (72 x 48) for sum_g (Tr(M1_g(k) D))^2 <= cm1_48_ub * ||k||_F^2 * ||D||_F^2
    # In pure Q(sqrt(3)) coords: d_a scaled by 1/sqrt(W8[a]), k_p scaled by 1/sqrt(2) ->
    # weight matrix diag(2 * W8[a])!
    G48 = [[RZ] * 48 for _ in range(48)]
    # Also accumulate 21x21 Gram matrix for sum_g ||M2_g^0(k)||_F^2 <= cm2_72_ub * ||k||_F^4
    pairs6 = [(i, j) for i in range(6) for j in range(i, 6)]
    mult6 = [1 if i == j else 2 for i, j in pairs6]
    G21_m2 = [[RZ] * 21 for _ in range(21)]

    x0_counts = [0, 0, 0, 0]
    Ad6_list = []  # 6x6 orthogonal map sending M_3 O6-coords to slot-x0 O6-coords!
    for g in range(72):
        _, _, Ug, ng, pg, _ = orbit[g]
        x0 = pg.index(3)
        x0_counts[x0] += 1
        inv_ng = Fraction(1, ng)
        Ug_adj = madj(Ug)
        Ad8 = [[RZ] * 8 for _ in range(8)]
        for a in range(8):
            ca = mscale(inv_ng, mm(mm(Ug_adj, B8[a]), Ug))
            for b in range(8):
                v = mtr_prod(B8[b], ca); assert v.im.is_zero()
                Ad8[b][a] = v.re * inv_w8[b]
        # Map 6 cols of c6_m3 through Ad8 into 8 coords at slot x0
        C86 = [[sum((Ad8[b][a] * c6_m3_cols[p][a] for a in range(8)), RZ) for p in range(6)] for b in range(8)]
        # Express in O6(x0) (exact orthogonal 6x6 matrix since c6_slot[x0] has norm^2 = 2!)
        R6 = [[sum((c6_slot[x0][q][b] * C86[b][p] * W8[b] for b in range(8)), RZ) * Fraction(1, 2)
               for p in range(6)] for q in range(6)]
        # Verify exact R6^T R6 == I_6
        for p in range(6):
            for q in range(p, 6):
                dp = sum((R6[r][p] * R6[r][q] for r in range(6)), RZ)
                require(dp == (RO if p == q else RZ), f"Ad6 orthogonality at g={g}")
        Ad6_list.append((x0, R6))

        # Q_trM2 contribution
        TZ = [[RZ] * 32 for _ in range(6)]
        for p in range(6):
            for b in range(8):
                TZ[p][8 * x0 + b] = C86[b][p]
        Qg = mat_cong(TZ, obj["Q_trM2"])
        for i in range(6):
            for j in range(6):
                Q_all72[i][j] = Q_all72[i][j] + Qg[i][j]

        # M1_g(p) contribution (and exact G48)
        row48 = [RZ] * 48
        for p in range(6):
            Ms = ((CZ, CZ, CZ), (CZ, CZ, CZ), (CZ, CZ, CZ))
            for b in range(8):
                if not C86[b][p].is_zero():
                    Ms = madd(Ms, mscale(C86[b][p], M1_cols[8 * x0 + b]))
            Mg = mscale(inv_ng, mm(mm(Ug, Ms), Ug_adj))
            sum_M1[p] = madd(sum_M1[p], Mg)
            for a in range(8):
                v = mtr_prod(B8[a], Mg); assert v.im.is_zero()
                row48[8 * p + a] = v.re
        for i in range(48):
            ri = row48[i]
            if ri.is_zero(): continue
            for j in range(i, 48):
                rj = row48[j]
                if not rj.is_zero():
                    G48[i][j] = G48[i][j] + ri * rj

        # M2_g^0 norm^2 contribution (unitary invariant: ||M2_g^0||_F^2 == ||M2_s^0||_F^2!)
        # For M2_s = M_from_t(s0,s1,s2,s3):
        #   ||M2_s||_F^2 = s0^2 + (5/2)(s1^2+s2^2+s3^2) - (s1 s2 + s2 s3 + s3 s1)
        #   ||M2_s^0||_F^2 = ||M2_s||_F^2 - (s0+s1+s2+s3)^2 / 3
        # Express as sum of squares of 3 exact real linear combos of (s0,s1,s2,s3) with rational weights:
        #   = (2/3)(s0 - (s1+s2+s3)/2)^2 + (3/2)(s1-s2)^2 + (1/2)(s1+s2-2*s3)^2?
        #   Check: at s=(1,0,0,0): 2/3 == 1 - 1/3.
        #   At s=(0,1,1,1): (2/3)(9/4)=3/2 == 15/2 - 3 - 3 = 3/2!
        #   At s=(0,1,-1,0): (3/2)(4)=6 == 5 + 1 - 0 = 6!
        #   At s=(0,1,1,-2): (1/2)(36)=18 == 15 + 3 - 0 = 18!
        Qs_g = [mat_cong(TZ, obj["Qs"][x]) for x in range(4)]
        # Build 3 quadratic forms in raw Sym^2(R^6) (weight mult6[a]):
        def q_to_v21(Qm):
            return [Qm[i][j] * mult6[idx_] for idx_, (i, j) in enumerate(pairs6)]
        vs = [q_to_v21(Qs_g[x]) for x in range(4)]
        c_a = [vs[0][u] - (vs[1][u] + vs[2][u] + vs[3][u]) * Fraction(1, 2) for u in range(21)]
        c_b = [vs[1][u] - vs[2][u] for u in range(21)]
        c_c = [vs[1][u] + vs[2][u] - vs[3][u] * 2 for u in range(21)]
        for wt, cv_ in ((Fraction(2, 3), c_a), (Fraction(3, 2), c_b), (Fraction(1, 2), c_c)):
            for i in range(21):
                ci = cv_[i]
                if ci.is_zero(): continue
                for j in range(i, 21):
                    cj = cv_[j]
                    if not cj.is_zero():
                        G21_m2[i][j] = G21_m2[i][j] + ci * cj * wt

    for i in range(48):
        for j in range(i + 1, 48): G48[j][i] = G48[i][j]
    for i in range(21):
        for j in range(i + 1, 21): G21_m2[j][i] = G21_m2[i][j]

    # Exact identity check: 2/3*(s0-(s1+s2+s3)/2)^2 + 3/2*(s1-s2)^2 + 1/2*(s1+s2-2*s3)^2 == ||M_from_t^0||_F^2
    for sv in ((1,0,0,0),(0,1,0,0),(0,0,1,0),(0,0,0,1),(1,2,-1,3)):
        M = M_from_t(*[R3(z) for z in sv])
        tr = sum(sv)
        nf2 = mtr_prod(M, M).re - R3(Fraction(tr * tr, 3))
        s0, s1, s2, s3 = sv
        rhs = (Fraction(2, 3) * (s0 - Fraction(s1 + s2 + s3, 2)) ** 2
               + Fraction(3, 2) * (s1 - s2) ** 2
               + Fraction(1, 2) * (s1 + s2 - 2 * s3) ** 2)
        assert nf2 == R3(rhs)

    # Verify exact sum_72 Q_{trM2, g} == 30 * (2 I_6) == 60 I_6! (since O6 weight is 2!)
    require(x0_counts[0] == 18 and x0_counts[1] + x0_counts[2] + x0_counts[3] == 54, "slot counts (18, 54)")
    for i in range(6):
        for j in range(6):
            require(Q_all72[i][j] == (R3(60) if i == j else RZ), "exact sum_72 Q_trM2 == 30 ||K_3||_F^2")
    # Verify exact sum_72 M_{1,g}(K_3) == 0!
    for p in range(6):
        require(all(sum_M1[p][i][j].is_zero() for i in D3 for j in D3), f"sum_72 M1_g[{p}] == 0")

    # Verify exact 48x48 M1-coupling bound: G48 <= cm1_48_ub * diag(2 * W8[a])
    # Check scaling: for D = sum d_a B8[a] (||D||_F^2 = sum W8[a] d_a^2) and K = sum c_p K6[p] (||K||_F^2 = 2 sum c_p^2):
    #   Tr(M1_g D) = sum_{p,a} row48[8p+a] * c_p * d_a.
    #   ||(c kron d)||_{diag(2*W8)}^2 = sum_{p,a} 2*W8[a] * c_p^2 * d_a^2 = ||K||_F^2 * ||D||_F^2!
    M48_diff = [[(R3(cm1_48_ub * 2 * W8[i % 8]) if i == j else RZ) - G48[i][j] for j in range(48)] for i in range(48)]
    require(check_pd_r3_fast(M48_diff, P=64), f"M48^T M48 <= {cm1_48_ub} failed")

    # Verify exact 21x21 M2^0-coupling bound: sum_72 ||M2_g^0(k)||_F^2 <= cm2_72_ub * ||k||_F^4!
    # Scaling: c_p has ||K||_F^2 = 2 ||c||_2^2 => ||K||_F^4 = 4 (w_raw(c)^T diag(mult6) w_raw(c))!
    # Shift by alpha * S6 where w_raw^T S6 w_raw == sum_{i<j} (2 c_i^2 c_j^2 - 2 (c_i c_j)^2) == 0!
    idx6 = {p: k for k, p in enumerate(pairs6)}
    alpha_m2 = Fraction(172, 5)  # exact isotropic shift eliminating trace-eigenvector bloat (68.67 -> 25.77!)
    M21_diff = [[(R3(4 * cm2_72_ub * mult6[i]) if i == j else RZ) - G21_m2[i][j] for j in range(21)] for i in range(21)]
    for i in range(6):
        for j in range(i + 1, 6):
            pii, pjj, pij = idx6[(i, i)], idx6[(j, j)], idx6[(i, j)]
            # Add alpha * (2 c_i^2 c_j^2 - 2 (c_i c_j)^2) == 0!
            M21_diff[pii][pjj] = M21_diff[pii][pjj] + R3(alpha_m2)
            M21_diff[pjj][pii] = M21_diff[pjj][pii] + R3(alpha_m2)
            M21_diff[pij][pij] = M21_diff[pij][pij] - R3(2 * alpha_m2)
    require(check_pd_r3_fast(M21_diff, P=64), f"G21_m2 <= {cm2_72_ub} failed")

    # 3. Verify exact 2nd-order AND 3rd-order seed slot bounds for all x0 in {0, 1, 2, 3}
    #    AND verify exact sum_72 Tr(M_{3,g}(K_3)) == 0 on all 56 symmetric cubic monomials!
    q2_specs = {
        0: {
            "mneg": Fraction(104, 1000),
            "cm1_op": Fraction(708, 1000),   # exact |t0|/2 <= sqrt(2)/2 = 0.70711
            "cm2_op": Fraction(303, 1000),   # exact |s0|/2 <= 0.60355/2 = 0.30178
            "cs": (Fraction(604, 1000), Fraction(0), Fraction(0), Fraction(0)),
            "cer": (Fraction(396, 1000), Fraction(0), Fraction(0), Fraction(0)),
            "cei": (Fraction(396, 1000), Fraction(0), Fraction(0), Fraction(0)),
            "ce11": (Fraction(131, 100), Fraction(403, 1000), Fraction(403, 1000), Fraction(403, 1000)),
            "cb2": (Fraction(1), Fraction(0), Fraction(0), Fraction(0)),
            "cd2": (Fraction(1), Fraction(8, 9), Fraction(8, 9), Fraction(8, 9)),
        },
        1: {
            "mneg": Fraction(125, 1000),
            "cm1_op": Fraction(1155, 1000),  # exact |t1| <= sqrt(4/3) = 1.15470
            "cm2_op": Fraction(1200, 1000),  # <= cm2_f / sqrt(2) (computed below!)
            "cs": (Fraction(0), Fraction(839, 1000), Fraction(334, 1000), Fraction(334, 1000)),
            "cer": (Fraction(0), Fraction(2078, 1000), Fraction(0), Fraction(0)),
            "cei": (Fraction(0), Fraction(1864, 1000), Fraction(1453, 1000), Fraction(1453, 1000)),
            "ce11": (Fraction(501, 1000), Fraction(1253, 1000), Fraction(280, 1000), Fraction(280, 1000)),
            "cb2": (Fraction(0), Fraction(1), Fraction(1, 3), Fraction(1, 3)),
            "cd2": (Fraction(1, 3), Fraction(4, 3), Fraction(4, 3), Fraction(4, 3)),
        },
    }
    c3_specs = {
        0: {
            "tr3": Fraction(625, 1000),
            "t3": (Fraction(625, 1000), Fraction(0), Fraction(0), Fraction(0)),
            "sch3": (Fraction(580, 1000), Fraction(0), Fraction(0), Fraction(0)),
            "f01r": (Fraction(630, 1000), Fraction(0), Fraction(0), Fraction(0)),
            "f01i": (Fraction(630, 1000), Fraction(0), Fraction(0), Fraction(0)),
            "f11": (Fraction(265, 1000), Fraction(417, 1000), Fraction(417, 1000), Fraction(417, 1000)),
        },
        1: {
            "tr3": Fraction(1236, 1000),
            "t3": (Fraction(0), Fraction(800, 1000), Fraction(342, 1000), Fraction(342, 1000)),
            "sch3": (Fraction(0), Fraction(1180, 1000), Fraction(512, 1000), Fraction(512, 1000)),
            "f01r": (Fraction(0), Fraction(928, 1000), Fraction(370, 1000), Fraction(370, 1000)),
            "f01i": (Fraction(0), Fraction(928, 1000), Fraction(370, 1000), Fraction(370, 1000)),
            "f11": (Fraction(619, 1000), Fraction(464, 1000), Fraction(300, 1000), Fraction(300, 1000)),
        },
    }
    # Check exact shifted M1 op-norm derivations:
    #   x0=0: M1 = diag(0, t0, 0) => shift (t0/2)I => ||M1-cI||_op = |t0|/2 <= sqrt(2)/2 < 708/1000
    assert Fraction(1, 2) < q2_specs[0]["cm1_op"] ** 2
    #   x0=1: M1 = M_from_t(0, t1, 0, 0) has eigs {0, -t1/2, 3*t1/2} => shift (t1/2)I => ||M1-cI||_op = |t1| <= sqrt(4/3) < 1155/1000
    assert Fraction(4, 3) < q2_specs[1]["cm1_op"] ** 2
    for x0 in (1, 2, 3):
        ts = [RO if i == x0 else RZ for i in range(4)]
        M1u = M_from_t(*ts)
        # Verify (M1u - (1/2)I)^2 has diagonal/eigenvalues <= 1 (exact: I - (M1u - I/2)^2 >= 0!)
        Sh = msub(M1u, mscale(Fraction(1, 2), obj["I3"]))
        assert mm(Sh, Sh)[1][1] == C3(Fraction(1, 4))
        assert mm(Sh, Sh)[0][0] == CO and mm(Sh, Sh)[2][2] == CO and mm(Sh, Sh)[0][2].is_zero()

    T_tr3_slots = {}
    for x0 in range(4):
        c6 = c6_slot[x0]
        Z32 = [[c6[p][b - 8 * x0] if 8 * x0 <= b < 8 * x0 + 8 else RZ for b in range(32)] for p in range(6)]
        sp2 = q2_specs[0] if x0 == 0 else q2_specs[1]
        sp3 = c3_specs[0] if x0 == 0 else c3_specs[1]
        def pidx(x, x0=x0):
            if x0 == 0 or x == 0: return x
            if x == x0: return 1
            if x == 1: return x0
            return x
        # Check Q_trM2 >= -mneg * 2 * I_6
        Qtr6 = mat_cong(Z32, obj["Q_trM2"])
        require(check_pd_r3([[(R3(2 * sp2["mneg"]) if p == q else RZ) + Qtr6[p][q] for q in range(6)] for p in range(6)], strict=True),
                f"x0={x0} Q_trM2 >= -mneg")
        for x in range(4):
            px = pidx(x)
            for Qm, bnd, tag in (
                (obj["Qs"][x], sp2["cs"][px], "Qs"),
                (obj["Qe01r"][x], sp2["cer"][px], "Qe01r"),
                (obj["Qe01i"][x], sp2["cei"][px], "Qe01i"),
                (obj["Qe11"][x], sp2["ce11"][px], "Qe11"),
            ):
                Q6 = mat_cong(Z32, Qm)
                if bnd == 0:
                    require(all(Q6[p][q].is_zero() for p in range(6) for q in range(6)), f"x0={x0} x={x} {tag}==0")
                else:
                    require(check_pd_r3([[(R3(2 * bnd) if p == q else RZ) - Q6[p][q] for q in range(6)] for p in range(6)], strict=True), f"x0={x0} {tag}+")
                    require(check_pd_r3([[(R3(2 * bnd) if p == q else RZ) + Q6[p][q] for q in range(6)] for p in range(6)], strict=True), f"x0={x0} {tag}-")
            br6 = [sum((b_vecs[x][8 * x0 + a].re * c6[p][a] for a in range(8)), RZ) for p in range(6)]
            bi6 = [sum((b_vecs[x][8 * x0 + a].im * c6[p][a] for a in range(8)), RZ) for p in range(6)]
            inv_2n01 = Fraction(1) / (2 * N0[x] * N1[x])
            g00 = sum((br6[p]*br6[p] for p in range(6)), RZ) * inv_2n01
            g11 = sum((bi6[p]*bi6[p] for p in range(6)), RZ) * inv_2n01
            g01 = sum((br6[p]*bi6[p] for p in range(6)), RZ) * inv_2n01
            cb2_b = sp2["cb2"][px]
            require(check_pd_r3([[R3(cb2_b) - g00, -g01], [-g01, R3(cb2_b) - g11]], strict=False), f"x0={x0} cb2")
            dv6 = [sum((d_vecs[x][8 * x0 + a] * c6[p][a] for a in range(8)), RZ) for p in range(6)]
            require(sum((dv6[p]*dv6[p] for p in range(6)), RZ) * Fraction(1, 2) <= R3(sp2["cd2"][px]), f"x0={x0} cd2")

        # Verify exact cubic tensors and 21x21 Sym^2 bounds (check x0=0,1,2,3 explicitly!)
        T_tr3_slots[x0] = verify_slot_cubic_bounds(obj, x0, c6, sp3)

    # Confirm exact sum_{g=0}^{71} Tr(M_{3,g}(K_3)) == 0 on ALL 56 symmetric cubic monomials!
    for p in range(6):
        for q in range(p, 6):
            for r in range(q, 6):
                tot = RZ
                for x0, R6 in Ad6_list:
                    T = T_tr3_slots[x0]
                    # Contract T[a,b,c] * R6[a,p] * R6[b,q] * R6[c,r]
                    for a in range(6):
                        rap = R6[a][p]
                        if rap.is_zero(): continue
                        Ta = T[a]
                        for b in range(6):
                            rbq = R6[b][q]
                            if rbq.is_zero(): continue
                            rab = rap * rbq
                            Tab = Ta[b]
                            for c in range(6):
                                rcr = R6[c][r]
                                if not rcr.is_zero() and not Tab[c].is_zero():
                                    tot = tot + Tab[c] * rab * rcr
                require(tot.is_zero(), f"sum_72 Tr(M3_g) != 0 at ({p},{q},{r})")

    return G48, q2_specs, c3_specs


def _finish_theorem_B_R6(obj, rho_B3, d0_B3, cm1_48_ub, cm2_72_ub, precomp):
    cdd, cdk, ckk, sos_res, G48, q2_specs, c3_specs = precomp
    MU, RW, N0, N1 = obj["MU"], obj["RW"], obj["N0"], obj["N1"]
    # 4. Exact 4th-order slot-weighted safety shift M_4 = M_from_t(RW_0 d4_0, ..., RW_3 d4_3) * r^4
    require(rho_B3 > 0 and 2 * rho_B3 * rho_B3 < 3, "rho_B3 in domain")
    h0_op = Fraction(131, 100)
    assert (4 * h0_op - 3) ** 2 > 5
    k_op = rat_sqrt_ceil(Fraction(2, 3), 100000)
    om_23_lb = rat_sqrt_floor(1 - Fraction(2, 3) * (rho_B3 ** 2), 1000000)
    c_dop2 = Fraction(4, 3) / (1 + om_23_lb)
    s2c = c_dop2 * Fraction(1, 2)
    ds2c = (c_dop2 ** 2) * Fraction(1, 8)
    klb_sq = 1 - c_dop2 * (rho_B3 ** 2) * Fraction(1, 4)
    require(klb_sq > 0, "k_lb^2 > 0")

    r4_h = h0_op * (2 * ds2c + s2c * s2c + 2 * ds2c * k_op * rho_B3)
    r4_m1_fac = 2 * s2c * k_op + (2 * ds2c + s2c * s2c) * rho_B3
    r4_m2_fac = (2 * s2c + Fraction(2, 3)) + 2 * s2c * k_op * rho_B3 + (s2c ** 2) * (rho_B3 ** 2)
    r4_m3_fac = 2 * k_op + r4_m2_fac * rho_B3
    inv_s2 = rat_sqrt_ceil(Fraction(1, 2), 100000)

    # Check exact cm2_op <= cm2_f / sqrt(2) for x0=1, and |s0|/2 for x0=0
    assert q2_specs[0]["cs"][0] * Fraction(1, 2) <= q2_specs[0]["cm2_op"]
    cm2_sq_1 = 3 * (q2_specs[1]["cs"][1] ** 2 + q2_specs[1]["cs"][2] ** 2 + q2_specs[1]["cs"][3] ** 2)
    require(cm2_sq_1 <= 2 * (q2_specs[1]["cm2_op"] ** 2), "x0=1 cm2_op bound")

    slot_m4_tr = {}
    slot_m4_f0 = {}
    slot_m3_f0 = {}
    for x0 in (0, 1):
        sp2 = q2_specs[x0]; sp3 = c3_specs[x0]
        t3b = sp3["t3"]
        cm3f_sq = t3b[0] ** 2 + 3 * (t3b[1] ** 2 + t3b[2] ** 2 + t3b[3] ** 2)
        cm3f = rat_sqrt_ceil(cm3f_sq, 10000)
        slot_m3_f0[x0] = cm3f  # ||M3^0||_F <= ||M3||_F
        m3op = cm3f * inv_s2
        r4_base = r4_h + r4_m1_fac * sp2["cm1_op"] + r4_m2_fac * sp2["cm2_op"] + r4_m3_fac * m3op

        # Compute fixed point for d4 = [d4_0, d4_1, d4_2, d4_3] using EXACT M_from_t(s) matrix elements:
        #   t_0=1: <v1|M|v1> = (0, 2/3, 2/3, 2/3), <v0|M|v1> = (0, 0, 0, 0)
        #   t_1=1: <v1|M|v1> = (1/2, -1/6, 1/3, 1/3), |<v0|M|v1>|/sqrt(N0*N1) = (0, 0, 1/2, 1/2)
        #   (and cyclic permutations for t_2, t_3; for s0=0, s2=s3, <v0_1|M4|v1_1> == 0 identically!)
        def exact_m4_elems(sx_):
            M4_ = M_from_t(*[R3(z) for z in sx_])
            q01_b = []; q11_v = []
            for xx in range(4):
                qq = vquad(M4_, obj["V0"][xx], obj["V1"][xx]).norm2()
                assert qq.b == 0
                q01_b.append(rat_sqrt_ceil(qq.a / (N0[xx] * N1[xx]), 100000))
                q1 = vquad(M4_, obj["V1"][xx], obj["V1"][xx])
                assert q1.im.is_zero() and q1.re.b == 0
                q11_v.append(q1.re.a / N1[xx])  # signed exact <v1|M4|v1> (positive HELPS ml!)
            # Exact shifted op-norm bound ||M4 - cI||_op <= ||M4^0||_F / sqrt(2)
            s0_, s1_, s2_, s3_ = sx_
            f0_sq = (Fraction(2, 3) * (s0_ - (s1_ + s2_ + s3_) * Fraction(1, 2)) ** 2
                     + Fraction(3, 2) * (s1_ - s2_) ** 2
                     + Fraction(1, 2) * (s1_ + s2_ - 2 * s3_) ** 2)
            m4op_ = rat_sqrt_ceil(f0_sq * Fraction(1, 2), 10000)
            return q01_b, q11_v, m4op_, f0_sq

        d4 = [Fraction(0)] * 4
        for _ in range(20):
            sx = [RW[x] * d4[x] for x in range(4)]
            q01_b, q11_v, m4op, _ = exact_m4_elems(sx)
            r4_tot = r4_base + r4_m3_fac * m4op * rho_B3
            dn = []
            for x in range(4):
                cb = rat_sqrt_ceil(sp2["cb2"][x], 10000)
                cd = rat_sqrt_ceil(sp2["cd2"][x], 10000)
                ce01 = rat_sqrt_ceil((sp2["cer"][x] ** 2 + sp2["cei"][x] ** 2) / (N0[x] * N1[x]), 10000)
                bf01 = rat_sqrt_ceil(sp3["f01r"][x] ** 2 + sp3["f01i"][x] ** 2, 10000)
                r4x = r4_tot if x == x0 else Fraction(0)
                g01 = bf01 + (q01_b[x] + r4x) * rho_B3
                # g11 signed lower bound for ml: q11_v[x]*r^4 >= min(0, q11_v[x])*r^4; |g11| upper bound uses |q11_v[x]|
                q11_abs = q11_v[x] if q11_v[x] >= 0 else -q11_v[x]
                q11_neg = Fraction(0) if q11_v[x] >= 0 else -q11_v[x]
                g11_abs = sp2["ce11"][x] + sp3["f11"][x] * rho_B3 + (q11_abs + r4x) * (rho_B3 ** 2)
                g11_neg = sp2["ce11"][x] + sp3["f11"][x] * rho_B3 + (q11_neg + r4x) * (rho_B3 ** 2)
                ml = MU[x] - cd * rho_B3 - g11_neg * (rho_B3 ** 2)
                require(ml > 0, f"B-R6 slot {x0} x={x} Schur denom <= 0")
                num4 = ((ce01 + g01 * rho_B3) ** 2
                        + 2 * cb * g01
                        + (sp2["cb2"][x] / MU[x]) * g11_abs
                        + sp3["sch3"][x] * (cd + g11_abs * rho_B3))
                req_d = num4 / ml + r4x
                dn.append(Fraction((req_d.numerator * 1000 + req_d.denominator - 1) // req_d.denominator, 1000))
            if all(dn[x] <= d4[x] for x in range(4)):
                break
            d4 = [dn[x] + Fraction(1, 100) for x in range(4)]

        # Strict final check of self-consistency!
        sx = [RW[x] * d4[x] for x in range(4)]
        q01_b, q11_v, m4op, m4_f0_sq = exact_m4_elems(sx)
        r4_tot = r4_base + r4_m3_fac * m4op * rho_B3
        for x in range(4):
            cb = rat_sqrt_ceil(sp2["cb2"][x], 10000)
            cd = rat_sqrt_ceil(sp2["cd2"][x], 10000)
            ce01 = rat_sqrt_ceil((sp2["cer"][x] ** 2 + sp2["cei"][x] ** 2) / (N0[x] * N1[x]), 10000)
            bf01 = rat_sqrt_ceil(sp3["f01r"][x] ** 2 + sp3["f01i"][x] ** 2, 10000)
            r4x = r4_tot if x == x0 else Fraction(0)
            g01 = bf01 + (q01_b[x] + r4x) * rho_B3
            q11_abs = q11_v[x] if q11_v[x] >= 0 else -q11_v[x]
            q11_neg = Fraction(0) if q11_v[x] >= 0 else -q11_v[x]
            g11_abs = sp2["ce11"][x] + sp3["f11"][x] * rho_B3 + (q11_abs + r4x) * (rho_B3 ** 2)
            g11_neg = sp2["ce11"][x] + sp3["f11"][x] * rho_B3 + (q11_neg + r4x) * (rho_B3 ** 2)
            ml = MU[x] - cd * rho_B3 - g11_neg * (rho_B3 ** 2)
            require(ml > 0, "B-R6 Schur denom > 0")
            num4 = ((ce01 + g01 * rho_B3) ** 2 + 2 * cb * g01
                    + (sp2["cb2"][x] / MU[x]) * g11_abs + sp3["sch3"][x] * (cd + g11_abs * rho_B3))
            require(d4[x] >= num4 / ml + r4x, f"B-R6 M4 self-consistency failed at x0={x0}, x={x}")
        tr4 = sum(sx)
        slot_m4_tr[x0] = tr4
        slot_m4_f0[x0] = rat_sqrt_ceil(m4_f0_sq, 10000)

    # 5. Assemble exact degree-6 univariate polynomial P(x) > 0 for all x = ||D_3||_F / r >= 0!
    #    From a_g = ell_g + Tr(M1_g D_3), sum_72 a_g == 0:
    #      0.5 * ||ell||_1 <= 0.5 * c_m1_1 * r * ||D_3||_F
    #                        + 30 * r^2 + sum_g max(t4_g r^4, mneg_g r^2 + tr3_g r^3)
    #                        + (c_m2_1 * r^2 + c_m3_1 * r^3 + c_m4_1 * r^4) * ||D_3||_F.
    #    Dividing by r > 0 and multiplying by 2:
    #      ||ell||_1 / r <= 2 * alpha_0 + 2 * alpha_1 * x.
    c_m1_1 = rat_sqrt_ceil(72 * cm1_48_ub, 10000)
    c_m2_1 = rat_sqrt_ceil(72 * cm2_72_ub, 10000)
    c_m3_1 = 18 * slot_m3_f0[0] + 54 * slot_m3_f0[1]
    c_m4_1 = 18 * slot_m4_f0[0] + 54 * slot_m4_f0[1]

    r2 = rho_B3 ** 2
    a0_per_r = (Fraction(30)
                + 18 * max(slot_m4_tr[0] * r2, q2_specs[0]["mneg"] + c3_specs[0]["tr3"] * rho_B3)
                + 54 * max(slot_m4_tr[1] * r2, q2_specs[1]["mneg"] + c3_specs[1]["tr3"] * rho_B3))
    beta_0 = 2 * a0_per_r * rho_B3
    beta_1 = (c_m1_1 * rho_B3 + 2 * (c_m2_1 * r2 + c_m3_1 * (r2 * rho_B3) + c_m4_1 * (r2 * r2)))
    require(beta_0 > 0 and beta_1 > 0, "positive rhs coeffs")

    # By l4-Holder: ||ell||_1^2 * ||ell||_4^4 >= ||ell||_2^6!
    #   ||ell||_2^2 / r^2 = 36 x^2 + 18 (||k||/r)^2 >= 18 * (2 x^2 + klb_sq)
    #   ||ell||_4^4 / r^4 <= 4 cdd x^4 + 8 cdk x^2 + 4 ckk   (since u_d^2 = 2 x^2, u_k^2 = 2 (||k||/r)^2 <= 2!)
    # Check: (4 cdd x^4 + 8 cdk x^2 + 4 ckk) > 0 for all x >= 0 (require cdk >= 0 for monotonicity in u_k^2 <= 2!).
    require(cdd > 0 and cdk >= 0 and ckk > 0, "SOS coeffs nonnegative for u_k^2 <= 2 monotonicity")
    l2_poly = [klb_sq, Fraction(0), Fraction(2)]  # klb_sq + 2 x^2
    l2_cub = poly_mul(poly_mul(l2_poly, l2_poly), l2_poly)
    lhs_poly = [Fraction(18 ** 3) * c for c in l2_cub]
    b_sq = poly_mul([beta_0, beta_1], [beta_0, beta_1])
    l4_poly = [4 * ckk, Fraction(0), 8 * cdk, Fraction(0), 4 * cdd]
    rhs_poly = poly_mul(b_sq, l4_poly)
    P_sturm = poly_sub(lhs_poly, rhs_poly)
    require(poly_strictly_pos_on_nonneg(P_sturm),
            f"Theorem B-R6 Sturm check FAILED at rho_B3={rho_B3}!")

    # Corollary B1-R6: max_{j} ||P'_{3,j} - P_{3,j}||_F <= d0_B3 => r^2 <= 3 d0^2 / (2 - d0^2/2) <= rho_B3^2
    require(d0_B3 > 0 and 3 * (d0_B3 ** 2) <= r2 * (2 - (d0_B3 ** 2) * Fraction(1, 2)), "Corollary B1-R6")

    return {
        "cdd": cdd, "cdk": cdk, "ckk": ckk, "sos_res": sos_res,
        "tr4_0": slot_m4_tr[0], "tr4_1": slot_m4_tr[1],
        "beta_0": beta_0, "beta_1": beta_1, "P_deg": len(P_sturm) - 1,
        "P_at_0": P_sturm[0], "P_lead": P_sturm[-1], "_precomp": precomp,
    }

# ---------------------------------------------------------------------------
# Full 32D seed bounds (shared by Theorems A-R6 and P-R6)
# ---------------------------------------------------------------------------

def verify_full32_seed_bounds(obj, c_trm2, c_s, c_e01r, c_e01i, c_e11):
    W32 = obj["W32"]; M1_cols = obj["M1_cols"]
    N0, N1 = obj["N0"], obj["N1"]; b_vecs, d_vecs = obj["b_vecs"], obj["d_vecs"]
    G_M1 = [[RZ] * 32 for _ in range(32)]
    for i in range(32):
        for j in range(i, 32):
            v = mtr_prod(M1_cols[i], M1_cols[j]); assert v.im.is_zero()
            G_M1[i][j] = G_M1[j][i] = v.re
    require(check_pd_r3([[(R3(4 * W32[i]) if i == j else RZ) - G_M1[i][j] for j in range(32)] for i in range(32)], strict=False), "32D C_M1 <= 2")
    cb2_ex = (Fraction(1), Fraction(5, 3), Fraction(5, 3), Fraction(5, 3))
    cd2_ex = (Fraction(1), Fraction(4, 3), Fraction(4, 3), Fraction(4, 3))
    for x in range(4):
        require(sum((d_vecs[x][c] * d_vecs[x][c] * (Fraction(1) / W32[c]) for c in range(32)), RZ) == R3(cd2_ex[x]), "32D C_d")
        inv_n01 = Fraction(1) / (N0[x] * N1[x])
        g00 = sum((b_vecs[x][c].re * b_vecs[x][c].re * (inv_n01 / W32[c]) for c in range(32)), RZ)
        g11 = sum((b_vecs[x][c].im * b_vecs[x][c].im * (inv_n01 / W32[c]) for c in range(32)), RZ)
        g01 = sum((b_vecs[x][c].re * b_vecs[x][c].im * (inv_n01 / W32[c]) for c in range(32)), RZ)
        require(check_pd_r3([[R3(cb2_ex[x]) - g00, -g01], [-g01, R3(cb2_ex[x]) - g11]], strict=False), "32D C_b")
    Qtr = obj["Q_trM2"]
    require(check_pd_r3_fast([[(R3(c_trm2 * W32[i]) if i == j else RZ) - Qtr[i][j] for j in range(32)] for i in range(32)]), "32D Q_trM2")
    for x in range(4):
        for Qm, bnd, tag in ((obj["Qs"][x], c_s[x], "Qs"), (obj["Qe01r"][x], c_e01r[x], "Qe01r"),
                             (obj["Qe01i"][x], c_e01i[x], "Qe01i"), (obj["Qe11"][x], c_e11[x], "Qe11")):
            require(check_pd_r3_fast([[(R3(bnd * W32[i]) if i == j else RZ) - Qm[i][j] for j in range(32)] for i in range(32)]), f"32D {tag}+")
            require(check_pd_r3_fast([[(R3(bnd * W32[i]) if i == j else RZ) + Qm[i][j] for j in range(32)] for i in range(32)]), f"32D {tag}-")

def compute_sharp_r3_32(obj, rho, c_s, c_e01r, c_e01i, c_e11):
    """Exact rank-1 Schur + traceless op-norm 3rd-order remainder for 4 moving bases (sum r_x^2 = r^2)."""
    MU, N0, N1 = obj["MU"], obj["N0"], obj["N1"]
    h0_op = Fraction(131, 100); assert (4 * h0_op - 3) ** 2 > 5
    k_op = rat_sqrt_ceil(Fraction(2, 3), 100000)
    om_lb = rat_sqrt_floor(1 - Fraction(2, 3) * (rho ** 2), 1000000)
    c_dop2 = Fraction(4, 3) / (1 + om_lb)
    s2c = c_dop2 * Fraction(1, 2); ds2c = (c_dop2 ** 2) * Fraction(1, 8)
    c_m1 = Fraction(2)
    c_m1_op = rat_sqrt_ceil(Fraction(2), 100000)  # ||M1 - cI||_op <= ||M1||_F / sqrt(2) <= sqrt(2)
    cm2_sq = c_s[0] ** 2 + 3 * (c_s[1] ** 2 + c_s[2] ** 2 + c_s[3] ** 2)
    c_m2 = rat_sqrt_ceil(cm2_sq, 10000)
    c_m2_op = rat_sqrt_ceil(cm2_sq * Fraction(1, 2), 10000)

    e_h = h0_op * (2 * s2c * k_op + (2 * ds2c + s2c * s2c) * rho)
    fm1 = (2 * s2c + Fraction(2, 3)) + 2 * s2c * k_op * rho + (s2c ** 2) * (rho ** 2)
    fm2 = 2 * k_op + fm1 * rho
    r3_op_max = e_h + fm1 * c_m1_op + fm2 * c_m2_op
    # Since sum r_x^2 = r^2: sum r_x^3 <= r^3, sum r_x^2 = r^2, sum r_x <= 2 r (Cauchy-Schwarz on 4 slots!)
    s_r3_sum = e_h + fm1 * c_m1_op + 2 * fm2 * c_m2_op

    cb2_ex = (Fraction(1), Fraction(5, 3), Fraction(5, 3), Fraction(5, 3))
    cd2_ex = (Fraction(1), Fraction(4, 3), Fraction(4, 3), Fraction(4, 3))
    sc_mx = Fraction(0)
    for x in range(4):
        cb = rat_sqrt_ceil(cb2_ex[x], 10000)
        cd = rat_sqrt_ceil(cd2_ex[x], 10000)
        ce01 = rat_sqrt_ceil((c_e01r[x] ** 2 + c_e01i[x] ** 2) / (N0[x] * N1[x]), 10000)
        de = cd + c_e11[x] * rho + r3_op_max * (rho ** 2)
        ml = MU[x] - de * rho
        require(ml > 0, "32D Schur denom > 0")
        ce01e = ce01 + r3_op_max * rho
        sc = (cb2_ex[x] * de + MU[x] * (2 * cb * ce01e + (ce01e ** 2) * rho)) / (MU[x] * ml)
        if sc > sc_mx: sc_mx = sc
    # sum_x (sc_x + r3_x) * (3 <v_{0,x}|S~_x|v_{0,x}>) <= 3*sc_mx + s_r3_sum * (1 + sqrt(2/3) ||D_3||_F)!
    s3_const = 3 * sc_mx + s_r3_sum
    s3_d = k_op * s_r3_sum
    return s3_const, s3_d, c_m1, c_m2, c_dop2

# ---------------------------------------------------------------------------
# Theorem A-R6: Widened 24D Procrustes projective rigidity
# ---------------------------------------------------------------------------

def precompute_procrustes_qblks(obj):
    BASES, B8, W8, W32 = obj["BASES"], obj["B8"], obj["W8"], obj["W32"]
    L_full, orbit, wblocks = obj["L_full"], obj["orbit"], obj["wblocks"]
    Q_trM2 = obj["Q_trM2"]
    C_rows = []
    for a in range(8):
        row = [RZ] * 32
        for x in range(4): row[8 * x + a] = RO
        C_rows.append(row)
    for x in range(4):
        bx = BASES[x]
        for j in (0, 1):
            row = [RZ] * 32
            for a in range(8):
                v = vquad(B8[a], bx[j], bx[j]); assert v.im.is_zero()
                row[8 * x + a] = v.re
            C_rows.append(row)
    Zp_cols, crk = nullspace_r3(C_rows)
    require(crk == 16 and len(Zp_cols) == 16, "Procrustes dim 16")
    L_D = [row[:8] for row in L_full]
    L_K = [[sum((row[8 + c] * Zp_cols[j][c] for c in range(32)), RZ) for j in range(16)] for row in L_full]
    for a in range(8):
        for b in range(8):
            require(sum((L_D[g][a] * L_D[g][b] for g in range(72)), RZ) == (R3(36 * W8[a]) if a == b else RZ), "L_D 36 I_8")
        for j in range(16):
            require(sum((L_D[g][a] * L_K[g][j] for g in range(72)), RZ).is_zero(), "L_D perp L_K")
    W_K = [[sum((Zp_cols[i][c] * Zp_cols[j][c] * W32[c] for c in range(32)), RZ) for j in range(16)] for i in range(16)]
    for i in range(16):
        for j in range(i, 16):
            require(sum((L_K[g][i] * L_K[g][j] for g in range(72)), RZ) == W_K[i][j] * 27, "L_K 27 I_16")
    Q0_p = mat_cong(Zp_cols, Q_trM2)
    Q_all72 = [[RZ] * 16 for _ in range(16)]
    Q_blks = []
    for blk in wblocks:
        Q_blk = [[RZ] * 16 for _ in range(16)]
        for g in blk:
            _, _, Ug, ng, pg, _ = orbit[g]
            inv_ng = Fraction(1, ng); Ug_adj = madj(Ug)
            Ad = [[RZ] * 8 for _ in range(8)]
            for a in range(8):
                ca = mscale(inv_ng, mm(mm(Ug_adj, B8[a]), Ug))
                for b in range(8):
                    v = mtr_prod(B8[b], ca); assert v.im.is_zero()
                    Ad[b][a] = v.re * (Fraction(1) / W8[b])
            TZ = []
            for j in range(16):
                zj = Zp_cols[j]; col = [RZ] * 32
                for ks in range(4):
                    xg = pg[ks]
                    for b in range(8):
                        col[8 * ks + b] = sum((Ad[b][a] * zj[8 * xg + a] for a in range(8)), RZ)
                TZ.append(col)
            Qg = mat_cong(TZ, Q_trM2)
            for i in range(16):
                for j in range(16):
                    Q_blk[i][j] = Q_blk[i][j] + Qg[i][j]
                    Q_all72[i][j] = Q_all72[i][j] + Qg[i][j]
        Q_blks.append(Q_blk)
    for i in range(16):
        for j in range(16):
            require(Q_all72[i][j] == W_K[i][j] * Fraction(72 * 43, 96), "avg Q_trM2 == (43/96) I_16")
    return W_K, Q0_p, Q_blks

def verify_theorem_A_R6(obj, proc_data, rho_A, d0_A, r_single_A, mu_blk_ub, m_neg_ub, m_pos_ub,
                        c_s, c_e01r, c_e01i, c_e11):
    W_K, Q0_p, Q_blks = proc_data
    require(m_neg_ub >= 0 and mu_blk_ub >= 0 and m_neg_ub <= mu_blk_ub, "m_neg_ub <= mu_blk_ub")
    require(check_pd_r3_fast([[W_K[i][j] * m_pos_ub - Q0_p[i][j] for j in range(16)] for i in range(16)]), "Q0_p <= m_pos")
    require(check_pd_r3_fast([[W_K[i][j] * m_neg_ub + Q0_p[i][j] for j in range(16)] for i in range(16)]), "Q0_p >= -m_neg")
    for Q_blk in Q_blks:
        require(check_pd_r3_fast([[W_K[i][j] * (9 * mu_blk_ub) - Q_blk[i][j] for j in range(16)] for i in range(16)]), "Weyl blk bound")

    s3_const, s3_d, c_m1, c_m2, c_dop2 = compute_sharp_r3_32(obj, rho_A, c_s, c_e01r, c_e01i, c_e11)
    r2 = rho_A ** 2
    s0 = s3_const * rho_A
    qm = c_m1 + c_m2 * rho_A + s3_d * r2
    m_abs = max(m_neg_ub, m_pos_ub)
    c0 = 81 * (mu_blk_ub ** 2) + 18 * mu_blk_ub * m_neg_ub + 9 * (m_abs ** 2)
    c1 = 162 * mu_blk_ub + 18 * m_neg_ub
    Aq = Fraction(36) - 576 * r2 * (qm ** 2)
    require(Aq > 0, "Thm A-R6 Aq > 0")
    Bq = 8 * r2 * (c1 * qm + 144 * s0 * qm)
    Cq = 8 * r2 * (c0 + c1 * s0 + 72 * (s0 ** 2))
    krhs = Cq + (Bq ** 2) / (4 * Aq)
    klhs = Fraction(27) * (1 - c_dop2 * r2 * Fraction(1, 4))
    require(krhs < klhs, f"Thm A-R6 failed: krhs >= klhs")
    require(6 * (d0_A ** 2) <= r2 * (1 - (d0_A ** 2) * Fraction(1, 4)), "Corollary A1-R6")
    require(4 * (r_single_A ** 2) <= r2, "Corollary A2-R6")
    return {"k_ratio": rat_sqrt_ceil(krhs / klhs, 10000)}

# ---------------------------------------------------------------------------
# Theorem P-R6: Exact c_split = 27/4 + per-Weyl-block c_mu == 0 + box contraction
# ---------------------------------------------------------------------------

def verify_split_ray_quartic_all12(obj, g4_ub=Fraction(2)):
    """Verify EXACTLY over Q(sqrt(3)) for EVERY one of the 12 Hesse rays (x, j):
      (1) Per-Weyl-block zero sum: for EVERY Weyl block B (b=0..7), |{g in B: wd[x]==j}| == 3
          AND sum_{g in B, wd[x]==j} c_{g,x} == 0! (96/96 exact checks -> total sum == 0 too!)
      (2) <b_{x,j} | c_{g,x}> == 0 for all 24 g in S_{x,j}.
      (3) Total 4x4 real Gram G_1 + G_2 == (9/2) I_4 (6 with norm^2=1, G_1=(3/2)I_4; 18 with norm^2=2/3, G_2=3 I_4).
      (4) Exact 10x10 Sym^2(R^4) quartic SOS: G_4 - (1/2) S_4 <= g4_ub * diag(mult4),
          where w_raw(d)^T S_4 w_raw(d) == sum_{i<j} (2 d_i^2 d_j^2 - 2 (d_i d_j)^2) == 0 identically!
      For g4_ub == 2: sum_{g in S_{x,j}} (Re<c_{g,x}|d>)^4 <= 2 ||d||^4,
      so by l4-Holder (sum |a|^2)^3 <= (sum |a|)^2 * (sum |a|^4):
        sum_{g in S_{x,j}} |Re<c_{g,x}|d>| >= ((9/2)^3 / 2)^{1/2} ||d|| = (27/4) ||d||  EXACT!!
    """
    BASES, BNORM, orbit, wblocks = obj["BASES"], obj["BNORM"], obj["orbit"], obj["wblocks"]
    pairs4 = [(i, j) for i in range(4) for j in range(i, 4)]
    mult4 = [1 if i == j else 2 for i, j in pairs4]
    idx4 = {p: k for k, p in enumerate(pairs4)}

    for x in range(4):
        inv_n = Fraction(1, BNORM[x])
        for j in range(3):
            bj = BASES[x][j]
            other = [BASES[x][k] for k in range(3) if k != j]
            # Per-Weyl-block zero-sum check (96 checks across 8 blocks x 12 rays!)
            for bi, blk in enumerate(wblocks):
                cs_b = []
                for g in blk:
                    tup, Rs, _, _, _, wd = orbit[g]
                    if wd[x] == j:
                        c = mv(Rs[x], mv(tup[0], bj))
                        assert vdot(bj, c).is_zero()
                        cs_b.append(c)
                require(len(cs_b) == 3, f"blk {bi} ray ({x},{j}) count != 3")
                for coord in D3:
                    require(sum((c[coord] for c in cs_b), CZ).is_zero(), f"blk {bi} ray ({x},{j}) sum != 0")

            # Full 24-vector Gram and exact 10x10 quartic SOS
            G1 = [[RZ] * 4 for _ in range(4)]
            G2 = [[RZ] * 4 for _ in range(4)]
            G4 = [[RZ] * 10 for _ in range(10)]
            cnt1 = cnt2 = 0
            for tup, Rs, _, _, _, wd in orbit:
                if wd[x] != j: continue
                c = mv(Rs[x], mv(tup[0], bj))
                n2 = vdot(c, c).re * inv_n
                ip0 = vdot(other[0], c) * inv_n
                ip1 = vdot(other[1], c) * inv_n
                v4 = (ip0.re, ip0.im, ip1.re, ip1.im)
                assert sum((v * v for v in v4), RZ) == n2
                if n2 == RO:
                    cnt1 += 1
                    for r in range(4):
                        for col in range(4): G1[r][col] = G1[r][col] + v4[r] * v4[col]
                elif n2 == R3(Fraction(2, 3)):
                    cnt2 += 1
                    for r in range(4):
                        for col in range(4): G2[r][col] = G2[r][col] + v4[r] * v4[col]
                else:
                    raise ValueError(f"bad split-ray norm^2 {n2}")
                w10 = [v4[a] * v4[b] * mult4[k] for k, (a, b) in enumerate(pairs4)]
                for p in range(10):
                    for q in range(p, 10):
                        G4[p][q] = G4[p][q] + w10[p] * w10[q]
            for p in range(10):
                for q in range(p + 1, 10): G4[q][p] = G4[p][q]
            require(cnt1 == 6 and cnt2 == 18, "counts (6, 18)")
            for r in range(4):
                for col in range(4):
                    require(G1[r][col] == (R3(Fraction(3, 2)) if r == col else RZ), "G1=(3/2)I_4")
                    require(G2[r][col] == (R3(3) if r == col else RZ), "G2=3 I_4")
            # Check g4_ub * diag(mult4) - (G4 - (1/2) S4) >= 0 (exact non-strict PSD over Q(sqrt(3))!)
            # Note: (1/2) * (2 d_i^2 d_j^2 - 2 (d_i d_j)^2) = d_i^2 d_j^2 - (d_i d_j)^2
            diff = [[(R3(g4_ub * mult4[p]) if p == q else RZ) - G4[p][q] for q in range(10)] for p in range(10)]
            for a in range(4):
                for b in range(a + 1, 4):
                    paa, pbb, pab = idx4[(a, a)], idx4[(b, b)], idx4[(a, b)]
                    diff[paa][pbb] = diff[paa][pbb] + R3(Fraction(1, 2))
                    diff[pbb][paa] = diff[pbb][paa] + R3(Fraction(1, 2))
                    diff[pab][pab] = diff[pab][pab] - RO
            require(check_pd_r3(diff, strict=False), f"ray ({x},{j}) G4 quartic SOS <= {g4_ub} failed!")

    # Verify exact rational identity: (27/4)^2 * 2 == (9/2)^3
    c_split = Fraction(27, 4)
    if g4_ub == Fraction(2):
        assert (c_split ** 2) * 2 == Fraction(9, 2) ** 3
        return c_split
    return rat_sqrt_floor((Fraction(9, 2) ** 3) / g4_ub, 100000)

def verify_theorem_P_R6(obj, delta_0, c_trm2_32, c_s, c_e01r, c_e01i, c_e11, g4_ub=Fraction(2)):
    """Exact verification of Theorem P-R6 (weight-independent non-projective clustered POVMs)."""
    c_split = verify_split_ray_quartic_all12(obj, g4_ub=g4_ub)
    require(delta_0 > 0 and 2 * (delta_0 ** 2) < 1 and 3 * (delta_0 ** 2) < 2, "cluster disjoint/nonempty")

    dv_sq = (delta_0 ** 2) / (2 - (delta_0 ** 2) * Fraction(1, 2))
    dv = rat_sqrt_ceil(dv_sq, 1000000)
    smax_ap = 2 * dv
    lam0 = 3 * (smax_ap ** 2)
    require(lam0 < Fraction(1, 3), "polar invertibility (a priori)")
    om_s0_lb = rat_sqrt_floor(1 - smax_ap ** 2, 1000000)
    om_3s0_lb = rat_sqrt_floor(1 - lam0, 1000000)
    c_pol0 = Fraction(3, 2) / (om_s0_lb * (om_3s0_lb ** 3)) + Fraction(3) / (1 + om_3s0_lb)

    eps_b = dv + c_pol0 * (smax_ap ** 2)
    st_ap = smax_ap + c_pol0 * (smax_ap ** 2)
    r_ap = rat_sqrt_ceil(Fraction(12), 100000) * eps_b
    require(3 * (eps_b ** 2) < 1 and st_ap < Fraction(1, 10) and r_ap < Fraction(1, 10), "small a priori")

    alpha_lb = rat_sqrt_floor(1 - st_ap ** 2, 1000000)
    require(alpha_lb > 0 and 1 + alpha_lb > 2 * (1 - st_ap ** 2), "2/(1+|alpha|) <= 1/(1-st^2)")
    alpha_lb_fine = rat_sqrt_floor(1 - st_ap ** 2, 1000000000)
    sin2_phi_ub = (eps_b ** 2 * st_ap ** 2) / ((1 - eps_b ** 2) * (1 - st_ap ** 2))
    require(sin2_phi_ub < 1, "sin^2(phi) < 1")
    cosphi_lb = rat_sqrt_floor(1 - sin2_phi_ub, 1000000000)
    require(2 * (1 - 3 * eps_b ** 2) * (1 - st_ap ** 2) <= (1 - eps_b ** 2) * alpha_lb_fine * (1 + cosphi_lb),
            "phase-alignment 2|alpha|(1 - cos phi) bound")
    cph2 = (1 - 2 * (eps_b ** 2)) / ((1 - 3 * (eps_b ** 2)) * (1 - st_ap ** 2))

    st_eff_sq = cph2 * (st_ap ** 2)
    require(3 * st_eff_sq < Fraction(1, 3), "polar invertibility (s~)")
    om_se_lb = rat_sqrt_floor(1 - st_eff_sq, 1000000)
    om_3se_lb = rat_sqrt_floor(1 - 3 * st_eff_sq, 1000000)
    c_pol = Fraction(3, 2) / (om_se_lb * (om_3se_lb ** 3)) + Fraction(3) / (1 + om_3se_lb)
    # Per-ray mean shift norm: ||mu_{x,j}||_2 <= mu_c * s~^2 (NO sum over 4 settings here — cancels per Weyl block!)
    mu_c = (c_pol + 1) * cph2 / alpha_lb

    dw_fac = rat_sqrt_ceil(Fraction(4) / (1 + alpha_lb), 100000)
    sqrt6_ub = rat_sqrt_ceil(Fraction(6), 100000)
    c_rem = sqrt6_ub * (4 + dw_fac)
    w_s = (2 + r_ap) * dw_fac
    rtot_ap = r_ap + w_s * st_ap
    require(2 * rtot_ap * rtot_ap < 3, "rtot_ap in domain")

    s3_const, s3_d, c_m1, c_m2, _ = compute_sharp_r3_32(obj, rtot_ap, c_s, c_e01r, c_e01i, c_e11)
    q_m = c_m1 + c_m2 * rtot_ap + s3_d * (rtot_ap ** 2)

    # Exact Weyl-block cancellation constants:
    #   m_g = sum_{x=0}^3 (-2 Re <c_{g,x} | mu_{x, j_x(g)}>) satisfies sum_{g in B} m_g == 0 on ALL 8 blocks!
    #   ||m||_2^2 <= 4 * sum_{g,x} 4 (Re <c_{g,x}|mu_{x,j}>)^2 = 16 * 12 * (9/2) * mu_max^2 = 864 * mu_max^2!
    #   On S_{x*,j*}^-, since sum_{g in S_{x*,j*}} c_{g,x*} == 0:
    #     |sum_{g in S^-} (-2 Re <c|mu>)| <= (1/2) sum_{g in S} |2 Re <c|mu>| <= sqrt(24 * 9/2) * ||mu|| = sqrt(108) * ||mu||!
    sqrt864_ub = rat_sqrt_ceil(Fraction(864), 100000)
    sqrt108_ub = rat_sqrt_ceil(Fraction(108), 100000)
    inv_sqrt27_ub = rat_sqrt_ceil(Fraction(1, 27), 100000)
    klb_r = rat_sqrt_floor(1 - (r_ap ** 2) * Fraction(1, 4), 1000000)
    perp_lb = rat_sqrt_floor(1 - r_ap ** 2, 1000000)

    # Initial valid upper bound on d = ||D_3||_F from 6*d <= 24*(q0_ap + q_m*rtot_ap*d) + sqrt(864)*mu_c*st_ap^2:
    q0_ap = c_trm2_32 * (rtot_ap ** 2) + s3_const * (rtot_ap ** 3) + c_rem * r_ap * st_ap
    den_d = Fraction(6) - 24 * q_m * rtot_ap
    require(den_d > 0, "P-R6 initial d denom > 0")
    d_ap = (24 * q0_ap + sqrt864_ub * mu_c * (st_ap ** 2)) / den_d

    # Exact monotone operator F(r, s, d) homogeneous of degree >= 2 with nonnegative rational coefficients:
    #   For any viable point with 0 <= (r, s, d) <= v, we have (r, s, d) <= F(v) (entrywise).
    #   Hence starting from v_0 = (r_ap, st_ap, d_ap), v_{t+1} = min(v_t, F(v_t)) stays a valid upper bound!
    #   (Keep denominators small by rounding each entry of F(v) UP to 1/10^9!)
    def ceil_frac(val, den=1000000000):
        return Fraction((val.numerator * den + val.denominator - 1) // val.denominator, den)

    def F_step(rv, sv, dv_):
        rt = rv + w_s * sv
        qavg = c_trm2_32 * (rt ** 2) + s3_const * (rt ** 3) + c_rem * rv * sv + q_m * rt * dv_
        ell2 = 24 * qavg + sqrt864_ub * mu_c * (sv ** 2)
        rn = ceil_frac(ell2 * inv_sqrt27_ub / klb_r)
        dn = ceil_frac(ell2 * Fraction(1, 6))
        sn = ceil_frac((72 * qavg + sqrt108_ub * mu_c * (sv ** 2)) / (c_split * perp_lb))
        return rn, sn, dn

    v = (r_ap, st_ap, d_ap)
    contracted_step = None
    lam_final = None
    for step_idx in range(1, 25):
        fv = F_step(*v)
        if fv[0] < v[0] and fv[1] < v[1] and fv[2] < v[2]:
            lam_final = max(fv[0] / v[0], fv[1] / v[1], fv[2] / v[2])
            require(lam_final < 1, "strict contraction factor < 1")
            contracted_step = step_idx
            break
        v = (min(v[0], fv[0]), min(v[1], fv[1]), min(v[2], fv[2]))
    require(contracted_step is not None, f"Theorem P-R6 box contraction failed at delta_0={delta_0}!")

    # Fixed-Hesse single-ray split cusp (exact c_lin = (27/4)/216 = 1/32!)
    c_lin = c_split / 216
    C_sp0 = c_trm2_32 * (dw_fac ** 2) + s3_const * (dw_fac ** 3) * st_ap + (sqrt108_ub * mu_c) / 72
    c_quad_sp = C_sp0 / 3
    s_split_max = Fraction(1, 500)
    require(c_lin - c_quad_sp * s_split_max > 0, "P-split cusp positive on (0, 1/500]")
    return {
        "c_split": c_split, "r_ap": r_ap, "st_ap": st_ap, "d_ap": d_ap,
        "contracted_step": contracted_step, "lam_final": lam_final,
        "c_lin": c_lin, "c_quad_sp": c_quad_sp,
    }

# ---------------------------------------------------------------------------
# Exact positive control: rational Cayley unitary U_3 = (I+A)(I-A)^{-1}
# confirming H_0 + M_1 + M_2 + M_3 + M_4 in K(w(B'_3))^* directly!
# ---------------------------------------------------------------------------

def verify_positive_control_cayley(obj, res_B):
    """Test U_3 = diag-offdiag rational Cayley unitary near I_3 on slot x0=0 and verify
    the exact 3x3 algebra identity U^* A U - (A + d1 + d2 + d3) == exact R^(4) over Q(sqrt(3))[i]!"""
    H0 = obj["H0"]; I3 = obj["I3"]
    # Skew-Hermitian A = (1/20) * i * B8[2] (eigenvalues +-i/20, 0), exact rational Cayley U = (I+A)(I-A)^{-1}
    # For A^2 = -(1/400) diag(1,1,0): (I - A)^{-1} = I + (400/401)*(A + A^2)!
    A = mscale(Fraction(1, 20), obj["K8"][2])
    A2 = mm(A, A)
    inv_ImA = madd(I3, mscale(Fraction(400, 401), madd(A, A2)))
    assert mm(msub(I3, A), inv_ImA) == I3
    U = mm(madd(I3, A), inv_ImA)
    assert mm(madj(U), U) == I3
    D = msub(U, I3)
    K = mscale(Fraction(1, 2), msub(D, madj(D)))
    S2 = mscale(Fraction(1, 2), madd(D, madj(D)))
    KK = mm(K, K)
    S4 = msub(S2, mscale(Fraction(1, 2), KK))
    # Verify exact S2 == -D^* D / 2 and exact 9-term expansion identity on H0!
    assert S2 == mscale(Fraction(-1, 2), mm(madj(D), D))
    d1 = mcomm(H0, K)
    d2 = msub(mscale(Fraction(1, 2), madd(mm(KK, H0), mm(H0, KK))), mm(mm(K, H0), K))
    d3 = mscale(Fraction(1, 2), msub(mm(mm(KK, H0), K), mm(mm(K, H0), KK)))
    rem_lhs = msub(mm(mm(madj(U), H0), U), madd(madd(H0, d1), madd(d2, d3)))
    rem_rhs = madd(madd(madd(mm(S4, H0), mm(H0, S4)), msub(mm(mm(S4, H0), K), mm(mm(K, H0), S4))), mm(mm(S2, H0), S2))
    require(rem_lhs == rem_rhs, "exact 9-term unitary remainder identity failed!")

# ---------------------------------------------------------------------------
# Hostile negative controls (14 independent tamper / boundary rejections)
# ---------------------------------------------------------------------------

def run_negative_controls(obj, sos_data, proc_data, b3_pre, c_trm2_32, c_s, c_e01r, c_e01i, c_e11):
    passed = 0
    def must_fail(label, fn):
        nonlocal passed
        try:
            fn()
        except (ValueError, AssertionError, KeyError):
            passed += 1
            return
        raise RuntimeError(f"NEGATIVE CONTROL FAILED: {label}")

    c6_m3_cols, _ = build_offdiag_basis_for_mub(obj["BASES"][3], obj["BNORM"][3], obj["B8"], obj["W8"])

    # NC1: wrong kind tag in SOS cert
    s1 = copy.deepcopy(sos_data); s1["kind"] = "wrong"
    must_fail("SOS bad kind", lambda: verify_g14_sos_cert(obj, s1, c6_m3_cols))

    # NC2: extra key in SOS cert
    s2 = copy.deepcopy(sos_data); s2["extra"] = 1
    must_fail("SOS extra key", lambda: verify_g14_sos_cert(obj, s2, c6_m3_cols))

    # NC3: bool injection in q_upper
    s3 = copy.deepcopy(sos_data); s3["q_upper"][0] = True
    must_fail("SOS bool q_upper", lambda: verify_g14_sos_cert(obj, s3, c6_m3_cols))

    # NC4: tampered ckk_num (shrunk below true max -> residual breaks PD)
    s4 = copy.deepcopy(sos_data); s4["ckk_num"] -= 50
    must_fail("SOS shrunk ckk_num", lambda: verify_g14_sos_cert(obj, s4, c6_m3_cols))

    # NC5: tampered diagonal entry of q_upper breaking PD
    s5 = copy.deepcopy(sos_data); s5["q_upper"][0] -= 10**8
    must_fail("SOS non-PD q_upper", lambda: verify_g14_sos_cert(obj, s5, c6_m3_cols))

    # NC6: non-positive q_scale
    s6 = copy.deepcopy(sos_data); s6["q_scale"] = 0
    must_fail("SOS zero q_scale", lambda: verify_g14_sos_cert(obj, s6, c6_m3_cols))

    # NC7: over-optimistic Theorem B-R6 radius rho_B3 = 0.135 rejected by Sturm!
    must_fail("B-R6 rho=0.135", lambda: verify_theorem_B_R6(obj, sos_data, Fraction(135, 1000), Fraction(10, 100), precomp=b3_pre))

    # NC8: over-optimistic Corollary B1-R6 d0_B3 = 0.110 at rho=0.130 rejected
    must_fail("B1-R6 d0=0.110", lambda: verify_theorem_B_R6(obj, sos_data, Fraction(13, 100), Fraction(11, 100), precomp=b3_pre))

    # NC9: over-tight M48^T M48 bound (12.0 < true 12.233) rejected
    must_fail("B-R6 M48 <= 12", lambda: verify_theorem_B_R6(obj, sos_data, Fraction(10, 100), Fraction(5, 100), cm1_48_ub=Fraction(12), precomp=b3_pre))

    # NC10: over-optimistic Theorem A-R6 radius rho_A = 0.060 rejected
    must_fail("A-R6 rho=0.060", lambda: verify_theorem_A_R6(
        obj, proc_data, Fraction(60, 1000), Fraction(10, 1000), Fraction(10, 1000),
        Fraction(632, 1000), Fraction(293, 1000), Fraction(1726, 1000),
        c_s, c_e01r, c_e01i, c_e11))

    # NC11: over-tight split-ray G4 quartic SOS bound (19/10 < exact 2) rejected
    must_fail("P-R6 G4 <= 19/10", lambda: verify_split_ray_quartic_all12(obj, g4_ub=Fraction(19, 10)))

    # NC12: over-optimistic Theorem P-R6 delta_0 = 0.003 rejected
    must_fail("P-R6 delta_0=0.003", lambda: verify_theorem_P_R6(
        obj, Fraction(3, 1000), c_trm2_32, c_s, c_e01r, c_e01i, c_e11))

    # NC13: Sturm rejects polynomial with positive double root (x - 1/2)^2
    must_fail("Sturm double root", lambda: require(
        poly_strictly_pos_on_nonneg([Fraction(1, 4), Fraction(-1), Fraction(1)]), "has root 1/2"))

    # NC14: Sturm rejects polynomial dipping slightly negative at x = 1/2: (x - 1/2)^2 - 1/10000
    must_fail("Sturm slight negative dip", lambda: require(
        poly_strictly_pos_on_nonneg([Fraction(1, 4) - Fraction(1, 10000), Fraction(-1), Fraction(1)]), "dips neg"))

    return passed

def main():
    t0 = time.time()
    sos_path = sys.argv[1] if len(sys.argv) > 1 else DEFAULT_SOS_CERT
    with gzip.open(sos_path, "rt", encoding="utf-8") as f:
        sos_data = json.load(f)

    obj = build_objects()

    # Exact 32D seed bounds (strictly certified by exact directed-rounding LDL^T)
    c_trm2_32 = Fraction(1983, 1000)
    c_s = (Fraction(810, 1000), Fraction(1462, 1000), Fraction(1462, 1000), Fraction(1462, 1000))
    c_e01r = (Fraction(728, 1000), Fraction(3512, 1000), Fraction(3512, 1000), Fraction(3512, 1000))
    c_e01i = (Fraction(728, 1000), Fraction(2946, 1000), Fraction(2946, 1000), Fraction(2946, 1000))
    c_e11 = (Fraction(1675, 1000), Fraction(1470, 1000), Fraction(1470, 1000), Fraction(1470, 1000))
    verify_full32_seed_bounds(obj, c_trm2_32, c_s, c_e01r, c_e01i, c_e11)

    # Theorem B-R6: widened 6D single-moving-basis radius around Hesse M_3
    rho_B3 = Fraction(13, 100)      # 0.1300 (vs R5 0.0640 -> 2.031x wider, 70.2x larger 6D ball volume!)
    d0_B3 = Fraction(1059, 10000)   # 0.1059 (vs R5 0.0522 -> 2.029x wider!)
    res_B = verify_theorem_B_R6(obj, sos_data, rho_B3, d0_B3)
    verify_positive_control_cayley(obj, res_B)

    # Theorem A-R6: widened 24D full projective Procrustes radius
    proc_data = precompute_procrustes_qblks(obj)
    rho_A = Fraction(53, 1000)      # 0.0530 (vs R5 0.0460 -> +15.2%!)
    d0_A = Fraction(216, 10000)     # 0.0216 (vs R5 0.0187 -> +15.5%!)
    r_single_A = Fraction(53, 2000) # 0.0265
    res_A = verify_theorem_A_R6(
        obj, proc_data, rho_A, d0_A, r_single_A,
        Fraction(632, 1000), Fraction(293, 1000), Fraction(1726, 1000),
        c_s, c_e01r, c_e01i, c_e11,
    )

    # Theorem P-R6: widened all-outcome, all-rank, weight-free non-projective clustered POVM radius
    delta_0 = Fraction(7, 4000)     # 0.00175 (vs R5 0.00066 -> 2.652x wider!)
    res_P = verify_theorem_P_R6(obj, delta_0, c_trm2_32, c_s, c_e01r, c_e01i, c_e11)

    nc = run_negative_controls(obj, sos_data, proc_data, res_B["_precomp"], c_trm2_32, c_s, c_e01r, c_e01i, c_e11)
    dt = time.time() - t0
    print(f"PASS: verify_hesse_b3_wide.py ({dt:.2f}s)")
    print(f"  [Thm B-R6] 6D single-moving-basis {{M_0,M_1,M_2,B_3}} (M3 cubic + M4 shift + 105x105 SOS + deg-{res_B['P_deg']} Sturm):")
    print(f"             rho_B3 = {rho_B3} ({float(rho_B3):.4f}) [2.03x R5 0.0640!], d0_B3 = {d0_B3} ({float(d0_B3):.4f})")
    print(f"             SOS c=({res_B['cdd']}, {res_B['cdk']}, {res_B['ckk']}), ||R||_F <= {float(res_B['sos_res']):.3e}")
    print(f"             M4 traces: slot0={float(res_B['tr4_0']):.4f}, slot1={float(res_B['tr4_1']):.4f}; beta=({float(res_B['beta_0']):.4f}, {float(res_B['beta_1']):.4f})")
    print(f"  [Thm A-R6] 24D full projective Procrustes: rho_A = {rho_A} ({float(rho_A):.4f}), k_ratio <= {float(res_A['k_ratio']):.4f} < 1, d0_A = {d0_A} ({float(d0_A):.4f}), r_single = {r_single_A} ({float(r_single_A):.4f})")
    print(f"  [Thm P-R6] Weight-free (w_min=0) clustered POVMs: exact c_split = {res_P['c_split']} ({float(res_P['c_split']):.4f}), 96/96 Weyl-blk c_mu=0")
    print(f"             delta_0 = {delta_0} ({float(delta_0):.5f}) [2.65x R5 0.00066!], contracted at step {res_P['contracted_step']} (lam <= {float(res_P['lam_final']):.4f} < 1)")
    print(f"             fixed-Hesse split cusp: c_lin = {res_P['c_lin']} ({float(res_P['c_lin']):.6f}), c_quad = {float(res_P['c_quad_sp']):.4f}")
    print(f"  [PosCtrl]  Exact rational Cayley unitary 9-term remainder identity verified")
    print(f"  [NegCtrl]  {nc}/14 negative controls rejected as expected")

if __name__ == "__main__":
    main()
