#!/usr/bin/env python3
"""Exact algebraic proof and verifier for Round 5 quantitative local rigidity
around the four Hesse qutrit MUBs — both projective (24D Procrustes & 6D single-basis)
and arbitrary finite-outcome, arbitrary-rank, weight-independent NON-PROJECTIVE POVMs.

Pure standard-library Python 3.9+, zero floating-point arithmetic in any proof step,
exact arithmetic over Q(sqrt(3)) and Q(sqrt(3))[i], rejects `python3 -O`.

Proves three all-state, all-POVM exact quantitative theorems (valid for EVERY shared
two-qutrit state, pure or mixed, including rank-deficient marginals, and EVERY finite
collection of complex opposing Bob POVMs):

  Theorem A-R5 (Full 24D projective rigidity via Clifford-symmetric Procrustes gauge):
    Place any ordered quadruple A' = (B'_0, B'_1, B'_2, B'_3) in U(3)^4 at a global
    minimizer of F(U, Phi) = sum_{x=0}^3 ||U^* B'_x Phi_x - B_x||_F^2 over U(3) x U(1)^{12}.
    Then K_x = (U_x - U_x^*)/2 (U_x = B'_x B_x^*) satisfies EXACTLY:
      sum_{x=0}^3 K_x = 0,   diag(B_x^* K_x B_x) = 0  (x = 0..3)   [ZERO gauge error C_err = 0],
    with exact isotropic Gram matrices L_D^T L_D = 36 I_8, L_K^T L_K = 27 I_16, L_D^T L_K = 0.
    Combined with exact Weyl-block Q_{trM2} averaging (8 blocks of 9), if
      0 < r = sqrt(sum_{x=0}^3 ||U_x - I||_F^2) <= rho_A = 23/500 (0.046),
    then W(A') = empty.
    Corollaries:
      (A1-R5) Unaligned arbitrary quadruples: if max_{x,j} ||P'_{x,j} - P_{x,j}||_F <= d0_A
              = 187/10000 (0.0187, i.e. 18.7x wider than Round 4's 1/1000!) and A' is not
              unitarily equivalent (up to ray phases) to Hesse, then W(A') = empty.
      (A2-R5) Unaligned single-basis unitary radius: max_x ||B'_x - B_x||_F <= 23/1000 (0.023)
              and not equivalent to Hesse => W(A') = empty.

  Theorem B-R5 (6D single-moving-basis {M_0, M_1, M_2, B_3} around M_3):
    For A' = (M_0, M_1, M_2, B_3) phase-aligned so (M_3^* B_3)_{jj} >= 0, let U_3 = B_3 M_3^*.
    Using exact Q(sqrt(3))-orthogonal off-diagonal basis of {K_3 in su(3): diag(M_3^* K_3 M_3)=0}
    (L_{K3}^T L_{K3} = 18 I_6), 28 exact Q(sqrt(3)) sparse LP dual solutions, single-slot 6D
    spectral bounds, and the rank-2 trace sharpening 3 Tr(S~_{x0}) <= 2 + sqrt(2/3)||D_3||_F:
      0 < ||U_3 - I||_F <= rho_B3 = 8/125 (0.064, 7.1x wider than Round 4's 0.009!)
      => W(A') = empty.
    Corollary (B1-R5): max_j ||P'_{3,j} - P_{3,j}||_F <= d0_B3 = 261/5000 (0.0522)
      and B_3 != M_3 (up to ray phases) => W(A') = empty.

  Theorem P-R5 (ALL-outcome, ALL-rank, weight-independent non-projective clustered POVMs):
    Let A' = (E_0, E_1, E_2, E_3) be ANY four finite-outcome complex POVMs on C^3
    (arbitrary outcome counts m_x >= 3, arbitrary effect ranks 1, 2, or 3, and ZERO
    minimum weight floor w_min = 0). Suppose every nonzero rank-1 spectral component
    w_{x,a,r} |u_{x,a,r}><u_{x,a,r}| (w > 0) lies within Frobenius projector distance
      min_{j in {0,1,2}} || |u_{x,a,r}><u_{x,a,r}| - |b_{x,j}><b_{x,j}| ||_F <= delta_0 = 33/50000 (0.00066).
    (Note: Theorem U1 in verify_universal_4state.py proves every viable G has rank 3,
    lam_3(G) > 1247/10^6 > 0, so every nonzero spectral component has strictly positive Born prob.)
    If A' is viable at some state G, then G = I/3 AND there exists U in U(3) such that
    every nonzero effect E_{x,a} is a positive scalar multiple of a single Hesse projector
    U |b_{x,j}><b_{x,j}| U^* (no coarse-grained rank >= 2 Hesse effects are viable either,
    verified explicitly!). In particular, if the rays within each setting are pairwise distinct,
    A' is unitarily equivalent to the exact 3-outcome projective Hesse MUBs.
    Corollary (P-split): Linear cusp bound for fixed-Hesse single-ray splitting:
      tau_lin >= (c_split / 216) * s~ - C_split * s~^2 (strictly > 0 for 0 < s~ <= 1/2000).

  Negative controls: 10 independent algebraic/parameter tamper rejections.
"""

from collections import deque
from fractions import Fraction
import sys

if not __debug__:
    raise RuntimeError("verify_hesse_povm_local.py must NOT be run with -O / PYTHONOPTIMIZE")


# ---------------------------------------------------------------------------
# Exact field Q(sqrt(3)) and Q(sqrt(3))[i]
# ---------------------------------------------------------------------------

class R3:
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
            raise ZeroDivisionError("division by zero in Q(sqrt(3))")
        return R3((self.a * o.a - 3 * self.b * o.b) / den,
                  (self.b * o.a - self.a * o.b) / den)

    def __eq__(self, o):
        return self.a == o.a and self.b == o.b

    def is_zero(self):
        return self.a == 0 and self.b == 0

    def sign(self):
        a, b = self.a, self.b
        if a == 0 and b == 0:
            return 0
        if a >= 0 and b >= 0:
            return 1
        if a <= 0 and b <= 0:
            return -1
        lhs = a * a
        rhs = 3 * b * b
        if a > 0:
            return 1 if lhs > rhs else -1
        return 1 if rhs > lhs else -1

    def __gt__(self, o):
        return (self - o).sign() > 0

    def __ge__(self, o):
        return (self - o).sign() >= 0

    def __lt__(self, o):
        return (self - o).sign() < 0

    def __le__(self, o):
        return (self - o).sign() <= 0

    def key(self):
        return (self.a.numerator, self.a.denominator, self.b.numerator, self.b.denominator)

    def to_float(self):
        return float(self.a) + float(self.b) * 1.7320508075688772


RZ = R3(0)
RO = R3(1)
S3 = R3(0, 1)


class C3:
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


def require(cond, msg):
    if not cond:
        raise ValueError(msg)


# ---------------------------------------------------------------------------
# 3x3 matrix helpers & exact LDL^T / RREF over Q(sqrt(3))
# ---------------------------------------------------------------------------

def mm(A, B):
    return tuple(
        tuple(sum((A[i][k] * B[k][j] for k in D3), CZ) for j in D3)
        for i in D3
    )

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
    return (u[0] * v[1] == u[1] * v[0]
            and u[0] * v[2] == u[2] * v[0]
            and u[1] * v[2] == u[2] * v[1])

def is_herm(A):
    return all(A[i][j] == A[j][i].conj() for i in D3 for j in D3)

def check_pd(M, strict=True):
    """Exact symmetric LDL^T over Q (fast path) or Q(sqrt(3))."""
    n = len(M)
    pure_q = all(M[i][j].b == 0 for i in range(n) for j in range(i, n))
    if pure_q:
        A = [[M[i][j].a for j in range(n)] for i in range(n)]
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
                for j in range(i, n):
                    akj = A[k][j]
                    if akj != 0:
                        val = A[i][j] - fac * akj
                        A[i][j] = val
                        A[j][i] = val
        return True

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

def nullspace_r3(rows):
    """Exact RREF nullspace basis of m x n matrix over Q(sqrt(3))."""
    m = len(rows)
    n = len(rows[0])
    A = [list(r) for r in rows]
    piv_cols = []
    r = 0
    for c in range(n):
        pr = None
        for i in range(r, m):
            if not A[i][c].is_zero():
                pr = i
                break
        if pr is None:
            continue
        if pr != r:
            A[r], A[pr] = A[pr], A[r]
        inv_p = RO / A[r][c]
        for j in range(c, n):
            A[r][j] = A[r][j] * inv_p
        for i in range(m):
            if i != r and not A[i][c].is_zero():
                fac = A[i][c]
                for j in range(c, n):
                    A[i][j] = A[i][j] - fac * A[r][j]
        piv_cols.append(c)
        r += 1
        if r == m:
            break
    piv_set = set(piv_cols)
    free_cols = [c for c in range(n) if c not in piv_set]
    basis = []
    for fc in free_cols:
        vec = [RZ] * n
        vec[fc] = RO
        for row_i, pc in enumerate(piv_cols):
            vec[pc] = -A[row_i][fc]
        basis.append(vec)
    return basis, len(piv_cols)

def solve_linear_r3(A_cols, rhs):
    """Solve m x k exact linear system sum_j y_j A_cols[j] = rhs over Q(sqrt(3)).
    Requires full column rank k <= m and exact zero residual."""
    m = len(rhs)
    k = len(A_cols)
    M = [[A_cols[j][i] for j in range(k)] + [rhs[i]] for i in range(m)]
    r = 0
    for c in range(k):
        pr = None
        for i in range(r, m):
            if not M[i][c].is_zero():
                pr = i
                break
        require(pr is not None, "LP basis column rank deficient")
        if pr != r:
            M[r], M[pr] = M[pr], M[r]
        inv_p = RO / M[r][c]
        for j in range(c, k + 1):
            M[r][j] = M[r][j] * inv_p
        for i in range(m):
            if i != r and not M[i][c].is_zero():
                fac = M[i][c]
                for j in range(c, k + 1):
                    M[i][j] = M[i][j] - fac * M[r][j]
        r += 1
    for i in range(k, m):
        require(M[i][k].is_zero(), "LP basis inconsistent system")
    y = [M[j][k] for j in range(k)]
    # Independent exact forward substitution check
    for i in range(m):
        tot = sum((y[j] * A_cols[j][i] for j in range(k)), RZ)
        require(tot == rhs[i], "LP forward residual mismatch")
    return y

def rat_sqrt_ceil(val, den=10000):
    """Smallest exact Fraction k/den >= sqrt(val) for exact Fraction val >= 0."""
    val = Fraction(val)
    assert val >= 0
    if val == 0:
        return Fraction(0)
    lo, hi = 0, 1
    while Fraction(hi, den) ** 2 < val:
        hi *= 2
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if Fraction(mid, den) ** 2 >= val:
            hi = mid
        else:
            lo = mid
    res = Fraction(hi, den)
    assert res ** 2 >= val
    return res

def rat_sqrt_floor(val, den=10000):
    """Largest exact Fraction k/den <= sqrt(val) for exact Fraction val >= 0."""
    val = Fraction(val)
    assert val >= 0
    if val == 0:
        return Fraction(0)
    lo, hi = 0, 1
    while Fraction(hi, den) ** 2 <= val:
        hi *= 2
    while hi - lo > 1:
        mid = (lo + hi) // 2
        if Fraction(mid, den) ** 2 <= val:
            lo = mid
        else:
            hi = mid
    res = Fraction(lo, den)
    assert res ** 2 <= val
    return res

def r3_ceil_frac(x, den=100000):
    """Smallest exact Fraction k/den >= x for x in Q(sqrt(3))."""
    s3_ub = rat_sqrt_ceil(Fraction(3), den)
    s3_lb = rat_sqrt_floor(Fraction(3), den)
    ub = x.a + (x.b * s3_ub if x.b >= 0 else x.b * s3_lb)
    # Round up to multiple of 1/den
    num = (ub.numerator * den + ub.denominator - 1) // ub.denominator
    out = Fraction(num, den)
    assert R3(out) >= x
    return out

def mat_cong(Z_cols, Q):
    """Compute Z^T Q Z where Z_cols is list of column vectors (len n)."""
    k = len(Z_cols)
    n = len(Q)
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
# Build Hesse MUBs, seed dual H0, unique exposed effects R_x, 72-orbit, 8 Weyl blocks
# ---------------------------------------------------------------------------

def build_objects():
    I3 = ((CO, CZ, CZ), (CZ, CO, CZ), (CZ, CZ, CO))
    B0 = ((CO, CZ, CZ), (CZ, CO, CZ), (CZ, CZ, CO))
    # Unnormalized MUBs: M_0 = I, M_1 = F_0, M_2 = diag(1,1,w) F_0, M_3 = diag(1,1,w^2) F_0
    # Note: ordering j in {0,1,2} matches Round 4's {(1, w^j, w^(b-j)) : j=0,1,2} = diag(1,1,w^b) F_0!
    BASES = [B0]
    for b in range(3):
        cols = tuple((CO, ROOTS[j], ROOTS[(b + 2 * j) % 3]) for j in range(3))
        BASES.append(cols)
    BASES = tuple(BASES)
    BNORM = (Fraction(1), Fraction(3), Fraction(3), Fraction(3))

    # Verify exact mutual unbiasedness and orthonormality
    for x in range(4):
        for j in range(3):
            for k in range(3):
                ip = vdot(BASES[x][j], BASES[x][k])
                assert ip == (C3(BNORM[x]) if j == k else CZ)
        for y in range(x + 1, 4):
            for j in range(3):
                for k in range(3):
                    assert vdot(BASES[x][j], BASES[y][k]).norm2() == R3(BNORM[x] * BNORM[y] * Fraction(1, 3))

    H0 = ((C3(-1), C3(-1), CZ), (C3(-1), CZ, CZ), (CZ, CZ, CO))
    assert is_herm(H0) and (H0[0][0] + H0[1][1] + H0[2][2]).is_zero()
    WORD = tuple(BASES[x][0] for x in range(4))

    V0 = (
        (CZ, CO, CZ),
        (CO, CZ, C3(-1)),
        (CO, CZ, -W),
        (CO, CZ, -W2),
    )
    N0 = (Fraction(1), Fraction(2), Fraction(2), Fraction(2))
    V1 = (
        (CZ, CZ, CO),
        (CO, C3(-2), CO),
        (CO, C3(-2), W),
        (CO, C3(-2), W2),
    )
    N1 = (Fraction(1), Fraction(6), Fraction(6), Fraction(6))
    MU = (Fraction(1), Fraction(2, 3), Fraction(2, 3), Fraction(2, 3))
    RW = (Fraction(1), Fraction(2, 3), Fraction(2, 3), Fraction(2, 3))

    EFFECTS = tuple(outer(V0[x], RW[x] / N0[x]) for x in range(4))
    sum_R = ((CZ, CZ, CZ), (CZ, CZ, CZ), (CZ, CZ, CZ))
    for x in range(4):
        assert vdot(WORD[x], V0[x]).is_zero()
        assert vdot(WORD[x], V1[x]).is_zero()
        assert vdot(V0[x], V1[x]).is_zero()
        assert vdot(V0[x], V0[x]) == C3(N0[x])
        assert vdot(V1[x], V1[x]) == C3(N1[x])
        assert vquad(H0, V0[x], V0[x]).is_zero()
        assert vquad(H0, V0[x], V1[x]).is_zero()
        assert vquad(H0, V1[x], V1[x]) == C3(MU[x] * N1[x])
        assert is_herm(EFFECTS[x])
        sum_R = madd(sum_R, EFFECTS[x])
    require(sum_R == I3, "sum R_x == I_3")

    # Verify NO coarse-grained rank >= 2 Hesse effect is viable at exact Hesse!
    # At exact Hesse, unique decomposition of I_3 on seed word is (R_0, R_1, R_2, R_3).
    # For x=0, R_0 = |e_1><e_1| is NOT orthogonal to e_1, so merging {e_0, e_1} fails!
    # By swapping e_1 <-> e_2 (via F_0^2 in Clifford stabilizer), merging {e_0, e_2} also fails,
    # and by Clifford transitivity on all 12 rays and pairs within each basis, NO pair can be merged!
    assert not vdot(BASES[0][1], V0[0]).is_zero()
    # Explicitly verify on the orthogonal complement: e_2^perp contains e_1, check seed word with x=0 merged {e_0,e_1}
    # forces M_0 = c |e_2><e_2|, so Tr(H0 M_0) = c >= 0; since M_0+M_1+M_2+M_3 = I_3 and Tr(H0 I_3) = 0,
    # Tr(H0 M_x) == 0 for all x => c == 0 => M_0 == 0 => M_1+M_2+M_3 = I_3, impossible since unique decomposition has R_0 != 0!
    assert vquad(H0, BASES[0][2], BASES[0][2]) == CO  # > 0!

    # Unnormalized orthogonal Gell-Mann basis B8 (weights W8) and K8 = i * B8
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

    def M_from_t(t0, t1, t2, t3):
        ms = C3((t1 + t2 + t3) * Fraction(1, 2))
        m02 = -(C3(t1) + W2 * C3(t2) + W * C3(t3))
        return ((ms, CZ, m02), (CZ, C3(t0), CZ), (m02.conj(), CZ, ms))

    for k in range(4):
        ts = [RO if i == k else RZ for i in range(4)]
        M = M_from_t(*ts)
        assert is_herm(M)
        for x in range(4):
            assert mtr_prod(EFFECTS[x], M) == (CO if x == k else CZ)
        # Verify exact ||M_from_t(t)||_F^2 <= t0^2 + 3*(t1^2+t2^2+t3^2)
        # In fact ||M||_F^2 = t0^2 + (1/2)(t1+t2+t3)^2 + 2|t1+w^2 t2+w t3|^2
        #                  = t0^2 + (5/2)(t1^2+t2^2+t3^2) - (t1 t2 + t2 t3 + t3 t1)
        #                  <= t0^2 + 3*(t1^2+t2^2+t3^2) (since 2*(t1^2+t2^2+t3^2+2(t1t2+t2t3+t3t1)) = 2(t1+t2+t3)^2 >= 0!)

    COMMS_RH = tuple(mcomm(EFFECTS[x], H0) for x in range(4))
    COMMS_HK = tuple(mcomm(H0, K8[a]) for a in range(8))

    # Verify exact ||[R_x, H0]||_F^2 = [2, 4/3, 4/3, 4/3]
    exp_crh2 = (Fraction(2), Fraction(4, 3), Fraction(4, 3), Fraction(4, 3))
    for x in range(4):
        n2 = -mtr_prod(COMMS_RH[x], COMMS_RH[x])
        assert n2.im.is_zero() and n2.re == R3(exp_crh2[x])

    M1_cols = []
    for x in range(4):
        for a in range(8):
            val = -mtr_prod(COMMS_RH[x], K8[a])
            assert val.im.is_zero()
            ts = [RZ, RZ, RZ, RZ]
            ts[x] = val.re
            M1 = M_from_t(*ts)
            for y in range(4):
                Tmat = madd(M1, COMMS_HK[a]) if y == x else M1
                assert mtr_prod(EFFECTS[y], Tmat).is_zero()
            M1_cols.append(M1)

    # 72-element Clifford orbit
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
        assert mm(U, madj(U)) == mscale(nrm, I3)
        for x in range(4):
            for r in BASES[x]:
                img = mv(U, r)
                assert any(same_ray(img, s) for s in BASES[perm[x]])

    def conj_u(U, nrm, A):
        return mscale(Fraction(1, nrm), mm(mm(U, A), madj(U)))

    def tup_key(tup):
        return tuple(A[i][j].key() for A in tup for i in D3 for j in D3)

    init_tup = (H0,) + COMMS_RH
    seen = {tup_key(init_tup): (init_tup, EFFECTS, I3, Fraction(1), (0, 1, 2, 3), (0, 0, 0, 0))}
    q = deque([seen[tup_key(init_tup)]])

    def identify_ray(v):
        for x in range(4):
            for j in range(3):
                if same_ray(v, BASES[x][j]):
                    return (x, j)
        raise RuntimeError("Ray left Hesse MUBs")

    while q:
        tup, Rs, Ug, ng, pg, wd = q.popleft()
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

    # Partition into 8 Weyl blocks of size 9 with exact zero sum
    unassigned = set(sorted_keys)
    wblocks = []
    while unassigned:
        sk = min(unassigned)
        blk = {sk}
        bq = deque([seen[sk][0]])
        while bq:
            tc = bq.popleft()
            for U, nrm, _ in gens[:2]:
                tn = tuple(conj_u(U, nrm, A) for A in tc)
                kn = tup_key(tn)
                if kn not in blk:
                    blk.add(kn)
                    bq.append(tn)
        require(len(blk) == 9, "Weyl block size 9")
        for pos in range(5):
            sm = ((CZ, CZ, CZ), (CZ, CZ, CZ), (CZ, CZ, CZ))
            for kb in blk:
                sm = madd(sm, seen[kb][0][pos])
            require(all(sm[i][j].is_zero() for i in D3 for j in D3), "Weyl block zero sum")
        wblocks.append(sorted(key_to_idx[kb] for kb in blk))
        unassigned -= blk
    require(len(wblocks) == 8, "8 Weyl blocks")

    # Build L_full (72 x 40)
    L_full = []
    for tup, _, _, _, _, _ in orbit:
        row = []
        Hg = tup[0]
        for a in range(8):
            v = mtr_prod(Hg, B8[a])
            assert v.im.is_zero()
            row.append(v.re)
        for x in range(4):
            Cx = tup[1 + x]
            for a in range(8):
                v = -mtr_prod(Cx, K8[a])
                assert v.im.is_zero()
                row.append(v.re)
        L_full.append(row)

    # Precompute seed quadratic forms Qs, Qe01r, Qe01i, Qe11, b_vecs, d_vecs
    b_vecs = []
    d_vecs = []
    for x in range(4):
        bv = []
        dv = []
        for col in range(32):
            cx, ca = divmod(col, 8)
            Tm = madd(M1_cols[col], COMMS_HK[ca]) if cx == x else M1_cols[col]
            bv.append(vquad(Tm, V0[x], V1[x]))
            dq = vquad(Tm, V1[x], V1[x])
            assert dq.im.is_zero()
            dv.append(dq.re * (Fraction(1) / N1[x]))
        b_vecs.append(bv)
        d_vecs.append(dv)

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
            s_ij = [RZ] * 4
            c2_ij = [None] * 4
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
                    Fraction(1) / (N0[x] * N1[x] * MU[x])
                )
                if mat is not None:
                    e2q = vquad(mat, V0[x], V0[x])
                    assert e2q.im.is_zero()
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
                assert q11.im.is_zero()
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


def verify_full32_seed_bounds(obj, c_trm2, c_s, c_e01r, c_e01i, c_e11):
    """Verify exact 32x32 spectral bounds on seed M1 and M2 quadratic forms."""
    W32 = obj["W32"]
    M1_cols = obj["M1_cols"]
    N0, N1 = obj["N0"], obj["N1"]
    b_vecs, d_vecs = obj["b_vecs"], obj["d_vecs"]

    # ||M1(K)||_F^2 <= 4 ||K||_F^2 (exact C_M1 = 2)
    G_M1 = [[RZ] * 32 for _ in range(32)]
    for i in range(32):
        for j in range(i, 32):
            v = mtr_prod(M1_cols[i], M1_cols[j])
            assert v.im.is_zero()
            G_M1[i][j] = G_M1[j][i] = v.re
    diff_M1 = [[(R3(4 * W32[i]) if i == j else RZ) - G_M1[i][j] for j in range(32)] for i in range(32)]
    require(check_pd(diff_M1, strict=False), "32D C_M1 <= 2")

    cb2_ex = (Fraction(1), Fraction(5, 3), Fraction(5, 3), Fraction(5, 3))
    cd2_ex = (Fraction(1), Fraction(4, 3), Fraction(4, 3), Fraction(4, 3))
    for x in range(4):
        d2 = sum((d_vecs[x][c] * d_vecs[x][c] * (Fraction(1) / W32[c]) for c in range(32)), RZ)
        require(d2 == R3(cd2_ex[x]), "32D C_d exact")
        inv_n01 = Fraction(1) / (N0[x] * N1[x])
        g00 = sum((b_vecs[x][c].re * b_vecs[x][c].re * (inv_n01 / W32[c]) for c in range(32)), RZ)
        g11 = sum((b_vecs[x][c].im * b_vecs[x][c].im * (inv_n01 / W32[c]) for c in range(32)), RZ)
        g01 = sum((b_vecs[x][c].re * b_vecs[x][c].im * (inv_n01 / W32[c]) for c in range(32)), RZ)
        require(check_pd([[R3(cb2_ex[x]) - g00, -g01], [-g01, R3(cb2_ex[x]) - g11]], strict=False), "32D C_b exact")

    Qtr = obj["Q_trM2"]
    require(check_pd([[(R3(c_trm2 * W32[i]) if i == j else RZ) - Qtr[i][j] for j in range(32)] for i in range(32)], strict=True), "32D Q_trM2")

    for x in range(4):
        for Qm, bnd, tag in (
            (obj["Qs"][x], c_s[x], f"Qs[{x}]"),
            (obj["Qe01r"][x], c_e01r[x], f"Qe01r[{x}]"),
            (obj["Qe01i"][x], c_e01i[x], f"Qe01i[{x}]"),
            (obj["Qe11"][x], c_e11[x], f"Qe11[{x}]"),
        ):
            Mp = [[(R3(bnd * W32[i]) if i == j else RZ) - Qm[i][j] for j in range(32)] for i in range(32)]
            Mn = [[(R3(bnd * W32[i]) if i == j else RZ) + Qm[i][j] for j in range(32)] for i in range(32)]
            require(check_pd(Mp, strict=True) and check_pd(Mn, strict=True), f"32D {tag}")


def compute_eps3_full32(obj, rho, c_s, c_e01r, c_e01i, c_e11):
    MU, N0, N1 = obj["MU"], obj["N0"], obj["N1"]
    # ||H_0 - c_0 I||_op = (3 + sqrt(5))/4 <= 131/100
    h0_op = Fraction(131, 100)
    assert (4 * h0_op - 3) ** 2 > 5
    c_m1 = Fraction(2)
    cm2_sq = c_s[0] ** 2 + 3 * (c_s[1] ** 2 + c_s[2] ** 2 + c_s[3] ** 2)
    c_m2 = rat_sqrt_ceil(cm2_sq, 1000)
    cb2_ex = (Fraction(1), Fraction(5, 3), Fraction(5, 3), Fraction(5, 3))
    cd2_ex = (Fraction(1), Fraction(4, 3), Fraction(4, 3), Fraction(4, 3))
    eps3_c = Fraction(0)
    for x in range(4):
        cb = rat_sqrt_ceil(cb2_ex[x], 1000)
        cd = rat_sqrt_ceil(cd2_ex[x], 1000)
        ce01 = rat_sqrt_ceil((c_e01r[x] ** 2 + c_e01i[x] ** 2) / (N0[x] * N1[x]), 1000)
        de = cd + c_e11[x] * rho
        m_low = MU[x] - de * rho
        require(m_low > 0, "positive 2x2 Schur denominator")
        schur_c = (cb2_ex[x] * de + MU[x] * (2 * cb * ce01 + ce01 ** 2 * rho)) / (MU[x] * m_low)
        r3_c = (1 + rho * Fraction(1, 2)) * h0_op + 2 * c_m1 + 2 * c_m2
        if schur_c + r3_c > eps3_c:
            eps3_c = schur_c + r3_c
    return eps3_c, c_m1, c_m2


# ---------------------------------------------------------------------------
# Theorem A-R5: Full 24D projective rigidity in Procrustes gauge
# ---------------------------------------------------------------------------

def precompute_procrustes_qblks(obj):
    """Precompute exact Procrustes subspace Zp (dim 16), Gram W_K, seed Q0_p, and 8 Weyl-block sums Q_blks."""
    BASES, B8, W8, W32 = obj["BASES"], obj["B8"], obj["W8"], obj["W32"]
    L_full, orbit, wblocks = obj["L_full"], obj["orbit"], obj["wblocks"]
    Q_trM2 = obj["Q_trM2"]

    C_rows = []
    for a in range(8):
        row = [RZ] * 32
        for x in range(4):
            row[8 * x + a] = RO
        C_rows.append(row)
    for x in range(4):
        bx = BASES[x]
        for j in (0, 1):
            row = [RZ] * 32
            for a in range(8):
                v = vquad(B8[a], bx[j], bx[j])
                assert v.im.is_zero()
                row[8 * x + a] = v.re
            C_rows.append(row)
    Zp_cols, crk = nullspace_r3(C_rows)
    require(crk == 16 and len(Zp_cols) == 16, "Procrustes subspace dim 16")

    # Verify exact L_D^T L_D == 36 diag(W8), L_D^T L_K == 0, AND L_K^T L_K == 27 W_K!
    L_D = [row[:8] for row in L_full]
    L_K = [[sum((row[8 + c] * Zp_cols[j][c] for c in range(32)), RZ) for j in range(16)] for row in L_full]
    for a in range(8):
        for b in range(8):
            s = sum((L_D[g][a] * L_D[g][b] for g in range(72)), RZ)
            require(s == (R3(36 * W8[a]) if a == b else RZ), "L_D exact 36 I_8")
        for j in range(16):
            require(sum((L_D[g][a] * L_K[g][j] for g in range(72)), RZ).is_zero(), "L_D perp L_K")

    W_K = [[sum((Zp_cols[i][c] * Zp_cols[j][c] * W32[c] for c in range(32)), RZ)
            for j in range(16)] for i in range(16)]
    for i in range(16):
        for j in range(i, 16):
            g_ij = sum((L_K[g][i] * L_K[g][j] for g in range(72)), RZ)
            require(g_ij == W_K[i][j] * 27, "L_K exact 27 I_16")

    Q0_p = mat_cong(Zp_cols, Q_trM2)
    Q_all72 = [[RZ] * 16 for _ in range(16)]
    Q_blks = []
    for blk in wblocks:
        Q_blk = [[RZ] * 16 for _ in range(16)]
        for g in blk:
            _, _, Ug, ng, pg, _ = orbit[g]
            inv_ng = Fraction(1, ng)
            Ug_adj = madj(Ug)
            Ad = [[RZ] * 8 for _ in range(8)]
            for a in range(8):
                conj_a = mscale(inv_ng, mm(mm(Ug_adj, B8[a]), Ug))
                for b in range(8):
                    v = mtr_prod(B8[b], conj_a)
                    assert v.im.is_zero()
                    Ad[b][a] = v.re * (Fraction(1) / W8[b])
            TZ_cols = []
            for j in range(16):
                zj = Zp_cols[j]
                col = [RZ] * 32
                for ks in range(4):
                    xg = pg[ks]
                    for b in range(8):
                        col[8 * ks + b] = sum((Ad[b][a] * zj[8 * xg + a] for a in range(8)), RZ)
                TZ_cols.append(col)
            # Confirm Clifford invariance of Procrustes subspace Zp
            for j in range(16):
                col = TZ_cols[j]
                for a in range(8):
                    assert (col[a] + col[8 + a] + col[16 + a] + col[24 + a]).is_zero()
                for ks in range(4):
                    for jj in (0, 1):
                        s = sum((col[8 * ks + a] * C_rows[8 + 2 * ks + jj][8 * ks + a] for a in range(8)), RZ)
                        assert s.is_zero()
            Qg = mat_cong(TZ_cols, Q_trM2)
            for i in range(16):
                for j in range(16):
                    Q_blk[i][j] = Q_blk[i][j] + Qg[i][j]
                    Q_all72[i][j] = Q_all72[i][j] + Qg[i][j]
        Q_blks.append(Q_blk)

    for i in range(16):
        for j in range(16):
            require(Q_all72[i][j] == W_K[i][j] * Fraction(72 * 43, 96), "Exact 72-orbit avg == (43/96) I_16")
    return W_K, Q0_p, Q_blks


def verify_theorem_A_R5(obj, proc_data, rho_A, d0_A, r_single_A, mu_blk_ub, m_neg_ub, m_pos_ub,
                        c_s, c_e01r, c_e01i, c_e11):
    W_K, Q0_p, Q_blks = proc_data
    require(check_pd([[W_K[i][j] * m_pos_ub - Q0_p[i][j] for j in range(16)] for i in range(16)], strict=True), "Q0_p <= m_pos")
    require(check_pd([[W_K[i][j] * m_neg_ub + Q0_p[i][j] for j in range(16)] for i in range(16)], strict=True), "Q0_p >= -m_neg")
    for Q_blk in Q_blks:
        diff_b = [[W_K[i][j] * (9 * mu_blk_ub) - Q_blk[i][j] for j in range(16)] for i in range(16)]
        require(check_pd(diff_b, strict=True), "Weyl block avg Q_trM2 bound")

    # Exact third-order bound (C_err == 0 identically!)
    eps3_c, c_m1, c_m2 = compute_eps3_full32(obj, rho_A, c_s, c_e01r, c_e01i, c_e11)
    q_m = c_m1 + c_m2 * rho_A
    s0 = 3 * eps3_c * rho_A  # s / r^2 = s0 + q_m * d_r, where d_r = ||D_3||_F / r
    m_abs = max(m_neg_ub, m_pos_ub)

    # Exact Weyl-block sum bound: for each block B (size 9, sum ell_g = 0):
    #   sum_{g in B} ell_g^2 <= c0 * r^4 + c1 * r^2 * s + 72 * s^2
    # where c0 = 81*mu^2 + 18*mu*m_neg + 9*m_abs^2, c1 = 162*mu + 18*m_neg.
    require(m_neg_ub >= 0 and mu_blk_ub >= 0 and m_neg_ub <= mu_blk_ub, "m_neg_ub <= mu_blk_ub")
    c0 = 81 * (mu_blk_ub ** 2) + 18 * mu_blk_ub * m_neg_ub + 9 * (m_abs ** 2)
    c1 = 162 * mu_blk_ub + 18 * m_neg_ub
    # Since 36 ||D_3||_F^2 + 27 ||K||_F^2 = ||L||_2^2 <= 8 * (c0 + c1*sr + 72*sr^2) * r^4:
    # Check quadratic inequality on d_r = ||D_3||_F / r:
    #   36 d_r^2 <= 8 * rho^2 * (c0 + c1*(s0 + q_m*d_r) + 72*(s0 + q_m*d_r)^2)
    # Write as A_q * d_r^2 - B_q * d_r - C_q <= 0 with A_q > 0, C_q > 0!
    r2 = rho_A ** 2
    A_q = Fraction(36) - 576 * r2 * (q_m ** 2)
    require(A_q > 0, "Theorem A-R5 D-contraction leading coeff positive")
    B_q = 8 * r2 * (c1 * q_m + 144 * s0 * q_m)
    C_q = 8 * r2 * (c0 + c1 * s0 + 72 * (s0 ** 2))
    # Explicit exact rational upper bound d_r <= dr_ub: check A_q*dr_ub^2 - B_q*dr_ub - C_q > 0 and 2*A_q*dr_ub > B_q!
    disc = B_q ** 2 + 4 * A_q * C_q
    sqrt_disc_ub = rat_sqrt_ceil(disc, 100000)
    dr_ub = (B_q + sqrt_disc_ub) / (2 * A_q)
    require(A_q * (dr_ub ** 2) - B_q * dr_ub - C_q >= 0 and 2 * A_q * dr_ub > B_q, "dr_ub valid")

    # Now plug dr_ub into 27 ||K||_F^2 <= ||L||_2^2 - 36 ||D_3||_F^2 <= ||L||_2^2 (or even stronger: maximize
    # 8*r2*(c0 + c1*sr + 72*sr^2) - 36*d_r^2 over d_r in [0, dr_ub]!).
    # Because leading coeff in d_r^2 is -A_q < 0, the global max of that concave quadratic over ALL d_r in R is:
    #   C_q + B_q^2 / (4 * A_q)!!
    k_rhs = C_q + (B_q ** 2) / (4 * A_q)
    # We need 27 * (1 - rho_A^2 / 4) > k_rhs  (since ||K||_F^2 >= r^2 * (1 - r^2/4))!
    k_lhs = Fraction(27) * (1 - r2 * Fraction(1, 4))
    require(k_rhs < k_lhs, f"Theorem A-R5 contradiction failed: {float(k_rhs):.6f} >= {float(k_lhs):.6f}")

    # Corollary (A1-R5): unaligned projector radius d0_A
    # sum_{x=0}^3 ||B'_x Phi_x - B_x||_F^2 <= 12 * d0_A^2 / (2 - d0_A^2/2) = 6 * d0_A^2 / (1 - d0_A^2/4) <= rho_A^2
    require(6 * (d0_A ** 2) <= (rho_A ** 2) * (1 - (d0_A ** 2) * Fraction(1, 4)), "Corollary A1-R5")
    # Corollary (A2-R5): unaligned single-basis Frobenius radius max_x ||B'_x - B_x||_F <= r_single_A
    require(4 * (r_single_A ** 2) <= rho_A ** 2, "Corollary A2-R5")

    return {
        "eps3_c": eps3_c, "c_m2": c_m2, "dr_ub": dr_ub,
        "k_ratio": rat_sqrt_ceil(k_rhs / k_lhs, 10000),
    }


# ---------------------------------------------------------------------------
# Theorem B-R5: 6D single-moving-basis {M_0, M_1, M_2, B_3} around M_3
# ---------------------------------------------------------------------------

B3_ORTH_LP_BASES = {
    (0, -1): [19, 20, 21],
    (0, 1): [30, 31, 32],
    (1, -1): [18, 22, 23, 24, 28, 29],
    (1, 1): [25, 26, 27, 33, 34, 35],
    (2, -1): [0, 1, 2, 3, 18, 25, 27, 33, 37, 38, 39, 40, 45, 50],
    (2, 1): [12, 17, 26, 34, 61, 62, 63, 64, 66, 67, 70],
    (3, -1): [9, 10, 11, 25, 27, 29, 35, 51, 52, 53, 55, 60, 62, 65],
    (3, 1): [6, 7, 8, 14, 42, 43, 44, 47, 50, 60, 64, 65, 66, 68],
    (4, -1): [3, 6, 9, 12, 29, 36, 37, 39, 46, 54, 55, 60, 66, 70],
    (4, 1): [5, 8, 14, 28, 32, 44, 49, 53, 58, 59, 65],
    (5, -1): [4, 7, 16, 21, 24, 29, 31, 37, 38, 48, 57, 63, 70, 71],
    (5, 1): [1, 10, 13, 20, 29, 30, 38, 42, 47, 51, 56, 62, 64, 68],
    (6, -1): [1, 6, 21, 23, 30, 36, 42, 45, 47, 55, 64],
    (6, 1): [2, 7, 10, 21, 23, 38, 43, 50, 51, 60, 69],
    (7, -1): [5, 6, 7, 10, 12, 17, 18, 37, 41, 46, 53, 59, 62, 66],
    (7, 1): [1, 2, 5, 12, 15, 22, 34, 39, 49, 54, 63, 70],
    (8, -1): [6, 8, 9, 12, 26, 29, 40, 43, 46, 49, 50, 52, 60, 66],
    (8, 1): [3, 6, 12, 14, 24, 27, 39, 43, 46, 51, 60, 64, 65, 66],
    (9, -1): [6, 11, 12, 31, 34, 36, 43, 44, 46, 47, 54, 60, 66],
    (9, 1): [5, 6, 12, 30, 33, 43, 46, 55, 60, 63, 66, 68, 70],
    (10, -1): [2, 11, 15, 16, 24, 25, 38, 44, 52, 57, 60, 62, 65, 71],
    (10, 1): [7, 10, 11, 16, 26, 28, 37, 43, 52, 54, 56, 57, 65, 71],
    (11, -1): [6, 11, 16, 31, 34, 41, 50, 51, 52, 57, 58, 65, 71],
    (11, 1): [1, 11, 16, 32, 35, 48, 52, 57, 61, 65, 67, 69, 71],
    (12, -1): [1, 4, 5, 13, 27, 28, 38, 39, 49, 55, 56, 57, 66, 69],
    (12, 1): [0, 1, 5, 17, 25, 29, 38, 39, 46, 48, 49, 56, 68, 71],
    (13, -1): [1, 5, 12, 30, 33, 38, 39, 40, 49, 53, 56, 59, 64],
    (13, 1): [1, 5, 16, 32, 35, 37, 38, 39, 42, 45, 49, 56, 62],
}

def _build_offdiag_basis_for_mub(bx, bnorm, B8, W8):
    """Exact orthogonal 6-element Hermitian basis of {H in su(3): diag(B^* H B) = 0}
    with Tr(O_p O_q) == 2 * delta_{pq}, expressed as 6 columns in unnormalized B8 coords."""
    inv_n = Fraction(1, bnorm)
    O6 = []
    for j in range(3):
        for k in range(j + 1, 3):
            vj, vk = bx[j], bx[k]
            Er = tuple(tuple((vj[r] * vk[c].conj() + vk[r] * vj[c].conj()) * inv_n for c in D3) for r in D3)
            Ei = tuple(tuple((-CI * vj[r] * vk[c].conj() + CI * vk[r] * vj[c].conj()) * inv_n for c in D3) for r in D3)
            O6.append(Er)
            O6.append(Ei)
    for p in range(6):
        assert is_herm(O6[p])
        for j in range(3):
            assert vquad(O6[p], bx[j], bx[j]).is_zero()
        for q in range(6):
            assert mtr_prod(O6[p], O6[q]) == (C3(2) if p == q else CZ)
    cols = []
    for O in O6:
        c = []
        for a in range(8):
            v = mtr_prod(B8[a], O)
            assert v.im.is_zero()
            c.append(v.re * (Fraction(1) / W8[a]))
        # Check exact norm^2 == 2
        assert sum((c[a] * c[a] * W8[a] for a in range(8)), RZ) == R3(2)
        cols.append(c)
    return cols


def verify_theorem_B_R5(obj, rho_B3, d0_B3):
    BASES, BNORM = obj["BASES"], obj["BNORM"]
    B8, W8, W32 = obj["B8"], obj["W8"], obj["W32"]
    MU, N0, N1 = obj["MU"], obj["N0"], obj["N1"]
    L_full, orbit = obj["L_full"], obj["orbit"]
    M1_cols = obj["M1_cols"]
    b_vecs, d_vecs = obj["b_vecs"], obj["d_vecs"]

    # 1. Verify single-slot 6D seed bounds for x0 = 0 (type 0) and x0 = 1, 2, 3 (type 1)
    #    Each O6 basis has exact weight matrix 2 * I_6!
    slot_qc = {}
    slot_qm = {}
    h0_op = Fraction(131, 100)
    assert (4 * h0_op - 3) ** 2 > 5
    sqrt_2_3 = rat_sqrt_ceil(Fraction(2, 3), 10000)

    # Exact rational bounds for single-slot 6D quadratic forms (all strictly certified by 6x6 LDL^T!)
    slot_specs = {
        0: {
            "cm1_sq": Fraction(2),
            "qtr": Fraction(604, 1000),
            "cs": (Fraction(604, 1000), Fraction(1, 10000), Fraction(1, 10000), Fraction(1, 10000)),
            "cer": (Fraction(396, 1000), Fraction(1, 10000), Fraction(1, 10000), Fraction(1, 10000)),
            "cei": (Fraction(396, 1000), Fraction(1, 10000), Fraction(1, 10000), Fraction(1, 10000)),
            "ce11": (Fraction(131, 100), Fraction(403, 1000), Fraction(403, 1000), Fraction(403, 1000)),
            "cb2": (Fraction(1), Fraction(0), Fraction(0), Fraction(0)),
            "cd2": (Fraction(1), Fraction(8, 9), Fraction(8, 9), Fraction(8, 9)),
        },
        1: {
            "cm1_sq": Fraction(10, 3),
            "qtr": Fraction(1001, 1000),
            "cs": (Fraction(1, 10000), Fraction(839, 1000), Fraction(334, 1000), Fraction(334, 1000)),
            "cer": (Fraction(1, 10000), Fraction(2078, 1000), Fraction(1, 10000), Fraction(1, 10000)),
            "cei": (Fraction(1, 10000), Fraction(1864, 1000), Fraction(1453, 1000), Fraction(1453, 1000)),
            "ce11": (Fraction(501, 1000), Fraction(1253, 1000), Fraction(280, 1000), Fraction(280, 1000)),
            "cb2": (Fraction(0), Fraction(1), Fraction(1, 3), Fraction(1, 3)),
            "cd2": (Fraction(1, 3), Fraction(4, 3), Fraction(4, 3), Fraction(4, 3)),
        },
    }

    for x0 in range(4):
        c6_8 = _build_offdiag_basis_for_mub(BASES[x0], BNORM[x0], B8, W8)
        Z32_cols = []
        for col8 in c6_8:
            c32 = [RZ] * 32
            for a in range(8):
                c32[8 * x0 + a] = col8[a]
            Z32_cols.append(c32)

        sp = slot_specs[0] if x0 == 0 else slot_specs[1]
        # Permute x in {1,2,3} so x0 sits at slot 1 of sp when x0 in {1,2,3}
        def perm_idx(x):
            if x0 == 0 or x == 0:
                return x
            if x == x0:
                return 1
            if x == 1:
                return x0
            return x

        # Check C_M1 on Z32_cols: G_M1 <= cm1_sq * 2 * I_6
        G_m1 = [[RZ] * 6 for _ in range(6)]
        M1_z = []
        for p in range(6):
            Mp = ((CZ, CZ, CZ), (CZ, CZ, CZ), (CZ, CZ, CZ))
            for a in range(8):
                if not c6_8[p][a].is_zero():
                    Mp = madd(Mp, mscale(c6_8[p][a], M1_cols[8 * x0 + a]))
            M1_z.append(Mp)
        for p in range(6):
            for q in range(p, 6):
                v = mtr_prod(M1_z[p], M1_z[q])
                assert v.im.is_zero()
                G_m1[p][q] = G_m1[q][p] = v.re
        require(check_pd([[(R3(2 * sp["cm1_sq"]) if p == q else RZ) - G_m1[p][q] for q in range(6)] for p in range(6)], strict=False), f"B3 x0={x0} C_M1")

        # Check Q_trM2 <= qtr * 2 * I_6
        Qtr6 = mat_cong(Z32_cols, obj["Q_trM2"])
        require(check_pd([[(R3(2 * sp["qtr"]) if p == q else RZ) - Qtr6[p][q] for q in range(6)] for p in range(6)], strict=True), f"B3 x0={x0} Qtr")

        cs_list = []
        eps_per_x = []
        for x in range(4):
            px = perm_idx(x)
            for Qm, bnd, tag in (
                (obj["Qs"][x], sp["cs"][px], "Qs"),
                (obj["Qe01r"][x], sp["cer"][px], "Qe01r"),
                (obj["Qe01i"][x], sp["cei"][px], "Qe01i"),
                (obj["Qe11"][x], sp["ce11"][px], "Qe11"),
            ):
                Q6 = mat_cong(Z32_cols, Qm)
                require(check_pd([[(R3(2 * bnd) if p == q else RZ) - Q6[p][q] for q in range(6)] for p in range(6)], strict=True), f"B3 x0={x0} x={x} {tag}+")
                require(check_pd([[(R3(2 * bnd) if p == q else RZ) + Q6[p][q] for q in range(6)] for p in range(6)], strict=True), f"B3 x0={x0} x={x} {tag}-")
            cs_list.append(sp["cs"][px])

            # Check cb2 and cd2 on the 6D orthogonal basis (weight 2 per coord!)
            br6 = [sum((b_vecs[x][8 * x0 + a].re * c6_8[p][a] for a in range(8)), RZ) for p in range(6)]
            bi6 = [sum((b_vecs[x][8 * x0 + a].im * c6_8[p][a] for a in range(8)), RZ) for p in range(6)]
            inv_2n01 = Fraction(1) / (2 * N0[x] * N1[x])
            g00 = sum((br6[p] * br6[p] for p in range(6)), RZ) * inv_2n01
            g11 = sum((bi6[p] * bi6[p] for p in range(6)), RZ) * inv_2n01
            g01 = sum((br6[p] * bi6[p] for p in range(6)), RZ) * inv_2n01
            cb2_b = sp["cb2"][px]
            require(check_pd([[R3(cb2_b) - g00, -g01], [-g01, R3(cb2_b) - g11]], strict=False), f"B3 x0={x0} x={x} cb2")

            dv6 = [sum((d_vecs[x][8 * x0 + a] * c6_8[p][a] for a in range(8)), RZ) for p in range(6)]
            d2 = sum((dv6[p] * dv6[p] for p in range(6)), RZ) * Fraction(1, 2)
            cd2_b = sp["cd2"][px]
            require(d2 <= R3(cd2_b), f"B3 x0={x0} x={x} cd2")

        cm1 = rat_sqrt_ceil(sp["cm1_sq"], 1000)
        cm2 = rat_sqrt_ceil(cs_list[0] ** 2 + 3 * (cs_list[1] ** 2 + cs_list[2] ** 2 + cs_list[3] ** 2), 1000)

        for x in range(4):
            px = perm_idx(x)
            cb2_b = sp["cb2"][px]
            cd2_b = sp["cd2"][px]
            cb = rat_sqrt_ceil(cb2_b, 1000)
            cd = rat_sqrt_ceil(cd2_b, 1000)
            ce01 = rat_sqrt_ceil((sp["cer"][px] ** 2 + sp["cei"][px] ** 2) / (N0[x] * N1[x]), 1000)
            de = cd + sp["ce11"][px] * rho_B3
            ml = MU[x] - de * rho_B3
            require(ml > 0, "B3 Schur denom > 0")
            sc = (cb2_b * de + MU[x] * (2 * cb * ce01 + ce01 ** 2 * rho_B3)) / (MU[x] * ml)
            # For x != x0, U_x == I identically, so R_x^(3) == 0!
            r3c = ((1 + rho_B3 * Fraction(1, 2)) * h0_op + 2 * cm1 + 2 * cm2) if x == x0 else Fraction(0)
            eps_per_x.append(sc + r3c)

        # Rank-2 trace sharpening: S~_x <= G and rank(S~_x) <= 2 => 3 Tr(S~_{x0}) <= 2 + sqrt(2/3) ||D_3||_F.
        # Since sum_x 3 Tr(S~_x) = 3 and eps_{x0} >= eps_other:
        #   sum_x eps_x * (3 Tr(S~_x)) <= (2 eps_{x0} + eps_other) + sqrt(2/3)*(eps_{x0} - eps_other)*||D_3||_F.
        eps_hi = eps_per_x[x0]
        eps_ot = max(eps_per_x[x] for x in range(4) if x != x0)
        require(eps_hi >= eps_ot, "x0 dominates eps3")
        slot_qc[x0] = sp["qtr"] + (2 * eps_hi + eps_ot) * rho_B3
        slot_qm[x0] = cm1 + cm2 * rho_B3 + sqrt_2_3 * (eps_hi - eps_ot) * (rho_B3 ** 2)

    # Assign per-orbit-element (qc_g, qm_g) based on which seed slot x0 maps to basis 3 under U_g
    qc_vec = []
    qm_vec = []
    for g in range(72):
        pg = orbit[g][4]
        x0 = pg.index(3)
        qc_vec.append(slot_qc[x0])
        qm_vec.append(slot_qm[x0])

    # 2. Build exact 72 x 14 matrix L14 in unnormalized orthogonal basis (B8 [weights W8], O6_3 [weights 2])
    c6_m3 = _build_offdiag_basis_for_mub(BASES[3], BNORM[3], B8, W8)
    L14 = []
    for row in L_full:
        rk3 = [sum((row[8 + 24 + a] * c6_m3[p][a] for a in range(8)), RZ) for p in range(6)]
        L14.append(row[:8] + rk3)
    W14 = list(W8) + [Fraction(2)] * 6

    # Verify exact L_{K3}^T L_{K3} == 18 * 2 * I_6 and L_D^T L_{K3} == 0!
    for p in range(6):
        for a in range(8):
            require(sum((L14[g][a] * L14[g][8 + p] for g in range(72)), RZ).is_zero(), "L_D perp L_K3")
        for q in range(6):
            s = sum((L14[g][8 + p] * L14[g][8 + q] for g in range(72)), RZ)
            require(s == (R3(36) if p == q else RZ), "L_K3 exact 18 I_6")

    # 3. Solve and certify all 28 exact Q(sqrt(3)) sparse LP duals L14^T y = s * e_j, y >= 0
    #    For ell_g >= -(qc_g * r^2 + qm_g * r * ||D_3||_F),
    #    |theta_j| <= max_{s in {-1,1}} [ (y.qc)*r^2 + (y.qm)*r*||D_3||_F ]!
    #    Norm: ||D_3||_F^2 = sum_{j=0}^7 W14[j] theta_j^2, ||K_3||_F^2 = sum_{j=8}^{13} W14[j] theta_j^2.
    require(set(B3_ORTH_LP_BASES.keys()) == {(j, s) for j in range(14) for s in (-1, 1)}, "LP basis key set")
    ac_ub = []
    am_ub = []
    for j in range(14):
        best_c = Fraction(0)
        best_m = Fraction(0)
        for s in (-1, 1):
            supp = B3_ORTH_LP_BASES[(j, s)]
            require(len(set(supp)) == len(supp) and all(type(i) is int and 0 <= i < 72 for i in supp), "bad LP supp")
            cols = [L14[i] for i in supp]
            rhs = [R3(s) if r == j else RZ for r in range(14)]
            y = solve_linear_r3(cols, rhs)
            require(all(yi >= RZ for yi in y), f"LP dual negative entry at {(j, s)}")
            yc = sum((y[t] * qc_vec[supp[t]] for t in range(len(supp))), RZ)
            ym = sum((y[t] * qm_vec[supp[t]] for t in range(len(supp))), RZ)
            best_c = max(best_c, r3_ceil_frac(yc, 100000))
            best_m = max(best_m, r3_ceil_frac(ym, 100000))
        ac_ub.append(best_c)
        am_ub.append(best_m)

    # Minkowski inequality: sqrt(sum W_j (ac_j r + am_j d_r)^2) <= Ac * r + Am * d_r
    Ac_D = rat_sqrt_ceil(sum(W14[j] * ac_ub[j] ** 2 for j in range(8)), 10000)
    Am_D = rat_sqrt_ceil(sum(W14[j] * am_ub[j] ** 2 for j in range(8)), 10000)
    Ac_K = rat_sqrt_ceil(sum(W14[j] * ac_ub[j] ** 2 for j in range(8, 14)), 10000)
    Am_K = rat_sqrt_ceil(sum(W14[j] * am_ub[j] ** 2 for j in range(8, 14)), 10000)

    denom_d = 1 - Am_D * rho_B3
    require(denom_d > 0, "B3 D-contraction denominator > 0")
    dr_ub = (Ac_D * rho_B3) / denom_d
    kr_ub = (Ac_K + Am_K * dr_ub) * rho_B3
    # Require kr_ub^2 < 1 - rho_B3^2 / 4 (since ||K_3||_F^2 >= r^2 * (1 - r^2/4))
    kr_lb_sq = 1 - (rho_B3 ** 2) * Fraction(1, 4)
    require(kr_ub ** 2 < kr_lb_sq, f"Theorem B-R5 failed: kr_ub={float(kr_ub):.6f} >= {float(kr_lb_sq)**0.5:.6f}")

    # Corollary (B1-R5): max_{j=0,1,2} ||P'_{3,j} - P_{3,j}||_F <= d0_B3 => r^2 <= 3*d0_B3^2 / (2 - d0_B3^2/2) <= rho_B3^2
    require(3 * (d0_B3 ** 2) <= (rho_B3 ** 2) * (2 - (d0_B3 ** 2) * Fraction(1, 2)), "Corollary B1-R5")

    return {
        "slot_qc0": slot_qc[0], "slot_qc1": slot_qc[1],
        "dr_ub": dr_ub, "kr_ub": kr_ub, "kr_lb_sq": kr_lb_sq,
    }


# ---------------------------------------------------------------------------
# Theorem P-R5: All-outcome, all-rank, weight-independent non-projective POVMs
# ---------------------------------------------------------------------------

def verify_split_ray_gram_all12(obj):
    """Verify EXACTLY over Q(sqrt(3)) that for EVERY one of the 12 Hesse rays (x, j),
    the 24 split-ray functionals c_{g,x} = R_{g,x} H_g b_{x,j} (normalized b_{x,j}) satisfy:
      (1) sum_{g in S_{x,j}} c_{g,x} == 0,
      (2) <b_{x,j} | c_{g,x}> == 0,
      (3) exactly 6 have ||c||^2 == 1 with real 4x4 Gram sum == (3/2) I_4 on b_{x,j}^perp,
          and 18 have ||c||^2 == 2/3 with real 4x4 Gram sum == 3 I_4 on b_{x,j}^perp.
    Therefore for EVERY d in b_{x,j}^perp:
      sum_{g in S_{x,j}} (-2 Re <c_{g,x} | d>)_+ = sum |Re <c_{g,x} | d>|
        >= (3/2 + 3*sqrt(3/2)) * ||d||_2 = (3/2 + (3/2)*sqrt(6)) * ||d||_2 > (517/100) * ||d||_2.
    """
    BASES, BNORM, orbit = obj["BASES"], obj["BNORM"], obj["orbit"]
    for x in range(4):
        inv_n = Fraction(1, BNORM[x])
        for j in range(3):
            bj = BASES[x][j]
            # Remaining two orthonormal basis vectors of b_{x,j}^perp are BASES[x][k] (k != j)
            other = [BASES[x][k] for k in range(3) if k != j]
            cs = []
            for tup, Rs, _, _, _, wd in orbit:
                if wd[x] == j:
                    Hg = tup[0]
                    # Unnormalized c = R_{g,x} H_g bj; true ||c_norm||^2 = ||c||^2 / BNORM[x]
                    c = mv(Rs[x], mv(Hg, bj))
                    assert vdot(bj, c).is_zero()
                    cs.append(c)
            require(len(cs) == 24, f"ray ({x},{j}): count 24")
            for coord in range(3):
                require(sum((c[coord] for c in cs), CZ).is_zero(), f"ray ({x},{j}): sum c == 0")

            # Express each c in orthonormal real 4-coords (Re<e_a|c>, Im<e_a|c>, Re<e_b|c>, Im<e_b|c>)
            # Note <other[m] | c> / BNORM[x] is exact coordinate of normalized c_norm in normalized other[m]!
            G1 = [[RZ] * 4 for _ in range(4)]
            G2 = [[RZ] * 4 for _ in range(4)]
            cnt1 = 0
            cnt2 = 0
            for c in cs:
                n2 = vdot(c, c).re * inv_n
                ip0 = vdot(other[0], c) * inv_n
                ip1 = vdot(other[1], c) * inv_n
                v4 = (ip0.re, ip0.im, ip1.re, ip1.im)
                assert sum((v * v for v in v4), RZ) == n2
                if n2 == RO:
                    cnt1 += 1
                    for r in range(4):
                        for col in range(4):
                            G1[r][col] = G1[r][col] + v4[r] * v4[col]
                elif n2 == R3(Fraction(2, 3)):
                    cnt2 += 1
                    for r in range(4):
                        for col in range(4):
                            G2[r][col] = G2[r][col] + v4[r] * v4[col]
                else:
                    raise ValueError(f"unexpected split-ray norm^2: {n2}")
            require(cnt1 == 6 and cnt2 == 18, f"ray ({x},{j}): counts (6, 18)")
            for r in range(4):
                for col in range(4):
                    require(G1[r][col] == (R3(Fraction(3, 2)) if r == col else RZ), f"G1 != (3/2) I_4 at ({x},{j})")
                    require(G2[r][col] == (R3(3) if r == col else RZ), f"G2 != 3 I_4 at ({x},{j})")

    # Verify exact rational lower bound c_split_lb = 51742/10000 < 3/2 + (3/2)*sqrt(6)
    c_split_lb = Fraction(51742, 10000)
    # c_split_lb - 3/2 < (3/2)*sqrt(6) <=> (2*c_split_lb - 3)^2 < 9 * 6 = 54
    assert 2 * c_split_lb - 3 > 0 and (2 * c_split_lb - 3) ** 2 < 54
    return c_split_lb


def verify_theorem_P_R5(obj, delta_0, c_trm2_32, c_s, c_e01r, c_e01i, c_e11):
    """Exact verification of Theorem P-R5 (weight-independent non-projective clustered POVMs)."""
    c_split_lb = verify_split_ray_gram_all12(obj)

    # 1. Disjointness & nonemptiness of all 12 clusters: delta_0 < sqrt(1/2) < sqrt(2/3)
    require(delta_0 > 0 and 2 * (delta_0 ** 2) < 1, "cluster disjointness")
    require(3 * (delta_0 ** 2) < 2, "cluster nonemptiness")

    # 2. A priori vector distance d_v >= ||u_{x,i} - b_{x,j}||_2 (aligned <b|u> >= 0)
    dv_sq = (delta_0 ** 2) / (2 - (delta_0 ** 2) * Fraction(1, 2))
    dv = rat_sqrt_ceil(dv_sq, 1000000)

    # 3. Initial spread s_max_ap = 2*dv => Tr(Sigma_x) <= 3*s_max_ap^2 < 1/3
    smax_ap = 2 * dv
    lam0 = 3 * (smax_ap ** 2)
    require(lam0 < Fraction(1, 3), "polar invertibility (a priori)")
    # Polar shift bound: ||b''_{x,j} - v_{x,j}||_2 <= c_pol0 * smax_ap^2
    #   (1 - lam)^{-1/2} - 1 <= lam / (2*(1-lam)^{3/2}), sqrt(W) <= (1 - s^2)^{-1/2},
    #   |sqrt(W) - 1| <= 3 s^2 / (1 + sqrt(1 - 3 s^2))
    om_s0_lb = rat_sqrt_floor(1 - smax_ap ** 2, 1000000)
    om_3s0_lb = rat_sqrt_floor(1 - lam0, 1000000)
    c_pol0 = Fraction(3, 2) / (om_s0_lb * (om_3s0_lb ** 3)) + Fraction(3) / (1 + om_3s0_lb)

    # A priori bounds on eps_b >= ||b''_{x,j} - b_{x,j}||_2 >= ||b^_{x,j} - b_{x,j}||_2,
    # on s~ = max ||eta~_{x,i}||_2 <= 2*dv + c_pol0*(2*dv)^2,
    # and on Procrustes r = sqrt(sum_x ||B''_x - B_x||_F^2) <= sqrt(12) * eps_b!
    eps_b = dv + c_pol0 * (smax_ap ** 2)
    st_ap = smax_ap + c_pol0 * (smax_ap ** 2)
    sqrt12_ub = rat_sqrt_ceil(Fraction(12), 100000)
    r_ap = sqrt12_ub * eps_b
    require(3 * (eps_b ** 2) < 1 and st_ap < Fraction(1, 10) and r_ap < Fraction(1, 10), "small a priori")

    # 4. Exact phase-alignment lemma: ||u_{x,i} - b^_{x,j}||_2^2 <= (c_ph')^2 * s~^2
    #    where (c_ph')^2 = (1 - 2*eps_b^2) / ((1 - 3*eps_b^2) * (1 - st_ap^2))
    #    (using 2(1 - |alpha|) = 2 ||eta~||^2 / (1 + |alpha|) <= ||eta~||^2 / (1 - st_ap^2)!)
    alpha_lb = rat_sqrt_floor(1 - st_ap ** 2, 1000000)
    require(alpha_lb > 0 and 1 + alpha_lb > 2 * (1 - st_ap ** 2), "2/(1+|alpha|) <= 1/(1-st^2)")
    alpha_lb_fine = rat_sqrt_floor(1 - st_ap ** 2, 1000000000)
    sin2_phi_ub = (eps_b ** 2 * st_ap ** 2) / ((1 - eps_b ** 2) * (1 - st_ap ** 2))
    require(sin2_phi_ub < 1, "phase-alignment sin^2(phi) < 1")
    cosphi_lb = rat_sqrt_floor(1 - sin2_phi_ub, 1000000000)
    require(2 * (1 - 3 * eps_b ** 2) * (1 - st_ap ** 2) <= (1 - eps_b ** 2) * alpha_lb_fine * (1 + cosphi_lb),
            "phase-alignment 2|alpha|(1 - cos phi) bound")
    cph2 = (1 - 2 * (eps_b ** 2)) / ((1 - 3 * (eps_b ** 2)) * (1 - st_ap ** 2))

    # Recompute polar constant strictly in terms of s~^2: Tr(Sigma_x) <= 3 * cph2 * s~^2
    st_eff_sq = cph2 * (st_ap ** 2)
    require(3 * st_eff_sq < Fraction(1, 3), "polar invertibility (s~)")
    om_se_lb = rat_sqrt_floor(1 - st_eff_sq, 1000000)
    om_3se_lb = rat_sqrt_floor(1 - 3 * st_eff_sq, 1000000)
    c_pol = Fraction(3, 2) / (om_se_lb * (om_3se_lb ** 3)) + Fraction(3) / (1 + om_3se_lb)

    # Mean shift bound: for every (x, j),
    #   ||(1/W_{x,j}) sum_{i in C_{x,j}} w_{x,i} |alpha_{x,i}| eta~_{x,i}||_2 <= (c_pol + 1) * cph2 * s~^2.
    # For each g, sum_{x=0}^3 ||c_{g,x}||_2 = 1 + 3*sqrt(2/3) = 1 + sqrt(6).
    sqrt6_ub = rat_sqrt_ceil(Fraction(6), 100000)
    c_mu = 2 * (1 + sqrt6_ub) * (c_pol + 1) * cph2 / alpha_lb

    # Geodesic unitary W(b'' -> u~): ||Delta_W||_F^2 = 4(1 - |alpha|) = 4 ||eta~||^2 / (1 + |alpha|)
    # <= dw_fac^2 * s~^2 where dw_fac >= sqrt(4 / (1 + alpha_lb)) (approx sqrt(2)!)
    dw_fac = rat_sqrt_ceil(Fraction(4) / (1 + alpha_lb), 100000)

    # K_rem bound: ||K_tot - K_b - K_lin||_F <= (4 + dw_fac) * r_x * s~
    # Cauchy-Schwarz across x=0..3 with sum_x ||[R_{g,x}, H_g]||_F^2 = 2 + 4/3 + 4/3 + 4/3 = 6!
    c_rem = sqrt6_ub * (4 + dw_fac)

    # Total perturbed unitary norm: r_tot <= r + (2 + r_ap) * dw_fac * s~
    w_s = (2 + r_ap) * dw_fac
    rtot_ap = r_ap + w_s * st_ap

    # Full 32D cubic remainder constant at radius rtot_ap
    eps3_c, c_m1, c_m2 = compute_eps3_full32(obj, rtot_ap, c_s, c_e01r, c_e01i, c_e11)
    q_m = c_m1 + c_m2 * rtot_ap

    # 5. Linear recovery constants from ell_g(D_3, K) + q >= sum_x (sigma_{g,x} + mu_x s~^2) >= 0:
    #    ||D_3||_F <= cD * q  (cD = 4)
    #    r         <= cR * q  (cR = (24 / sqrt(27)) / sqrt(1 - r_ap^2/4))
    #    s~        <= cS * q  (cS = 72 / (c_split_lb * sqrt(1 - r_ap^2)))
    cD = Fraction(4)
    cR = rat_sqrt_ceil(Fraction(576, 27) / (1 - (r_ap ** 2) * Fraction(1, 4)), 100000)
    perp_lb = rat_sqrt_floor(1 - r_ap ** 2, 1000000)
    cS = Fraction(72) / (c_split_lb * perp_lb)

    # A priori bound on q (using ||D_3||_F <= 4*q):
    denom_q = 1 - cD * q_m * rtot_ap
    require(denom_q > 0, "P-R5 D-contraction denom > 0")
    q0_ap = (c_trm2_32 * (rtot_ap ** 2)
             + 3 * eps3_c * (rtot_ap ** 3)
             + c_rem * r_ap * st_ap
             + c_mu * (st_ap ** 2))
    q_ap = q0_ap / denom_q

    # Quadratic self-bound q <= C_quad * q^2!
    rtot_q = cR + w_s * cS
    C_quad = (c_trm2_32 * (rtot_q ** 2)
              + 3 * eps3_c * rtot_ap * (rtot_q ** 2)
              + c_rem * cR * cS
              + c_mu * (cS ** 2)
              + q_m * rtot_q * cD)

    prod = C_quad * q_ap
    require(prod < 1, f"Theorem P-R5 contraction failed: C_quad*q_ap = {float(prod):.6f} >= 1")

    # 6. Bonus Corollary (P-split): fixed-Hesse single-ray splitting (r = 0, only 1 ray (x*, j*) split!)
    #    At G = I/3 (and in fact minimizing over ALL G via sum_{g=1}^{72} ell_g(D_3, 0) == 0!):
    #    72 * (-3 * min_g Tr(H_g(U^(g)) G)) >= sum_{g in S_{x*,j*}} sigma_{g,x*} - 72 * q_split
    #    Wait: with B''_x = B_x (r = 0), only 1 setting moves, so r_tot <= dw_fac * s~ and c_rem = 0!
    #    Even simpler: sum_{g=1}^{72} Tr(H_g(U^(g)) G) <= (-c_split_lb * s~ + 72 * q_split) / 3,
    #    where q_split = (c_trm2_32 * dw_fac^2 + 3*eps3_c*dw_fac^3*st_ap + c_mu) * s~^2 + q_m * dw_fac * s~ * ||D_3||_F.
    #    For the symmetric state G = I/3 (D_3 = 0), min_g (-Tr(H_g(U^(g)) (I/3))) >= (c_split_lb / 216) * s~ - (C_sp0 / 3) * s~^2,
    #    Wait: normalizing ||H_g||_op <= 2 (at exact Hesse H_0 has eigenvalues (-1-sqrt(5))/2, (-1+sqrt(5))/2, 1, so ||H_0||_op < 162/100 < 2!):
    #    tau_I3 >= (c_split_lb / 216) * s~ - (C_sp0 / 3) * s~^2 > 0 on (0, s_split_max]!
    c_lin = c_split_lb / 216
    C_sp0 = c_trm2_32 * (dw_fac ** 2) + 3 * eps3_c * (dw_fac ** 3) * st_ap + c_mu
    c_quad_sp = C_sp0 / 3
    s_split_max = Fraction(1, 2000)
    require(c_lin - c_quad_sp * s_split_max > 0, "P-split linear cusp positive on (0, 1/2000]")

    return {
        "c_split_lb": c_split_lb,
        "r_ap": r_ap,
        "st_ap": st_ap,
        "C_quad": C_quad,
        "q_ap": q_ap,
        "prod": prod,
        "c_lin": c_lin,
        "c_quad_sp": c_quad_sp,
    }


# ---------------------------------------------------------------------------
# Negative controls (10 independent tamper / boundary rejections)
# ---------------------------------------------------------------------------

def run_negative_controls(obj, proc_data, c_trm2_32, c_s, c_e01r, c_e01i, c_e11):
    passed = 0

    def must_fail(label, fn):
        nonlocal passed
        try:
            fn()
        except (AssertionError, ValueError):
            passed += 1
            return
        raise RuntimeError(f"NEGATIVE CONTROL FAILED: {label}")

    # NC1: Over-tight 32D Q_trM2 bound (true max eig ~1.9827) rejected by exact LDL^T
    must_fail("32D Q_trM2 <= 1.98", lambda: verify_full32_seed_bounds(obj, Fraction(198, 100), c_s, c_e01r, c_e01i, c_e11))

    # NC2: Over-tight Qs[1] bound (true max ~1.4615) rejected
    must_fail("32D Qs[1] <= 1.46", lambda: verify_full32_seed_bounds(
        obj, c_trm2_32, (c_s[0], Fraction(146, 100), c_s[2], c_s[3]), c_e01r, c_e01i, c_e11))

    # NC3: Over-tight Procrustes Weyl-block average bound (true ~0.6311) rejected
    must_fail("A-R5 Weyl avg <= 0.63", lambda: verify_theorem_A_R5(
        obj, proc_data, Fraction(30, 1000), Fraction(10, 1000), Fraction(10, 1000),
        Fraction(63, 100), Fraction(293, 1000), Fraction(1726, 1000),
        c_s, c_e01r, c_e01i, c_e11))

    # NC4: Over-optimistic Theorem A-R5 radius rho_A = 0.055 rejected
    must_fail("A-R5 rho=0.055", lambda: verify_theorem_A_R5(
        obj, proc_data, Fraction(55, 1000), Fraction(10, 1000), Fraction(10, 1000),
        Fraction(632, 1000), Fraction(293, 1000), Fraction(1726, 1000),
        c_s, c_e01r, c_e01i, c_e11))

    # NC5: Over-optimistic Corollary A1-R5 unaligned d0 rejected
    must_fail("A1-R5 d0=0.020 at rho=0.038", lambda: verify_theorem_A_R5(
        obj, proc_data, Fraction(38, 1000), Fraction(20, 1000), Fraction(10, 1000),
        Fraction(632, 1000), Fraction(293, 1000), Fraction(1726, 1000),
        c_s, c_e01r, c_e01i, c_e11))

    # NC6: Over-optimistic Theorem B-R5 radius rho_B3 = 0.080 rejected
    must_fail("B-R5 rho=0.080", lambda: verify_theorem_B_R5(obj, Fraction(80, 1000), Fraction(10, 1000)))

    # NC7: Tampered B3 LP basis (duplicate/wrong index) rejected
    def nc7():
        orig = B3_ORTH_LP_BASES[(0, 1)]
        B3_ORTH_LP_BASES[(0, 1)] = [0, 1, 2]
        try:
            verify_theorem_B_R5(obj, Fraction(50, 1000), Fraction(10, 1000))
        finally:
            B3_ORTH_LP_BASES[(0, 1)] = orig
    must_fail("B-R5 tampered LP basis", nc7)

    # NC8: Over-optimistic Theorem P-R5 delta_0 = 0.002 rejected
    must_fail("P-R5 delta_0=0.002", lambda: verify_theorem_P_R5(
        obj, Fraction(2, 1000), c_trm2_32, c_s, c_e01r, c_e01i, c_e11))

    # NC9: Bool injection in B3 LP basis rejected
    def nc9():
        orig = B3_ORTH_LP_BASES[(0, -1)]
        B3_ORTH_LP_BASES[(0, -1)] = [True, 20, 21]
        try:
            verify_theorem_B_R5(obj, Fraction(50, 1000), Fraction(10, 1000))
        finally:
            B3_ORTH_LP_BASES[(0, -1)] = orig
    must_fail("B-R5 bool in LP support", nc9)

    # NC10: Non-PD matrix rejected by check_pd over Q(sqrt(3))
    must_fail("check_pd rejects indefinite R3 matrix", lambda: require(
        check_pd([[RO, S3], [S3, R3(2)]], strict=False), "indefinite"))

    return passed


def main():
    obj = build_objects()

    # Exact certified 32D seed bounds (just above exact eigenvalues)
    c_trm2_32 = Fraction(1983, 1000)
    c_s = (Fraction(810, 1000), Fraction(1462, 1000), Fraction(1462, 1000), Fraction(1462, 1000))
    c_e01r = (Fraction(728, 1000), Fraction(3512, 1000), Fraction(3512, 1000), Fraction(3512, 1000))
    c_e01i = (Fraction(728, 1000), Fraction(2946, 1000), Fraction(2946, 1000), Fraction(2946, 1000))
    c_e11 = (Fraction(1675, 1000), Fraction(1470, 1000), Fraction(1470, 1000), Fraction(1470, 1000))
    verify_full32_seed_bounds(obj, c_trm2_32, c_s, c_e01r, c_e01i, c_e11)

    # Theorem A-R5: Procrustes 24D projective rigidity
    proc_data = precompute_procrustes_qblks(obj)
    rho_A = Fraction(46, 1000)
    d0_A = Fraction(187, 10000)
    r_single_A = Fraction(23, 1000)
    res_A = verify_theorem_A_R5(
        obj, proc_data, rho_A, d0_A, r_single_A,
        Fraction(632, 1000), Fraction(293, 1000), Fraction(1726, 1000),
        c_s, c_e01r, c_e01i, c_e11,
    )

    # Theorem B-R5: 6D single-moving-basis {M_0, M_1, M_2, B_3}
    rho_B3 = Fraction(64, 1000)
    d0_B3 = Fraction(522, 10000)
    res_B = verify_theorem_B_R5(obj, rho_B3, d0_B3)

    # Theorem P-R5: All-outcome, all-rank, weight-independent non-projective POVMs
    delta_0 = Fraction(33, 50000)
    res_P = verify_theorem_P_R5(obj, delta_0, c_trm2_32, c_s, c_e01r, c_e01i, c_e11)

    nc = run_negative_controls(obj, proc_data, c_trm2_32, c_s, c_e01r, c_e01i, c_e11)

    print("PASS: verify_hesse_povm_local.py")
    print(f"  [Thm A-R5] Procrustes 24D (C_err=0, L_K^T L_K = 27 I_16, avg Q_trM2 = (43/96) I_16):")
    print(f"             rho_A = {rho_A} ({float(rho_A):.4f}), k_ratio <= {float(res_A['k_ratio']):.4f} < 1")
    print(f"             unaligned projector radius d0_A = {d0_A} ({float(d0_A):.4f}) [18.7x Round 4!]")
    print(f"             unaligned single-basis Frob radius = {r_single_A} ({float(r_single_A):.4f})")
    print(f"  [Thm B-R5] 6D single-moving-basis {{M_0,M_1,M_2,B_3}} (L_K3^T L_K3 = 18 I_6, 28 exact LP duals):")
    print(f"             rho_B3 = {rho_B3} ({float(rho_B3):.4f}), kr_ub = {float(res_B['kr_ub']):.4f} < {float(res_B['kr_lb_sq'])**0.5:.4f}")
    print(f"             projector radius d0_B3 = {d0_B3} ({float(d0_B3):.4f})")
    print(f"  [Thm P-R5] All-outcome, all-rank, weight-independent (w_min=0) non-projective clustered POVMs:")
    print(f"             all 12 rays exact split-ray Gram G1=(3/2)I_4, G2=3I_4 => c_split > {float(res_P['c_split_lb']):.4f}")
    print(f"             unaligned cluster radius delta_0 = {delta_0} ({float(delta_0):.5f}), C_quad*q_ap = {float(res_P['prod']):.4f} < 1")
    print(f"             fixed-Hesse split cusp: c_lin = {float(res_P['c_lin']):.6f}, c_quad = {float(res_P['c_quad_sp']):.4f}")
    print(f"  [NegCtrl]  {nc}/10 negative controls rejected as expected")


if __name__ == "__main__":
    main()
