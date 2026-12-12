#!/usr/bin/env python3
"""Exact algebraic proof and verifier for explicit quantitative local rigidity
of the four Hesse qutrit mutually unbiased bases (pure standard-library Python 3.9+,
assertions enabled, exact arithmetic over Q(sqrt(3)) and Q(sqrt(3))[i]).

Proves two all-state, all-POVM exact quantitative theorems (valid for every shared
two-qutrit state, pure or mixed including rank-deficient marginals, and every
finite collection of complex opposing POVMs, using NO compactness, NO matrix
logarithms, NO implicit function theorem, and NO floating-point approximation):

Theorem A (Full 24-dimensional projective neighborhood around Hesse):
  Let A = (B_0, B_1, B_2, B_3) be the standard Hesse MUB quadruple:
    B_0 = I,  B_{b+1} = {(1, w^j, w^(b-j))/sqrt(3) : j=0,1,2}  (b=0,1,2, w=e^{2pi i/3}).
  Let A' = (B'_0, B'_1, B'_2, B'_3) be any ordered quadruple of orthonormal bases in C^3
  placed in canonical gauge (B'_0 = I, B'_1[:,0] strictly positive real, and
  (B_x^* B'_x)_{jj} > 0 for x=1,2,3, j=0,1,2), with U_x = B'_x B_x^*, Delta_x = U_x - I,
  and r = sqrt(sum_{x=1}^3 ||Delta_x||_F^2).
  If 0 < r <= 159/10000 (= 0.0159), then W(A') = empty.
  Corollaries (verified identically by exact squared rational inequalities):
    (A1) Canonical gauge, single-basis norm: max_{x=1,2,3} ||U_x - I||_F <= 9/1000 (0.009)
         (and not all zero) => W(A') = empty.
    (A2) Canonical gauge, projector norm: max_{x,a} ||P'_{x,a} - P_{x,a}||_F <= 749/100000 (0.00749)
         (and A' != A) => W(A') = empty.
    (A3) Unaligned arbitrary quadruples: if max_{x,a} ||P'_{x,a} - P_{x,a}||_F <= 1/1000 (0.001)
         and A' is not equivalent to A by simultaneous unitary + ray phases, then W(A') = empty.

Theorem B (Specialized explicit ball in the Haagerup 4-parameter complex Hadamard torus):
  For A(theta) = (I, F, diag(1, e^{ia_1}, e^{ib_1}) B_2, diag(1, e^{ia_2}, e^{ib_2}) B_3)
  with theta = (a_1, b_1, a_2, b_2) in R^4:
  If 0 < ||theta||_2 <= 7/100 (= 0.07 rad), then W(A(theta)) = empty.
  In particular, every nonzero point in the 4-cube [-7/200, 7/200]^4 ([-0.035, 0.035]^4)
  has W(A(theta)) = empty.

Method (second-order dual-cone perturbation):
  Starting from the trace-zero exposed dual H_0 = [[-1,-1,0],[-1,0,0],[0,0,1]] on word
  (e_0, (1,1,1), (1,1,w), (1,1,w^2)) with unique decomposition I = sum_x R_x,
  for any perturbation K we explicitly construct Hermitian matrices M_1(K) (linear)
  and M_2(K) (homogeneous quadratic) solving Tr(R_x M_1) = -Tr([R_x, H_0] K_x) and
  Tr(R_x M_2) = r_x (|b_x|^2/mu_x - e_{x,0}^* c_{2,x} e_{x,0}).
  Then H_0 + M_1(K) + M_2(K) + eps_3 I lies strictly in the perturbed dual cone K(w')*
  with cubic remainder eps_3 = O(r^3), cancelling the O(r^{3/2}) primal-stability loss
  and shrinking the O(r^2) coefficient by >10x (full 24D) / >25x (Haagerup 4-torus).
  All spectral upper/lower bounds are certified by exact LDL^T factorization over Q(sqrt(3)),
  and Haagerup LP weights are solved and verified exactly over Q(sqrt(3)).

Run:
  python3 -B verify_hesse_radius.py
"""
from collections import deque
from fractions import Fraction
import sys

if not __debug__:
    raise RuntimeError("Run verify_hesse_radius.py with assertions enabled (no -O).")


# --- Exact real quadratic field Q(sqrt(3)): a + b*sqrt(3), a, b in Fraction ---

class R3:
    """Exact element a + b * sqrt(3) in Q(sqrt(3))."""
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
        """Exact sign (-1, 0, +1) of a + b*sqrt(3)."""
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

    def __repr__(self):
        return f"R3({self.a}, {self.b})"


RZ = R3(0)
RO = R3(1)
S3 = R3(0, 1)


class C3:
    """Exact element re + i * im in Q(sqrt(3))[i]."""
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
W = C3(R3(Fraction(-1, 2)), R3(0, Fraction(1, 2)))      # exp(2 pi i / 3)
W2 = C3(R3(Fraction(-1, 2)), R3(0, Fraction(-1, 2)))    # exp(4 pi i / 3)
ROOTS = (CO, W, W2)
D3 = (0, 1, 2)


def require(cond, msg):
    if not cond:
        raise ValueError(msg)


# --- 3x3 matrix helpers over C3 ---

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


def mtr(A):
    return A[0][0] + A[1][1] + A[2][2]


def mtr_prod(A, B):
    """Tr(A B)."""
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


# --- Exact LDL^T positive-definiteness check over Q(sqrt(3)) ---

def is_pd_r3(M, strict=True):
    """Exact symmetric LDL^T factorization over Q(sqrt(3)).
    Returns True iff M is positive definite (strict=True) or PSD (strict=False)."""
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
            # For PSD, entire remaining row/col must be zero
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
    """Fast exact symmetric LDL^T over pure Q (when all b == 0)."""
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
    """Exact nullspace basis (list of column vectors in R3^n) of m x n matrix C."""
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
    """Solve m x k system A y = b (m >= k, full column rank k) exactly over Q(sqrt(3))."""
    m = len(A)
    k = len(A[0])
    M = [list(A[i]) + [b[i]] for i in range(m)]
    r = 0
    for c in range(k):
        piv = next((i for i in range(r, m) if not M[i][c].is_zero()), None)
        require(piv is not None, "singular LP basis")
        M[r], M[piv] = M[piv], M[r]
        inv = RO / M[r][c]
        M[r] = [x * inv for x in M[r]]
        for i in range(m):
            if i != r and not M[i][c].is_zero():
                f = M[i][c]
                M[i] = [M[i][j] - f * M[r][j] for j in range(k + 1)]
        r += 1
    for i in range(k, m):
        require(M[i][k].is_zero(), "inconsistent LP basis")
    return [M[i][k] for i in range(k)]


# --- Build exact Hesse objects, orthogonal Hermitian basis, M1, M2 ---

def build_objects():
    I3 = tuple(tuple(CO if i == j else CZ for j in D3) for i in D3)
    # Unnormalized rays: B_0 norm^2 = 1, B_{1,2,3} norm^2 = 3
    BASES = (I3,) + tuple(
        tuple((CO, ROOTS[j], ROOTS[(b - j) % 3]) for j in D3)
        for b in D3
    )
    BNORM = (1, 3, 3, 3)

    H0 = (
        (C3(-1), C3(-1), CZ),
        (C3(-1), CZ, CZ),
        (CZ, CZ, CO),
    )
    assert is_herm(H0) and mtr(H0).is_zero()

    WORD = tuple(BASES[x][0] for x in range(4))
    # Unnormalized kernel vectors v0 and orthogonal plane complements v1
    V0 = (
        (CZ, CO, CZ),
        (CO, CZ, -CO),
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
    WEIGHTS = (Fraction(1), Fraction(1, 3), Fraction(1, 3), Fraction(1, 3))
    MU = (Fraction(1), Fraction(2, 3), Fraction(2, 3), Fraction(2, 3))
    RW = (Fraction(1), Fraction(2, 3), Fraction(2, 3), Fraction(2, 3))
    EFFECTS = tuple(outer(V0[x], WEIGHTS[x]) for x in range(4))

    # Verify exact orthogonality, plane compressions, and unique decomposition sum R_x = I
    for x in range(4):
        assert vdot(WORD[x], V0[x]).is_zero()
        assert vdot(WORD[x], V1[x]).is_zero()
        assert vdot(V0[x], V1[x]).is_zero()
        assert vdot(V0[x], V0[x]) == C3(N0[x])
        assert vdot(V1[x], V1[x]) == C3(N1[x])
        assert vquad(H0, V0[x], V0[x]).is_zero()
        assert vquad(H0, V0[x], V1[x]).is_zero()
        assert vquad(H0, V1[x], V1[x]) == C3(MU[x] * N1[x])
        assert mtr(EFFECTS[x]) == C3(RW[x])
    sumR = EFFECTS[0]
    for x in (1, 2, 3):
        sumR = madd(sumR, EFFECTS[x])
    assert sumR == I3

    # Exact orthogonal unnormalized basis of 8-dim traceless Hermitian space: Tr(B_a B_b) = W8[a] delta_{ab}
    def eij(i, j, val):
        return tuple(tuple(val if (r == i and c == j) else CZ for c in D3) for r in D3)

    B8 = (
        madd(eij(0, 0, CO), eij(1, 1, C3(-1))),                               # w=2
        madd(madd(eij(0, 0, CO), eij(1, 1, CO)), eij(2, 2, C3(-2))),          # w=6
        madd(eij(0, 1, CO), eij(1, 0, CO)),                                   # w=2
        madd(eij(0, 1, -CI), eij(1, 0, CI)),                                  # w=2
        madd(eij(0, 2, CO), eij(2, 0, CO)),                                   # w=2
        madd(eij(0, 2, -CI), eij(2, 0, CI)),                                  # w=2
        madd(eij(1, 2, CO), eij(2, 1, CO)),                                   # w=2
        madd(eij(1, 2, -CI), eij(2, 1, CI)),                                  # w=2
    )
    W8 = (Fraction(2), Fraction(6), Fraction(2), Fraction(2), Fraction(2), Fraction(2), Fraction(2), Fraction(2))
    for a in range(8):
        assert is_herm(B8[a]) and mtr(B8[a]).is_zero()
        for b in range(8):
            assert mtr_prod(B8[a], B8[b]) == (C3(W8[a]) if a == b else CZ)

    # Anti-Hermitian basis K_a = i * B8[a]; ||sum k_a K_a||_F^2 = sum W8[a] k_a^2
    K8 = tuple(mscale(CI, B) for B in B8)
    W32 = W8 * 4

    # Verify closed-form M_from_t(t0, t1, t2, t3) solves Tr(R_x M) = t_x, Tr(M) = sum t_x
    def M_from_t(t0, t1, t2, t3):
        ms = C3((t1 + t2 + t3) * Fraction(1, 2))
        m1 = C3(t0)
        m02 = -(CO * t1 + W2 * t2 + W * t3)
        return (
            (ms, CZ, m02),
            (CZ, m1, CZ),
            (m02.conj(), CZ, ms),
        )

    for idx in range(4):
        ts = [RO if k == idx else RZ for k in range(4)]
        M = M_from_t(*ts)
        assert is_herm(M) and mtr(M) == CO
        for x in range(4):
            assert mtr_prod(EFFECTS[x], M) == (CO if x == idx else CZ)

    # First-order dual map M1_cols[8*x + a] for K_x = K8[a]
    COMMS_RH = tuple(mcomm(EFFECTS[x], H0) for x in range(4))
    COMMS_HK = tuple(mcomm(H0, K8[a]) for a in range(8))
    M1_cols = []
    for x in range(4):
        for a in range(8):
            val = -mtr_prod(COMMS_RH[x], K8[a])
            assert val.im.is_zero()
            ts = [RZ, RZ, RZ, RZ]
            ts[x] = val.re
            M1 = M_from_t(*ts)
            # Check exact first-order cancellation: Tr(R_y (M1 + delta_{xy}[H0, K8[a]])) == 0
            for y in range(4):
                Tmat = madd(M1, COMMS_HK[a]) if y == x else M1
                assert mtr_prod(EFFECTS[y], Tmat).is_zero()
            M1_cols.append(M1)

    # Build 72-element Clifford orbit with canonical lexicographic sorting
    X = ((CZ, CZ, CO), (CO, CZ, CZ), (CZ, CO, CZ))
    Z = ((CO, CZ, CZ), (CZ, W, CZ), (CZ, CZ, W2))
    F = tuple(tuple(ROOTS[(i * j) % 3] for j in D3) for i in D3)  # F F^* = 3 I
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
                # Keep Ug compact: if nn divisible by 9, divide Un by 3
                while nn % 9 == 0:
                    Un = mscale(Fraction(1, 3), Un)
                    nn //= 9
                seen[k] = (ordered, Un, nn, tuple(perm[pg[x]] for x in range(4)))
                q.append(seen[k])
    require(len(seen) == 72, "Clifford orbit size 72")

    # Sort canonically by key
    orbit = [seen[k] for k in sorted(seen.keys())]

    # Partition into 8 disjoint Weyl blocks of size 9 and verify exact zero sum in every block!
    weyl_gens = gens[:2]
    unassigned = set(sorted(seen.keys()))
    blocks = []
    while unassigned:
        seed_k = min(unassigned)
        blk = {seed_k}
        bq = deque([seen[seed_k][0]])
        while bq:
            t_cur = bq.popleft()
            for U, nrm, _ in weyl_gens:
                t_nxt = tuple(conj_u(U, nrm, A) for A in t_cur)
                kn = tup_key(t_nxt)
                if kn not in blk:
                    blk.add(kn)
                    bq.append(t_nxt)
        require(len(blk) == 9, "Weyl block size 9")
        # Verify exact coordinatewise sum == 0 on all 5 matrices in the block
        for pos in range(5):
            smat = ((CZ, CZ, CZ), (CZ, CZ, CZ), (CZ, CZ, CZ))
            for kb in blk:
                smat = madd(smat, seen[kb][0][pos])
            require(all(smat[i][j].is_zero() for i in D3 for j in D3), "Weyl block zero sum")
        blocks.append(blk)
        unassigned -= blk
    require(len(blocks) == 8, "8 Weyl blocks")

    # Build exact L_full (72 x 40) over Q(sqrt(3)) in unnormalized basis (B8, K8 x 4)
    L_full = []
    for tup, _, _, _ in orbit:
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

    return {
        "I3": I3, "BASES": BASES, "BNORM": BNORM, "H0": H0, "WORD": WORD,
        "V0": V0, "N0": N0, "V1": V1, "N1": N1, "MU": MU, "RW": RW,
        "EFFECTS": EFFECTS, "B8": B8, "W8": W8, "K8": K8, "W32": W32,
        "M_from_t": M_from_t, "M1_cols": M1_cols, "COMMS_HK": COMMS_HK,
        "orbit": orbit, "L_full": L_full,
    }


def verify_seed_constants(obj, c_trm2_bound, c_s_bounds, c_e01_sq_bounds, c_e11_bounds):
    """Verify exact spectral bounds on the seed M1 and M2 quadratic forms via LDL^T over Q(sqrt(3))."""
    H0 = obj["H0"]
    V0, N0, V1, N1 = obj["V0"], obj["N0"], obj["V1"], obj["N1"]
    MU, RW = obj["MU"], obj["RW"]
    K8, W32 = obj["K8"], obj["W32"]
    M1_cols, COMMS_HK = obj["M1_cols"], obj["COMMS_HK"]
    M_from_t = obj["M_from_t"]

    # 1. ||M1(K)||_F^2 <= 4 ||K||_F^2  (exact C_M1 = 2)
    G_M1 = [[RZ] * 32 for _ in range(32)]
    for i in range(32):
        for j in range(i, 32):
            v = mtr_prod(M1_cols[i], M1_cols[j])
            assert v.im.is_zero()
            G_M1[i][j] = G_M1[j][i] = v.re
    diff_M1 = [[(R3(4 * W32[i]) if i == j else RZ) - G_M1[i][j] for j in range(32)] for i in range(32)]
    require(check_pd(diff_M1, strict=False), "C_M1 <= 2")

    # 2. |b_x(K)|^2 <= C_b2[x] ||K||_F^2  (exact: [1, 5/3, 5/3, 5/3])
    #    |d_x(K)|^2 <= C_d2[x] ||K||_F^2  (exact: [1, 4/3, 4/3, 4/3])
    cb2_exact = (Fraction(1), Fraction(5, 3), Fraction(5, 3), Fraction(5, 3))
    cd2_exact = (Fraction(1), Fraction(4, 3), Fraction(4, 3), Fraction(4, 3))
    b_vecs = []
    for x in range(4):
        bv = []
        dv = []
        for col in range(32):
            cx, ca = divmod(col, 8)
            Tm = madd(M1_cols[col], COMMS_HK[ca]) if cx == x else M1_cols[col]
            bv.append(vquad(Tm, V0[x], V1[x]))  # unnormalized: divide |.|^2 by N0[x]*N1[x]
            dq = vquad(Tm, V1[x], V1[x])
            assert dq.im.is_zero()
            dv.append(dq.re * (Fraction(1) / N1[x]))
        b_vecs.append(bv)
        # Check d_x: ||d_x||_{W32^{-1}}^2 <= cd2_exact[x] (Cauchy-Schwarz!)
        d_norm2 = sum((dv[c] * dv[c] * (Fraction(1) / W32[c]) for c in range(32)), RZ)
        require(d_norm2 == R3(cd2_exact[x]), "C_d exact norm^2")
        # Check b_x: 2x2 Gram matrix of (Re b, Im b) in W32^{-1} inner product!
        inv_n01 = Fraction(1) / (N0[x] * N1[x])
        g00 = sum((bv[c].re * bv[c].re * (inv_n01 / W32[c]) for c in range(32)), RZ)
        g11 = sum((bv[c].im * bv[c].im * (inv_n01 / W32[c]) for c in range(32)), RZ)
        g01 = sum((bv[c].re * bv[c].im * (inv_n01 / W32[c]) for c in range(32)), RZ)
        B2 = [[R3(cb2_exact[x]) - g00, -g01], [-g01, R3(cb2_exact[x]) - g11]]
        require(check_pd(B2, strict=False), "C_b exact 2x2")

    # 3. Precompute symmetric bilinear matrix c2_sym[x][i][j] for 0 <= i <= j < 32
    #    where c2_x(K) = 0.5[[H0, K_x], K_x] + [M1(K), K_x]
    #    Bilinearized: 0.25([[H0, K_i], K_j] + [[H0, K_j], K_i]) + 0.5([M1_i, K_j] + [M1_j, K_i])
    Qs = [[[RZ] * 32 for _ in range(32)] for _ in range(4)]
    Qe01r = [[[RZ] * 32 for _ in range(32)] for _ in range(4)]
    Qe01i = [[[RZ] * 32 for _ in range(32)] for _ in range(4)]
    Qe11 = [[[RZ] * 32 for _ in range(32)] for _ in range(4)]

    # Precompute [[H0, K8[a]], K8[b]]
    CC = [[mcomm(COMMS_HK[a], K8[b]) for b in range(8)] for a in range(8)]
    # Precompute [M1_cols[i], K8[a]]
    MK = [[mcomm(M1_cols[i], K8[a]) for a in range(8)] for i in range(32)]

    for i in range(32):
        xi, ai = divmod(i, 8)
        for j in range(i, 32):
            xj, aj = divmod(j, 8)
            s_ij = [RZ] * 4
            c2_ij = [None] * 4
            for x in range(4):
                # Build symmetric bilinear c2_x(e_i, e_j)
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
                # Re(b_i^* b_j) / (N0 * N1 * MU)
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

    # Check Q_trM2 = sum_x Qs[x] <= c_trm2_bound * diag(W32)
    Qtr_diff = [
        [(R3(c_trm2_bound * W32[i]) if i == j else RZ) - (Qs[0][i][j] + Qs[1][i][j] + Qs[2][i][j] + Qs[3][i][j])
         for j in range(32)]
        for i in range(32)
    ]
    require(check_pd(Qtr_diff, strict=True), "C_trM2 upper bound")

    # Check -c_s[x] W <= Qs[x] <= c_s[x] W
    for x in range(4):
        bx = c_s_bounds[x]
        Mp = [[(R3(bx * W32[i]) if i == j else RZ) - Qs[x][i][j] for j in range(32)] for i in range(32)]
        Mn = [[(R3(bx * W32[i]) if i == j else RZ) + Qs[x][i][j] for j in range(32)] for i in range(32)]
        require(check_pd(Mp, strict=True) and check_pd(Mn, strict=True), f"C_s[{x}] bound")

    # Check |e01_x|^2 = (Re q01)^2/(N0 N1) + (Im q01)^2/(N0 N1): bound each component separately!
    for x in range(4):
        br, bi = c_e01_sq_bounds[x]  # rational upper bounds on |Re(q01)| and |Im(q01)| (unnormalized!)
        for Qpart, bp, label in ((Qe01r[x], br, "r"), (Qe01i[x], bi, "i")):
            Mp = [[(R3(bp * W32[i]) if i == j else RZ) - Qpart[i][j] for j in range(32)] for i in range(32)]
            Mn = [[(R3(bp * W32[i]) if i == j else RZ) + Qpart[i][j] for j in range(32)] for i in range(32)]
            require(check_pd(Mp, strict=True) and check_pd(Mn, strict=True), f"C_e01{label}[{x}] bound")

    # Check |e11_x| <= c_e11_bounds[x]
    for x in range(4):
        be = c_e11_bounds[x]
        Mp = [[(R3(be * W32[i]) if i == j else RZ) - Qe11[x][i][j] for j in range(32)] for i in range(32)]
        Mn = [[(R3(be * W32[i]) if i == j else RZ) + Qe11[x][i][j] for j in range(32)] for i in range(32)]
        require(check_pd(Mp, strict=True) and check_pd(Mn, strict=True), f"C_e11[{x}] bound")

    return Qs, Qe01r, Qe01i, Qe11, b_vecs


def verify_theorem_A(obj, rho, lam_K_bound, c_trm2, c_s, c_e01_unnorm, c_e11):
    """Exact verification of Theorem A (Full 24D quantitative Hesse rigidity)."""
    BASES, BNORM = obj["BASES"], obj["BNORM"]
    B8, W8, W32 = obj["B8"], obj["W8"], obj["W32"]
    L_full = obj["L_full"]
    MU, N0, N1 = obj["MU"], obj["N0"], obj["N1"]

    # Build exact 16-row linear gauge constraint matrix C on k in R^{32}:
    #   K_0 = 0 (8 eqs)
    #   diag(B_x^* K_x B_x) = 0 for x=1,2,3 (2 traceless eqs each -> 6 eqs)
    #   Im((K_1 u)_j) - Im((K_1 u)_0) = 0 for j=1,2 where u = (1,1,1) (2 eqs)
    C_rows = []
    for a in range(8):
        row = [RZ] * 32
        row[a] = RO
        C_rows.append(row)
    for x in (1, 2, 3):
        bx = BASES[x]
        # B_x^* B8[a] B_x diagonal: v_j^* B8[a] v_j for j=0,1 (j=2 redundant since Tr(B8[a])=0)
        for j in (0, 1):
            row = [RZ] * 32
            for a in range(8):
                v = vquad(B8[a], bx[j], bx[j])
                assert v.im.is_zero()
                row[8 * x + a] = v.re
            C_rows.append(row)
    u = (CO, CO, CO)  # unnormalized (1,1,1); K_1 u = i H_1 u => Im((K_1 u)_j) = Re((H_1 u)_j)
    for j in (1, 2):
        row = [RZ] * 32
        for a in range(8):
            hu = mv(B8[a], u)
            row[8 * 1 + a] = hu[j].re - hu[0].re
        C_rows.append(row)

    Z_cols, crk = nullspace_r3(C_rows)
    require(crk == 16 and len(Z_cols) == 16, "gauge subspace dim 16")

    # Verify L_D^T L_D == 36 * diag(W8) and L_D^T L_K == 0 EXACTLY!
    L_D = [row[:8] for row in L_full]
    L_K = []
    for row in L_full:
        rk = row[8:]
        L_K.append([sum((rk[c] * Z_cols[j][c] for c in range(32)), RZ) for j in range(16)])

    for a in range(8):
        for b in range(8):
            s = sum((L_D[g][a] * L_D[g][b] for g in range(72)), RZ)
            require(s == (R3(36 * W8[a]) if a == b else RZ), "L_D exact isometry 36")
        for j in range(16):
            s = sum((L_D[g][a] * L_K[g][j] for g in range(72)), RZ)
            require(s.is_zero(), "L_D orthogonal to L_K")

    # Verify exact Frobenius inner product matrix W_K = Z^T diag(W32) Z and L_K^T L_K >= lam_K * W_K
    W_K = [[RZ] * 16 for _ in range(16)]
    G_K = [[RZ] * 16 for _ in range(16)]
    for i in range(16):
        for j in range(i, 16):
            w_ij = sum((Z_cols[i][c] * Z_cols[j][c] * W32[c] for c in range(32)), RZ)
            g_ij = sum((L_K[g][i] * L_K[g][j] for g in range(72)), RZ)
            W_K[i][j] = W_K[j][i] = w_ij
            G_K[i][j] = G_K[j][i] = g_ij
    diff_K = [[G_K[i][j] - W_K[i][j] * lam_K_bound for j in range(16)] for i in range(16)]
    require(check_pd(diff_K, strict=True), "L_K min eigenvalue bound")

    # Exact rational scalar upper bounds (all verified by exact squaring!)
    # ||H_0 - c_0 I||_op = (3 + sqrt(5))/4 <= 131/100? Check: (131*4/100 - 3)^2 = (224/100)^2 = 5.0176 > 5!
    h0_op = Fraction(131, 100)
    assert (4 * h0_op - 3) ** 2 > 5 and 4 * h0_op - 3 > 0

    # sqrt(3/2) <= 1225/1000 (check 1.225^2 = 1.500625 > 1.5)
    sqrt_3_2 = Fraction(1225, 1000)
    assert sqrt_3_2 ** 2 > Fraction(3, 2)

    # sqrt(3)/2 <= 867/1000 (check 0.867^2 = 0.751689 > 3/4)
    sqrt3_half = Fraction(867, 1000)
    assert sqrt3_half ** 2 > Fraction(3, 4)

    # C_M1 = 2 (exact); C_M2 upper bound: c_s[0]^2 + 3*(c_s[1]^2+c_s[2]^2+c_s[3]^2) <= c_M2^2
    c_m1 = Fraction(2)
    cm2_sq = c_s[0] ** 2 + 3 * (c_s[1] ** 2 + c_s[2] ** 2 + c_s[3] ** 2)
    c_m2 = Fraction(447, 100)
    require(c_m2 ** 2 >= cm2_sq, "C_M2 rational upper bound")

    # C_b[x] and C_d[x] rational upper bounds: cb^2 in {1, 5/3}, cd^2 in {1, 4/3}
    cb_ub = (Fraction(1), Fraction(1291, 1000), Fraction(1291, 1000), Fraction(1291, 1000))
    cb2_ex = (Fraction(1), Fraction(5, 3), Fraction(5, 3), Fraction(5, 3))
    cd_ub = (Fraction(1), Fraction(1155, 1000), Fraction(1155, 1000), Fraction(1155, 1000))
    cd2_ex = (Fraction(1), Fraction(4, 3), Fraction(4, 3), Fraction(4, 3))
    for x in range(4):
        assert cb_ub[x] ** 2 >= cb2_ex[x] and cd_ub[x] ** 2 >= cd2_ex[x]

    ce01_ub = []
    for x in range(4):
        br, bi = c_e01_unnorm[x]
        sq = (br ** 2 + bi ** 2) / (N0[x] * N1[x])
        # tight rational ceiling (3 decimal places)
        num = 1
        while Fraction(num, 1000) ** 2 < sq:
            num += 1
        ce01_ub.append(Fraction(num, 1000))

    eps3_c = Fraction(0)
    for x in range(4):
        de = cd_ub[x] + c_e11[x] * rho
        m_low = MU[x] - de * rho
        require(m_low > 0, "positive 2x2 denominator")
        schur_c = (cb2_ex[x] * de + MU[x] * (2 * cb_ub[x] * ce01_ub[x] + ce01_ub[x] ** 2 * rho)) / (MU[x] * m_low)
        r3_c = (1 + rho * Fraction(1, 2)) * h0_op + 2 * c_m1 + 2 * c_m2
        if schur_c + r3_c > eps3_c:
            eps3_c = schur_c + r3_c

    # Per-element quadratic bound: ell_g(D, K_g) >= -(q_c * r^2 + q_m * r * ||D||_F)
    q_c = c_trm2 + 3 * eps3_c * rho + sqrt_3_2
    q_m = c_m1 + c_m2 * rho

    # 8 Weyl blocks of size 9 summing to 0 => ||L (D, K_g)||_2^2 <= 8 * 72 * q^2 = 576 * q^2.
    # Since L_D^T L_K = 0 and L_D^T L_D = 36 W_D:
    #   36 ||D||_F^2 <= 576 q^2 => ||D||_F <= 4 q
    #   lam_K ||K_g||_F^2 <= 576 q^2 => ||K_g||_F <= (24 / sqrt(lam_K)) q
    cD = Fraction(4)
    denom_d = 1 - q_m * cD * rho
    require(denom_d > 0, "D contraction denominator positive")
    q_over_r = (q_c * rho) / denom_d

    # Need: (24 / sqrt(lam_K)) * q_over_r < sqrt(1 - rho^2/4) - (sqrt(3)/2) * rho
    # Choose exact rational s_low <= sqrt(1 - rho^2/4): s_low = 1 - rho^2/4 (since 1-t <= sqrt(1-t) for t in [0,1]!)
    s_low = 1 - (rho ** 2) * Fraction(1, 4)
    assert s_low > 0 and s_low ** 2 <= 1 - (rho ** 2) * Fraction(1, 4)
    kg_low = s_low - sqrt3_half * rho
    require(kg_low > 0, "K_g lower bound positive")
    require(576 * (q_over_r ** 2) < lam_K_bound * (kg_low ** 2), "Theorem A main contradiction inequality")

    # Verify Corollary (A1): max_{x=1,2,3} ||U_x - I||_F <= r_single = 9/1000 => r <= sqrt(3)*r_single <= rho
    r_single = Fraction(9, 1000)
    require(3 * (r_single ** 2) <= rho ** 2, "Corollary A1")

    # Verify Corollary (A2): canonical gauge delta_P <= 3/400 => r <= rho
    # r^2 = sum_{x=1}^3 sum_{j=0}^2 d_{xj}^2 / (1 + sqrt(1 - d_{xj}^2/2)) <= 9 * dP^2 / (1 + (1 - dP^2/2))
    dP = Fraction(749, 100000)
    r_from_dP_sq = 9 * (dP ** 2) / (2 - (dP ** 2) * Fraction(1, 2))
    require(r_from_dP_sq <= rho ** 2, "Corollary A2")

    # Verify Corollary (A3): unaligned delta_0 <= 1/1000 => after gauge alignment d2 <= dP
    d0 = Fraction(1, 1000)
    v0_sq = 3 * (d0 ** 2) / (2 - (d0 ** 2) * Fraction(1, 2))
    s1 = Fraction(17321, 10000000)
    require(s1 ** 2 >= 2 * v0_sq, "v0 alignment bound")
    d1 = d0 + s1
    vu_sq = (d1 ** 2) / (2 - (d1 ** 2) * Fraction(1, 2))
    vu_ub = Fraction(19320, 10000000)
    require(vu_ub ** 2 >= vu_sq, "vu alignment bound")
    inv_s3_low = Fraction(57735, 100000)
    assert 3 * (inv_s3_low ** 2) < 1
    assert inv_s3_low > vu_ub
    phi_ub = vu_ub / (inv_s3_low - vu_ub)
    sqrt2_ub = Fraction(141422, 100000)
    assert sqrt2_ub ** 2 > 2
    d2 = d1 + sqrt2_ub * phi_ub
    require(d2 <= dP, "Corollary A3")
    return float(q_c), float(q_m), float(eps3_c), float(d2)


# Exact sparse simplex basis indices (in canonical sorted 72-orbit ordering)
# for L_T^T y = +- e_j (j = 0..11) — populated below!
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


def build_torus_bounds(obj, rho_torus, seed_Q):
    """Compute exact rational upper bounds (qc_vec[g], qm_vec[g]) over all 72 orbit elements
    for the Haagerup 4-torus, certifying every 4x4 bound via exact LDL^T over Q(sqrt(3))!"""
    Qs, Qe01r, Qe01i, Qe11, b_vecs = seed_Q
    B8, W8, W32 = obj["B8"], obj["W8"], obj["W32"]
    H0, V0, N0, V1, N1, MU = obj["H0"], obj["V0"], obj["N0"], obj["V1"], obj["N1"], obj["MU"]
    M1_cols, COMMS_HK = obj["M1_cols"], obj["COMMS_HK"]
    orbit, L_full = obj["orbit"], obj["L_full"]

    # Traceless diagonal generators:
    #   D1 = diag(-1/3, 2/3, -1/3) = (-1/2) B0 + (1/6) B1
    #   D2 = diag(-1/3, -1/3, 2/3) = (0)    B0 + (-1/3) B1
    D1 = ((C3(Fraction(-1, 3)), CZ, CZ), (CZ, C3(Fraction(2, 3)), CZ), (CZ, CZ, C3(Fraction(-1, 3))))
    D2 = ((C3(Fraction(-1, 3)), CZ, CZ), (CZ, C3(Fraction(-1, 3)), CZ), (CZ, CZ, C3(Fraction(2, 3))))
    assert D1 == madd(mscale(Fraction(-1, 2), B8[0]), mscale(Fraction(1, 6), B8[1]))
    assert D2 == mscale(Fraction(-1, 3), B8[1])

    # L_T (72 x 12): columns 0..7 are D in B8 basis, columns 8..11 are (da1, db1, da2, db2)
    L_T = []
    for row in L_full:
        r_t = list(row[:8])
        # K_2 = i (da1 D1 + db1 D2), K_3 = i (da2 D1 + db2 D2)
        for bx in (2, 3):
            off = 8 + 8 * bx
            r_t.append(row[off + 0] * Fraction(-1, 2) + row[off + 1] * Fraction(1, 6))
            r_t.append(row[off + 1] * Fraction(-1, 3))
        L_T.append(r_t)

    # Helper: tight rational upper bound on lam_max(4x4 symmetric Q) certified by exact LDL^T!
    def cert_max_eig4(Q, abs_mode=False):
        # Float estimate via Frobenius norm / power iteration, then refine by exact LDL^T bisection!
        fn2 = sum(Q[i][j].to_float() ** 2 for i in range(4) for j in range(4))
        hi_n = max(1, int(fn2 ** 0.5 * 500) + 2)
        lo_n = 0 if abs_mode else -hi_n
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
        while not ok(hi_n):
            hi_n *= 2
        if not abs_mode and ok(0):
            return Fraction(0)
        lo_n = 0
        while lo_n + 1 < hi_n:
            mid = (lo_n + hi_n) // 2
            if ok(mid):
                hi_n = mid
            else:
                lo_n = mid
        return Fraction(hi_n, 500)

    def pull4(Q32, T):
        """Return 4x4 matrix T^T Q32 T over Q(sqrt(3))."""
        # Sparse exploit: T has <= 16 nonzeros per col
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

    def rat_sqrt_ub(q_val, denom=500):
        if q_val <= 0:
            return Fraction(0)
        n = max(0, int((float(q_val) ** 0.5) * denom))
        while Fraction(n, denom) ** 2 < q_val:
            n += 1
        return Fraction(n, denom)

    Qtr32 = [[Qs[0][i][j] + Qs[1][i][j] + Qs[2][i][j] + Qs[3][i][j] for j in range(32)] for i in range(32)]
    sqrt2_ub = Fraction(1415, 1000)
    assert sqrt2_ub ** 2 > 2
    sqrt2_div3_ub = Fraction(472, 1000)
    assert 9 * (sqrt2_div3_ub ** 2) > 2

    # Note: orbit has only a few distinct values, cache by (Ug_key, pg) — 72 is already tiny (~0.2s)!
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
            # U_g^* Dmat U_g = (1/ng) Uadj Dmat Ug
            Dt = mscale(inv_ng, mm(mm(Uadj, Dmat), Ug))
            mat_m = ((CZ, CZ, CZ), (CZ, CZ, CZ), (CZ, CZ, CZ))
            for a in range(8):
                v = mtr_prod(Dt, B8[a])
                assert v.im.is_zero()
                coeff = v.re * (Fraction(1) / W8[a])
                T[8 * sx + a][j] = coeff
                if not coeff.is_zero():
                    mat_m = madd(mat_m, mscale(coeff, M1_cols[8 * sx + a]))
            Mj.append(mat_m)

        # ||M1(theta)||_F^2 and ||M1_0(theta)||_F^2 (traceless)
        Gm1 = [[RZ] * 4 for _ in range(4)]
        Gm1_0 = [[RZ] * 4 for _ in range(4)]
        trs = [mtr(Mj[j]).re for j in range(4)]
        for i in range(4):
            for j in range(i, 4):
                v = mtr_prod(Mj[i], Mj[j])
                assert v.im.is_zero()
                Gm1[i][j] = Gm1[j][i] = v.re
                v0 = v.re - trs[i] * trs[j] * Fraction(1, 3)
                Gm1_0[i][j] = Gm1_0[j][i] = v0
        c_m1 = rat_sqrt_ub(cert_max_eig4(Gm1))
        c_m1_0 = rat_sqrt_ub(cert_max_eig4(Gm1_0))

        # Tr(M2(theta)) <= c_tr ||theta||_2^2
        c_tr = cert_max_eig4(pull4(Qtr32, T))
        cs = [cert_max_eig4(pull4(Qs[x], T), abs_mode=True) for x in range(4)]
        c_m2 = rat_sqrt_ub(cs[0] ** 2 + 3 * (cs[1] ** 2 + cs[2] ** 2 + cs[3] ** 2))

        Hg = tup[0]
        hoff_sq = sum((Hg[i][j].norm2() for i in D3 for j in D3 if i != j), RZ)
        # Convert R3 upper bound on hoff_sq to Fraction
        hoff_sq_f = Fraction(int(hoff_sq.to_float() * 10000) + 1, 10000)
        require(R3(hoff_sq_f) >= hoff_sq, "h_off^2 bound")
        h_off = rat_sqrt_ub(hoff_sq_f)

        eps3 = Fraction(0)
        for x in range(4):
            # b_x(theta), d_x(theta)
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
                assert qd.im.is_zero()
                d_v[j] = qd.re * (Fraction(1) / N1[x])
            inv_n01 = Fraction(1) / (N0[x] * N1[x])
            g00 = sum((br_v[j] * br_v[j] for j in range(4)), RZ) * inv_n01
            g11 = sum((bi_v[j] * bi_v[j] for j in range(4)), RZ) * inv_n01
            g01 = sum((br_v[j] * bi_v[j] for j in range(4)), RZ) * inv_n01
            # max eig of 2x2 Gram matrix via exact check: tr/2 + sqrt((tr/2)^2 - det) <= cb2
            cb2_n = max(1, int((g00.to_float() + g11.to_float()) * 500) + 2)
            def ok2(num):
                v = R3(Fraction(num, 500))
                return check_pd([[v - g00, -g01], [-g01, v - g11]], strict=True)
            lo2, hi2 = 0, cb2_n
            while not ok2(hi2): hi2 *= 2
            while lo2 + 1 < hi2:
                m2 = (lo2 + hi2) // 2
                if ok2(m2): hi2 = m2
                else: lo2 = m2
            cb2 = Fraction(hi2, 500)
            cb = rat_sqrt_ub(cb2)
            cd2_r3 = sum((d_v[j] * d_v[j] for j in range(4)), RZ)
            cd2_f = Fraction(int(cd2_r3.to_float() * 10000) + 1, 10000)
            require(R3(cd2_f) >= cd2_r3, "cd^2 bound")
            cd = rat_sqrt_ub(cd2_f)

            er = cert_max_eig4(pull4(Qe01r[x], T), abs_mode=True)
            ei = cert_max_eig4(pull4(Qe01i[x], T), abs_mode=True)
            ce01 = rat_sqrt_ub((er ** 2 + ei ** 2) * inv_n01)
            ce11 = cert_max_eig4(pull4(Qe11[x], T), abs_mode=True)

            de = cd + ce11 * rho_torus
            m_low = MU[x] - de * rho_torus
            require(m_low > 0, "torus 2x2 denominator positive")
            sc = (cb2 * de + MU[x] * (2 * cb * ce01 + ce01 ** 2 * rho_torus)) / (MU[x] * m_low)
            if pg[x] in (2, 3):
                r3 = sqrt2_div3_ub * h_off + c_m1_0 + sqrt2_ub * c_m2
            else:
                r3 = Fraction(0)
            if sc + r3 > eps3:
                eps3 = sc + r3

        qc_vec.append(c_tr + 3 * eps3 * rho_torus)
        qm_vec.append(c_m1 + c_m2 * rho_torus)

    return L_T, qc_vec, qm_vec


def verify_theorem_B(L_T, qc_vec, qm_vec, rho_torus, W8, bases_dict):
    """Verify exact LP duals L_T[B]^T y = +- e_j, y >= 0 over Q(sqrt(3)) and derive ||theta||_2 < ||theta||_2."""
    dc_sq = RZ
    dm_sq = RZ
    for j in range(8):
        wc = RZ
        wm = RZ
        for sgn in (-1, 1):
            idx = bases_dict[(j, sgn)]
            require(len(idx) == len(set(idx)) and all(0 <= i < 72 for i in idx), "valid LP basis indices")
            # A is 12 x k with column c = L_T[idx[c]]
            A = [[L_T[i][r] for i in idx] for r in range(12)]
            rhs = [R3(sgn) if r == j else RZ for r in range(12)]
            y = solve_overdet_r3(A, rhs)
            require(all(yk >= RZ for yk in y), "nonnegative LP dual")
            # Double-check residual directly
            for r in range(12):
                s = sum((L_T[idx[c]][r] * y[c] for c in range(len(idx))), RZ)
                require(s == rhs[r], "LP dual equality")
            vc = sum((y[c] * qc_vec[idx[c]] for c in range(len(idx))), RZ)
            vm = sum((y[c] * qm_vec[idx[c]] for c in range(len(idx))), RZ)
            if vc > wc:
                wc = vc
            if vm > wm:
                wm = vm
        # ||D||_F^2 = sum_{j=0}^7 W8[j] d_j^2!
        # By Minkowski triangle inequality on weighted l2 norm:
        # sqrt(sum W8[j] (wc_j r^2 + wm_j r ||D||)^2) <= sqrt(sum W8[j] wc_j^2) r^2 + sqrt(sum W8[j] wm_j^2) r ||D||
        dc_sq = dc_sq + wc * wc * W8[j]
        dm_sq = dm_sq + wm * wm * W8[j]

    # Exact rational upper bounds Dc, Dm
    Dc = Fraction(int(dc_sq.to_float() ** 0.5 * 10000) + 1, 10000)
    Dm = Fraction(int(dm_sq.to_float() ** 0.5 * 10000) + 1, 10000)
    require(R3(Dc * Dc) >= dc_sq and R3(Dm * Dm) >= dm_sq, "Dc/Dm bounds")
    denom = 1 - Dm * rho_torus
    require(denom > 0, "torus D contraction")
    d_over_r = (Dc * rho_torus) / denom

    tk_sq = RZ
    for j in range(8, 12):
        wt = RZ
        for sgn in (-1, 1):
            idx = bases_dict[(j, sgn)]
            require(len(idx) == len(set(idx)) and all(0 <= i < 72 for i in idx), "valid LP basis indices")
            A = [[L_T[i][r] for i in idx] for r in range(12)]
            rhs = [R3(sgn) if r == j else RZ for r in range(12)]
            y = solve_overdet_r3(A, rhs)
            require(all(yk >= RZ for yk in y), "nonnegative LP dual")
            for r in range(12):
                s = sum((L_T[idx[c]][r] * y[c] for c in range(len(idx))), RZ)
                require(s == rhs[r], "LP dual equality")
            val = sum((y[c] * (qc_vec[idx[c]] + qm_vec[idx[c]] * d_over_r) for c in range(len(idx))), RZ)
            if val > wt:
                wt = val
        tk_sq = tk_sq + wt * wt

    # Need sqrt(tk_sq) * rho_torus < 1  <=>  tk_sq * rho_torus^2 < 1!
    require(tk_sq * (rho_torus ** 2) < RO, "Theorem B main contradiction inequality")
    return float(tk_sq.to_float() ** 0.5 * float(rho_torus)), float(Dc), float(Dm)


def expect_fail(fn, expected):
    try:
        fn()
    except ValueError as err:
        require(str(err) == expected, f"expected {expected!r}, got {str(err)!r}")
    else:
        raise AssertionError(f"negative control unexpectedly passed (expected {expected!r})")


def main():
    obj = build_objects()
    c_trm2 = Fraction(1983, 1000)
    c_s = (Fraction(81, 100), Fraction(1462, 1000), Fraction(1462, 1000), Fraction(1462, 1000))
    # Unnormalized |Re(v0^* tot v1)| and |Im(v0^* tot v1)| bounds (will check exact values)
    c_e01_u = (
        (Fraction(73, 100), Fraction(73, 100)),
        (Fraction(352, 100), Fraction(295, 100)),
        (Fraction(352, 100), Fraction(295, 100)),
        (Fraction(352, 100), Fraction(295, 100)),
    )
    c_e11 = (Fraction(1675, 1000), Fraction(147, 100), Fraction(147, 100), Fraction(147, 100))

    seed_Q = verify_seed_constants(obj, c_trm2, c_s, c_e01_u, c_e11)

    rho_A = Fraction(159, 10000)
    lam_K = Fraction(3803, 1000)
    qc_A, qm_A, e3_A, d2_A = verify_theorem_A(obj, rho_A, lam_K, c_trm2, c_s, c_e01_u, c_e11)

    rho_B = Fraction(7, 100)
    L_T, qc_B, qm_B = build_torus_bounds(obj, rho_B, seed_Q)
    ratio_B, Dc_B, Dm_B = verify_theorem_B(L_T, qc_B, qm_B, rho_B, obj["W8"], TORUS_LP_BASES)

    # Negative controls (6 mutations)
    expect_fail(lambda: verify_seed_constants(obj, Fraction(198, 100), c_s, c_e01_u, c_e11),
                "C_trM2 upper bound")
    expect_fail(lambda: verify_theorem_A(obj, rho_A, Fraction(381, 100), c_trm2, c_s, c_e01_u, c_e11),
                "L_K min eigenvalue bound")
    expect_fail(lambda: verify_theorem_A(obj, Fraction(18, 1000), lam_K, c_trm2, c_s, c_e01_u, c_e11),
                "Theorem A main contradiction inequality")
    expect_fail(lambda: verify_theorem_B(L_T, qc_B, qm_B, Fraction(9, 100), obj["W8"], TORUS_LP_BASES),
                "Theorem B main contradiction inequality")
    bad_bases = dict(TORUS_LP_BASES)
    bad_bases[(8, 1)] = TORUS_LP_BASES[(8, -1)]  # wrong sign -> negative y!
    expect_fail(lambda: verify_theorem_B(L_T, qc_B, qm_B, rho_B, obj["W8"], bad_bases),
                "nonnegative LP dual")
    bad_e11 = (Fraction(15, 10),) + c_e11[1:]
    expect_fail(lambda: verify_seed_constants(obj, c_trm2, c_s, c_e01_u, bad_e11),
                "C_e11[0] bound")

    print("PASS: Exact quantitative local rigidity of the four Hesse qutrit MUBs verified over Q(sqrt(3)).")
    print(f"  Theorem A (Full 24D projective space, all states, all finite POVMs):")
    print(f"    - Canonical gauge ||Delta||_F <= {rho_A} ({float(rho_A):.4f}): W(A') = empty.")
    print(f"    - Canonical gauge max_x ||U_x - I||_F <= 9/1000 (0.0090): W(A') = empty.")
    print(f"    - Canonical gauge max_{{x,a}} ||P'_{{x,a}} - P_{{x,a}}||_F <= 749/100000 (0.00749): W(A') = empty.")
    print(f"    - Unaligned arbitrary quadruple max_{{x,a}} ||P'_{{x,a}} - P_{{x,a}}||_F <= 1/1000 (0.0010): W(A') = empty (aligned <= {d2_A:.6f}).")
    print(f"    - Constants: q_c={qc_A:.4f}, q_m={qm_A:.4f}, eps3_c={e3_A:.4f}, lam_K >= {lam_K}.")
    print(f"  Theorem B (Haagerup 4-torus, all states, all finite POVMs):")
    print(f"    - ||theta||_2 <= {rho_B} ({float(rho_B):.4f} rad), contains [-7/200, 7/200]^4 ([-0.035, 0.035]^4): W(A(theta)) = empty.")
    print(f"    - Contraction ratio sqrt(tk_sq)*rho = {ratio_B:.5f} < 1 (Dc={Dc_B:.4f}, Dm={Dm_B:.4f}).")
    print(f"  Negative controls: 6/6 rejected with exact expected reasons.")


if __name__ == "__main__":
    main()
