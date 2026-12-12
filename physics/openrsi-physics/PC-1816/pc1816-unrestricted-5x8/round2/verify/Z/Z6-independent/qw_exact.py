#!/usr/bin/env python3
"""Independent exact helpers (written for the Z6 adversarial check; no code from
round2/phasecopy is imported).

Rays are handled through their projectors P = v v^dagger.  For Eisenstein seeds
these have entries in Q(omega), omega = exp(2 pi i / 3), so everything below is
exact: an element of Q(omega) is a pair (a, b) of Fractions meaning a + b*omega,
with omega^2 = -1 - omega.  A projector is a 3x3 tuple of such pairs.
"""
import cmath
import itertools
import math
from fractions import Fraction as Fr

SQ3 = math.sqrt(3.0)
ZERO = (Fr(0), Fr(0))
ONE = (Fr(1), Fr(0))
ZETA = (Fr(1), Fr(1))          # exp(i pi/3) = 1 + omega
PERMS = list(itertools.permutations(range(3)))


# ----------------------------------------------------------- Q(omega) arithmetic
def qadd(x, y):
    return (x[0] + y[0], x[1] + y[1])


def qsub(x, y):
    return (x[0] - y[0], x[1] - y[1])


def qmul(x, y):
    a, b = x
    c, d = y
    return (a * c - b * d, a * d + b * c - b * d)


def qconj(x):
    a, b = x
    return (a - b, -b)


def qnorm(x):           # |x|^2, a rational
    a, b = x
    return a * a - a * b + b * b


def qdiv(x, y):
    n = qnorm(y)
    if n == 0:
        raise ZeroDivisionError
    z = qmul(x, qconj(y))
    return (z[0] / n, z[1] / n)


def qpow(x, e):
    r = ONE
    for _ in range(e):
        r = qmul(r, x)
    return r


def qc(x):              # to complex
    return complex(float(x[0]) - float(x[1]) / 2.0, float(x[1]) * SQ3 / 2.0)


def qround(z, n):
    """Round the complex number n*z to the nearest Eisenstein integer; return
    the element (a/n, b/n) and the rounding error of n*z."""
    w = n * z
    b = round(2.0 * w.imag / SQ3)
    a = round(w.real + b / 2.0)
    err = abs(complex(a - b / 2.0, b * SQ3 / 2.0) - w)
    return (Fr(a, n), Fr(b, n)), err


def isreal(x):
    return x[1] == 0


# ----------------------------------------------------------- projectors
def mat_mul(A, B):
    return tuple(tuple(
        qadd(qadd(qmul(A[i][0], B[0][j]), qmul(A[i][1], B[1][j])), qmul(A[i][2], B[2][j]))
        for j in range(3)) for i in range(3))


def mat_tr(A):
    return qadd(qadd(A[0][0], A[1][1]), A[2][2])


def proj_key(P):
    return tuple(c for row in P for z in row for c in z)


def std_proj(k):
    return tuple(tuple(ONE if (i == j == k) else ZERO for j in range(3)) for i in range(3))


def check_projector(P):
    """Exact: Hermitian, trace 1, P^2 = P (hence rank one)."""
    for i in range(3):
        for j in range(3):
            if P[i][j] != qconj(P[j][i]):
                return False
    if mat_tr(P) != ONE:
        return False
    return mat_mul(P, P) == P


def float_proj(v):
    nv = math.sqrt(sum(abs(x) ** 2 for x in v))
    v = [x / nv for x in v]
    return [[v[i] * v[j].conjugate() for j in range(3)] for i in range(3)]


def exact_proj_from_float(v, nmax=2000, tol=1e-6):
    """Find the smallest n <= nmax such that n * (v v^dag) is an Eisenstein
    integer matrix up to tol; return the exact projector (verified exactly to be
    a rank-one projector) and the max float deviation, or (None, None)."""
    Pf = float_proj(v)
    for n in range(1, nmax + 1):
        rows = []
        ok = True
        for i in range(3):
            row = []
            for j in range(3):
                z, err = qround(Pf[i][j], n)
                if err > tol:
                    ok = False
                    break
                row.append(z)
            if not ok:
                break
            rows.append(tuple(row))
        if not ok:
            continue
        P = tuple(rows)
        if not check_projector(P):
            continue
        dev = max(abs(qc(P[i][j]) - Pf[i][j]) for i in range(3) for j in range(3))
        return P, dev
    return None, None


def conj_diag(P, d):
    """D P D^dagger for D = diag(d0, d1, d2) with d_i unit elements of Q(omega)."""
    return tuple(tuple(qmul(qmul(d[i], P[i][j]), qconj(d[j])) for j in range(3)) for i in range(3))


def perm_conj(P, perm, c):
    Q = tuple(tuple(P[perm[i]][perm[j]] for j in range(3)) for i in range(3))
    if c:
        Q = tuple(tuple(qconj(Q[i][j]) for j in range(3)) for i in range(3))
    return Q


def overlap(P, Q):      # tr(PQ) = |<a|b>|^2, rational
    t = (Fr(0), Fr(0))
    for i in range(3):
        for j in range(3):
            t = qadd(t, qmul(P[i][j], Q[j][i]))
    assert t[1] == 0
    return t[0]


# ----------------------------------------------------------- configurations
def basis_key(B):
    return frozenset(proj_key(P) for P in B)


def config_key(al):
    return frozenset(basis_key(B) for B in al)


def distinct(al):
    seen = {}
    for B in al:
        k = basis_key(B)
        if k not in seen:
            seen[k] = B
    return list(seen.values())


def find_monomial(A, B):
    """Exact search for (c, perm, D) with D * perm_conj(A) * D^dag = B as sets of
    bases.  Complete: the phases are forced by anchor rays.  Returns a dict or None."""
    if len(A) != len(B):
        return None
    keyB = config_key(B)
    raysB = [P for X in B for P in X]
    for c in (0, 1):
        for perm in PERMS:
            A1 = [[perm_conj(P, perm, c) for P in X] for X in A]
            raysA = [P for X in A1 for P in X]
            for u in candidate_phases(raysA, raysB):
                d = (ONE, qconj(u[0]), qconj(u[1]))
                A2 = [[conj_diag(P, d) for P in X] for X in A1]
                if config_key(A2) == keyB:
                    return {'conj': c, 'perm': list(perm),
                            'd1': [str(d[1][0]), str(d[1][1])], 'd2': [str(d[2][0]), str(d[2][1])]}
    return None


def _diag(P):
    return (P[0][0], P[1][1], P[2][2])


def candidate_phases(raysA, raysB):
    """Candidate (u1, u2) = (conj d1, conj d2) (d0 = 1) such that the map
    P -> D P D^dag sends some anchor of A onto a ray of B.  P'_01 = u1 P_01,
    P'_02 = u2 P_02, P'_12 = conj(u1) u2 P_12."""
    nz = lambda P, i, j: P[i][j] != ZERO
    full = [P for P in raysA if nz(P, 0, 1) and nz(P, 0, 2)]
    out = []
    if full:
        R = full[0]
        for Q in raysB:
            if _diag(Q) != _diag(R) or not (nz(Q, 0, 1) and nz(Q, 0, 2)):
                continue
            u1 = qdiv(Q[0][1], R[0][1])
            u2 = qdiv(Q[0][2], R[0][2])
            if qnorm(u1) == 1 and qnorm(u2) == 1:
                out.append((u1, u2))
        return out
    # partial supports: determine u1 and u2 separately
    e01 = [P for P in raysA if nz(P, 0, 1)]
    e02 = [P for P in raysA if nz(P, 0, 2)]
    e12 = [P for P in raysA if nz(P, 1, 2)]

    def cands(R, i, j):
        res = []
        for Q in raysB:
            if _diag(Q) != _diag(R) or not nz(Q, i, j):
                continue
            u = qdiv(Q[i][j], R[i][j])
            if qnorm(u) == 1:
                res.append(u)
        return res
    U1 = cands(e01[0], 0, 1) if e01 else None
    U2 = cands(e02[0], 0, 2) if e02 else None
    if U1 is not None and U2 is not None:
        return [(a, b) for a in U1 for b in U2]
    if U1 is not None and U2 is None:
        if e12:   # u2 = u1 * Q12 / R12
            R = e12[0]
            res = []
            for a in U1:
                for Q in raysB:
                    if _diag(Q) != _diag(R) or not nz(Q, 1, 2):
                        continue
                    b = qmul(a, qdiv(Q[1][2], R[1][2]))
                    if qnorm(b) == 1:
                        res.append((a, b))
            return res
        return [(a, ONE) for a in U1]            # coordinate 2 isolated
    if U2 is not None and U1 is None:
        if e12:   # P'_12 = conj(u1) u2 P12 -> conj(u1) = Q12/(u2 R12)
            R = e12[0]
            res = []
            for b in U2:
                for Q in raysB:
                    if _diag(Q) != _diag(R) or not nz(Q, 1, 2):
                        continue
                    ca = qdiv(Q[1][2], qmul(b, R[1][2]))
                    if qnorm(ca) == 1:
                        res.append((qconj(ca), b))
            return res
        return [(ONE, b) for b in U2]
    # coordinate 0 isolated
    if e12:
        R = e12[0]
        res = []
        for Q in raysB:
            if _diag(Q) != _diag(R) or not nz(Q, 1, 2):
                continue
            b = qdiv(Q[1][2], R[1][2])      # with u1 = 1
            if qnorm(b) == 1:
                res.append((ONE, b))
        return res
    return [(ONE, ONE)]


# ----------------------------------------------------------- invariants
def _canon_matrix(M):
    """3x3 rational matrix up to row and column permutations and transpose."""
    best = None
    for Mx in (M, [list(r) for r in zip(*M)]):
        for p in PERMS:
            for q in PERMS:
                t = tuple(Mx[p[i]][q[j]] for i in range(3) for j in range(3))
                if best is None or t < best:
                    best = t
    return best


def _imul(x, y):
    a, b = x
    c, d = y
    return (a * c - b * d, a * d + b * c - b * d)


def invariants(al):
    """Exact invariants under arbitrary unitaries AND antiunitaries of the set of
    bases al: m, the multiset of canonical basis-pair overlap matrices, and the
    multiset over unordered triples of ray slots of {tr(PQR), conj tr(PQR)}
    (encoded as (Re, |b|) for tr = a + b*omega, Re = a - b/2)."""
    m = len(al)
    pairs = []
    for X, Y in itertools.combinations(al, 2):
        M = [[overlap(P, Q) for Q in Y] for P in X]
        pairs.append(_canon_matrix(M))
    pairs.sort()
    rays = [P for X in al for P in X]
    N = 1
    for P in rays:
        for row in P:
            for z in row:
                for c in z:
                    N = N * c.denominator // math.gcd(N, c.denominator)
    W = []
    for P in rays:
        Wi = []
        for row in P:
            r = []
            for z in row:
                a, b = z[0] * N, z[1] * N
                assert a.denominator == 1 and b.denominator == 1
                r.append((int(a), int(b)))
            Wi.append(r)
        W.append(Wi)
    n = len(rays)
    prod = {}
    for i in range(n):
        Wi = W[i]
        for j in range(i + 1, n):
            Wj = W[j]
            prod[(i, j)] = [[_isum3(_imul(Wi[r][0], Wj[0][s]), _imul(Wi[r][1], Wj[1][s]), _imul(Wi[r][2], Wj[2][s]))
                             for s in range(3)] for r in range(3)]
    trip = []
    N3 = N ** 3
    for i, j, k in itertools.combinations(range(n), 3):
        X = prod[(i, j)]
        Wk = W[k]
        A = 0
        B = 0
        for r in range(3):
            for s in range(3):
                a, b = _imul(X[r][s], Wk[s][r])
                A += a
                B += b
        trip.append((Fr(2 * A - B, 2 * N3), Fr(abs(B), N3)))
    trip.sort()
    return (m, tuple(pairs), tuple(trip))


def _isum3(x, y, z):
    return (x[0] + y[0] + z[0], x[1] + y[1] + z[1])
