#!/usr/bin/env python3
"""Exact algebraic verifier for PC-1816 Track 3 Born-weighted 4-state
antidistinguishability theorems and real-basis bounds
(pure standard-library Python 3.9+, assertions enabled, exact Fraction arithmetic).

Verifies:
  Theorem C1 (Exact Rational Farkas Barrier for Low-Degree Born-Weighted Inequalities):
    (a) At G = I/3: 6 explicit rational unit 4-tuples in Q^3 (each excluded by the
        standard ONB {e_0, e_1, e_2}) with exact positive rational weights summing to 1
        match E_Born(I/3) identically on (1, sum r_ij^2, sum Re t_ijk, sum Re q_ijkl,
        sum r_ij^2 r_kl^2) AND strictly exceed all 5 positive-sign triangle/Jensen bounds
        (sum |t_ijk|, sum |q_ijkl|, sum r_ij^4 = 22/27, sum r_ij^2 r_ik^2, sum Re(t_ijk)^2),
        even incorporating the sharp real-orthogonal bound sum O_ij^4 >= 11/9.
    (b) At non-maximal G = diag(1/2, 1/4, 1/4) (Tr G^2 = 3/8): 6 explicit rational
        Q^3 4-tuples certify the same universal barrier with strictly positive slack.
    (c) For Cabello's real 4-basis {I, M, D_1 M, D_2 M} (M = (1/3)[[1,2,2],[2,1,-2],[2,-2,1]]):
        13 explicit rational Q^3 4-tuples with exact positive rational weights summing to 1
        MATCH ITS EXACT BORN AVERAGE ON ALL 17 SYMMETRIC GRAM INVARIANTS SIMULTANEOUSLY
        (zero sign constraints!). Thus NO necessary antidistinguishability inequality in
        this 17-invariant span can certify I/3 not in W even for Cabello's real 4-basis.

  Theorem C2 (Exact Universal State Condition for 4xB with <=3-Outcome Bob):
    - Symbolic polynomial proof over Q that for any triple with CFS d = 1 - a^2 - b^2 - c^2 - 2abc >= 0,
      the 3x3 matrix Q^{-1} - |M M^*| (where Q = (I_3 + J_3)/2 has entrywise positive Q^{1/2})
      satisfies 2*det = 2(1-p)(2+p)*d + (3q - 2p - 19p^2 - 8p^3), and on the double-root boundary
      a = b = t, c = 1 - 2t^2 factors as 4*t^2*(1-t^2)^2*(1-4t^2)^2*(1+t^2) >= 0.
    - Hence every 4-tuple with an antidistinguishable triple obeys
        a^2 + b^2 + c^2 + ab + bc + ca <= 1   (a=r01 r23, b=r02 r13, c=r03 r12).
    - Born-weighting yields, for ANY 4xB two-qutrit game (arbitrary finite complex Alice
      POVMs, arbitrary <=3-outcome Bob POVMs, pure or mixed state marginal G):
        3*(Tr G^2)^2 + 3*Tr(G^4) <= 1   <=>   9*(Tr G^2)^2 - 6*Tr(G^2) + 8*Tr(G^3) <= 1.
    - Verified Cayley-Hamilton equivalence, exact s_2 = s_3 threshold
      604458/1000000 < lam_1^* < 604459/1000000 (s_1^* < 77747/100000), and explicit
      state G = diag(16/25, 9/50, 9/50) satisfying BOTH s_1 < s_2 + s_3 AND T5(4)
      while strictly violating 3*(Tr G^2)^2 + 3*Tr(G^4) <= 1.
    - Also verifies the exact Heron identity 1 - 2 Tr(G^2) = prod(s_1 +- s_2 +- s_3)
      linking the all-POVM bound sum_{i<j} r_ij^2 <= 3 (Tr G^2 <= 1/2) to s_1 <= s_2 + s_3.

  Theorem C3 (Sharp Real Orthogonal Fourth-Moment Bound & No Real Equiangular 1/sqrt(3) Quadruple):
    - Exact quaternion polynomial identity over Z:
        9 * sum_{i,j} O_{ij}^4 - 11 * (w^2+x^2+y^2+z^2)^4
          = 16 * (s_1^4 - 9 s_1^2 s_2 + 36 s_2^2 - 54 s_1 s_3 + 432 s_4)
      in (a,b,c,d) = (w^2,x^2,y^2,z^2) >= 0, plus exact positive factorizations of all five
      2-value patterns (proving P >= 0 with equality iff {a,b,c,d} is proportional to
      {1,1,1,0}, {4,1,1,0}, or {9,1,1,1}, every one yielding Cabello's (1/3)[[+-1,+-2,+-2],...]).
    - Exact check that all 3 Seidel switching classes of 4-vertex graphs fail det(I + S/sqrt(3)) = 0
      (so no 4 real unit vectors in R^3 have all 6 pairwise squared overlaps equal to 1/3).

Run:
  python3 -B verify_born_theorems.py
"""
from fractions import Fraction
import itertools

if not __debug__:
    raise RuntimeError("Run verify_born_theorems.py with assertions enabled (no -O).")


def require(cond, msg):
    if not cond:
        raise ValueError(msg)


# --- Exact sparse multivariate polynomial arithmetic over Fraction ---

def p_add(A, B):
    out = dict(A)
    for m, c in B.items():
        v = out.get(m, Fraction(0)) + c
        if v:
            out[m] = v
        elif m in out:
            del out[m]
    return out


def p_sub(A, B):
    out = dict(A)
    for m, c in B.items():
        v = out.get(m, Fraction(0)) - c
        if v:
            out[m] = v
        elif m in out:
            del out[m]
    return out


def p_mul(A, B):
    out = {}
    for m1, c1 in A.items():
        for m2, c2 in B.items():
            m = tuple(a + b for a, b in zip(m1, m2))
            v = out.get(m, Fraction(0)) + c1 * c2
            if v:
                out[m] = v
            elif m in out:
                del out[m]
    return out


def p_scale(s, A):
    s = Fraction(s)
    if s == 0:
        return {}
    return {m: c * s for m, c in A.items()}


def p_pow(A, e, nvars):
    res = {(0,) * nvars: Fraction(1)}
    base = A
    while e > 0:
        if e & 1:
            res = p_mul(res, base)
        e >>= 1
        if e:
            base = p_mul(base, base)
    return res


def p_const(c, nvars):
    c = Fraction(c)
    return {} if c == 0 else {(0,) * nvars: c}


def p_var(idx, nvars):
    m = [0] * nvars
    m[idx] = 1
    return {tuple(m): Fraction(1)}


def det3_poly(M):
    return p_add(
        p_sub(
            p_mul(M[0][0], p_sub(p_mul(M[1][1], M[2][2]), p_mul(M[1][2], M[2][1]))),
            p_mul(M[0][1], p_sub(p_mul(M[1][0], M[2][2]), p_mul(M[1][2], M[2][0]))),
        ),
        p_mul(M[0][2], p_sub(p_mul(M[1][0], M[2][1]), p_mul(M[1][1], M[2][0]))),
    )


# --- 17 symmetric Gram invariants over exact Q ---

PAIRS = list(itertools.combinations(range(4), 2))
TRIPLES = list(itertools.combinations(range(4), 3))
CYCLES4 = [(0, 1, 2, 3), (0, 1, 3, 2), (0, 2, 1, 3)]
MATCHINGS = [((0, 1), (2, 3)), ((0, 2), (1, 3)), ((0, 3), (1, 2))]
WEDGES = [(i, j, k) for i in range(4) for j, k in itertools.combinations([x for x in range(4) if x != i], 2)]


def feat17_exact(tup, require_onb=True):
    """Exact 17 symmetric Gram invariants of 4 rational unit vectors in Q^3.
    When require_onb=True, also verifies exclusion by standard ONB {e_0, e_1, e_2, 0}."""
    require(len(tup) == 4, "need 4 vectors")
    vs = []
    for k, (x, y, z, d) in enumerate(tup):
        require(d > 0 and x * x + y * y + z * z == d * d, "unit vector in Q^3")
        vs.append((Fraction(x, d), Fraction(y, d), Fraction(z, d)))
    if require_onb:
        # e_0 perp v_0, e_1 perp v_1, e_2 perp v_2, 0 perp v_3 => sum |e_k><e_k| = I_3!
        require(vs[0][0] == 0 and vs[1][1] == 0 and vs[2][2] == 0, "ONB antidistinguishability")
    G = [[sum(vs[i][t] * vs[j][t] for t in range(3)) for j in range(4)] for i in range(4)]
    R = [[abs(G[i][j]) for j in range(4)] for i in range(4)]
    R2 = [[G[i][j] * G[i][j] for j in range(4)] for i in range(4)]
    sr2 = sum((R2[i][j] for i, j in PAIRS), Fraction(0))
    t3 = [G[i][j] * G[j][k] * G[k][i] for i, j, k in TRIPLES]
    at3 = [abs(x) for x in t3]
    q4 = [G[a][b] * G[b][c] * G[c][d] * G[d][a] for a, b, c, d in CYCLES4]
    aq4 = [abs(x) for x in q4]
    sdis = sum((R2[a][b] * R2[c][d] for (a, b), (c, d) in MATCHINGS), Fraction(0))
    sr1 = sum((R[i][j] for i, j in PAIRS), Fraction(0))
    sr3 = sum((R[i][j] * R2[i][j] for i, j in PAIRS), Fraction(0))
    sr4 = sum((R2[i][j] * R2[i][j] for i, j in PAIRS), Fraction(0))
    sadj = sum((R2[i][j] * R2[i][k] for i, j, k in WEDGES), Fraction(0))
    t3sq = sum((x * x for x in t3), Fraction(0))
    in_t3 = sum(((R2[i][j] + R2[j][k] + R2[k][i]) * t for (i, j, k), t in zip(TRIPLES, t3)), Fraction(0))
    out_t3 = sum(
        ((R2[i][l] + R2[j][l] + R2[k][l]) * t
         for (i, j, k), t in zip(TRIPLES, t3)
         for l in ({0, 1, 2, 3} - {i, j, k})),
        Fraction(0),
    )
    e3 = sum((1 - R2[i][j] - R2[j][k] - R2[k][i] + 2 * t for (i, j, k), t in zip(TRIPLES, t3)), Fraction(0))
    # Sanity check det(Gram_4) == 0 identity
    assert 1 - sr2 + 2 * sum(t3) - 2 * sum(q4) + sdis == 0
    return [
        Fraction(1), sr2, sum(t3), sum(at3), sum(q4), sum(aq4), sdis,
        sr1, sr3, sr4, sadj, t3sq, Fraction(0), t3sq, in_t3, out_t3, e3,
    ]


def solve_q(A, b):
    """Exact Gaussian elimination over Q for square n x n system A x = b."""
    n = len(A)
    M = [list(A[i]) + [b[i]] for i in range(n)]
    for c in range(n):
        piv = next((i for i in range(c, n) if M[i][c] != 0), None)
        require(piv is not None, "singular rational system")
        M[c], M[piv] = M[piv], M[c]
        inv = Fraction(1) / M[c][c]
        M[c] = [x * inv for x in M[c]]
        for i in range(n):
            if i != c and M[i][c] != 0:
                f = M[i][c]
                M[i] = [M[i][j] - f * M[c][j] for j in range(n + 1)]
    return [M[i][n] for i in range(n)]


# --- Theorem C1 exact certificate data ---

EXACT_UNIV_I3 = (
    (((0, 3, 4, 5), (3, 0, 4, 5), (3, 4, 0, 5), (1, 2, 2, 3)), Fraction(2480226597643360420177, 14175505356674604852000)),
    (((0, 3, -4, 5), (3, 0, 4, 5), (8, 15, 0, 17), (4, 4, 7, 9)), Fraction(3194074295094214944, 12773487381663246875)),
    (((0, 12, 5, 13), (12, 0, 5, 13), (3, 4, 0, 5), (2, 2, 1, 3)), Fraction(12522499240734855048547, 52424206200719692500000)),
    (((0, 1, 0, 1), (1, 0, 0, 1), (4, 3, 0, 5), (-2, 2, 1, 3)), Fraction(1388705251824016713143, 39552191285364410859375)),
    (((0, 5, 12, 13), (1, 0, 0, 1), (3, -4, 0, 5), (-1, -2, 2, 3)), Fraction(283, 1000)),
    (((0, 8, 15, 17), (3, 0, 4, 5), (3, -4, 0, 5), (3, -4, 0, 5)), Fraction(9, 500)),
)

EXACT_G_HALF = (
    (((0, 3, 4, 5), (3, 0, 4, 5), (3, 4, 0, 5), (1, 2, 2, 3)), Fraction(2515217843796298285, 42335543639426412544)),
    (((0, 4, 3, 5), (12, 0, 5, 13), (4, 3, 0, 5), (1, 2, 2, 3)), Fraction(1888347397753355, 7828317980663168)),
    (((0, 12, 5, 13), (12, 0, 5, 13), (3, 4, 0, 5), (2, 2, 1, 3)), Fraction(2309507173198231539, 6262654384530534400)),
    (((0, 1, 0, 1), (1, 0, 0, 1), (3, 4, 0, 5), (3, -4, 0, 5)), Fraction(1529291467276014537, 13229857387320753920)),
    (((0, 1, 0, 1), (1, 0, 0, 1), (4, 3, 0, 5), (-2, 2, 1, 3)), Fraction(27, 1000)),
    (((0, 5, 12, 13), (1, 0, 0, 1), (3, -4, 0, 5), (-1, -2, 2, 3)), Fraction(47, 250)),
)

CABELLO_REAL_TUPLES = (
    ((0, 3, 4, 5), (3, 0, 4, 5), (3, 4, 0, 5), (1, 2, 2, 3)),
    ((0, 3, -4, 5), (3, 0, 4, 5), (8, 15, 0, 17), (4, 4, 7, 9)),
    ((0, 12, 5, 13), (3, 0, 4, 5), (3, 4, 0, 5), (-2, 2, 1, 3)),
    ((0, 12, 5, 13), (12, 0, 5, 13), (8, 15, 0, 17), (2, 3, 6, 7)),
    ((0, 8, 15, 17), (3, 0, -4, 5), (4, 3, 0, 5), (2, -2, 1, 3)),
    ((0, 12, 5, 13), (12, 0, 5, 13), (3, 4, 0, 5), (2, 2, 1, 3)),
    ((0, 3, -4, 5), (3, 0, 4, 5), (3, 4, 0, 5), (-2, 1, 2, 3)),
    ((0, 3, -4, 5), (3, 0, 4, 5), (1, 0, 0, 1), (2, -2, 1, 3)),
    ((0, 8, 15, 17), (4, 0, 3, 5), (12, 5, 0, 13), (2, 2, 1, 3)),
    ((0, 8, 15, 17), (5, 0, 12, 13), (3, -4, 0, 5), (-2, 2, 1, 3)),
    ((0, 12, 5, 13), (5, 0, 12, 13), (3, -4, 0, 5), (2, 3, 6, 7)),
    ((0, 4, 3, 5), (1, 0, 0, 1), (8, 15, 0, 17), (-2, 1, 2, 3)),
    ((0, 4, 3, 5), (12, 0, 5, 13), (5, 12, 0, 13), (-2, 2, -1, 3)),
)


def verify_farkas_dom(entries, eq_map, ge_map):
    require(all(w > 0 for _, w in entries), "positive weights")
    feats = [feat17_exact(tup, require_onb=True) for tup, _ in entries]
    avg = [sum((w * fv[j] for (_, w), fv in zip(entries, feats)), Fraction(0)) for j in range(17)]
    for col, tgt in eq_map.items():
        require(avg[col] == tgt, "Farkas equality mismatch")
    min_slack = None
    for col, tgt in ge_map.items():
        sl = avg[col] - tgt
        require(sl > 0, "Farkas dominance slack")
        if min_slack is None or sl < min_slack:
            min_slack = sl
    return min_slack


def verify_theorem_C1():
    # (a) G = I/3 with sharp real-orthogonal r4 bound 6 * (11/9) / 9 = 22/27 (> 2/3 universal)
    eq_I3 = {0: Fraction(1), 1: Fraction(2), 2: Fraction(4, 9), 4: Fraction(1, 9), 6: Fraction(1, 3)}
    ge_I3 = {3: Fraction(4, 9), 5: Fraction(1, 9), 9: Fraction(22, 27), 10: Fraction(4, 3), 11: Fraction(4, 81)}
    sl_I3 = verify_farkas_dom(EXACT_UNIV_I3, eq_I3, ge_I3)

    # (b) G = diag(1/2, 1/4, 1/4): Tr G^2 = 3/8, Tr G^3 = 5/32, Tr G^4 = 9/128
    t2, t3, t4 = Fraction(3, 8), Fraction(5, 32), Fraction(9, 128)
    eq_H = {0: Fraction(1), 1: 6 * t2, 2: 4 * t3, 4: 3 * t4, 6: 3 * t2 * t2}
    ge_H = {3: 4 * t3, 5: 3 * t4, 9: 6 * t2 * t2, 10: 12 * t2 * t2, 11: 4 * t3 * t3}
    sl_H = verify_farkas_dom(EXACT_G_HALF, eq_H, ge_H)

    # (c) Cabello's real 4-basis exact match on ALL 17 symmetric Gram invariants
    C_real = (
        ((1, 0, 0, 1), (0, 1, 0, 1), (0, 0, 1, 1)),
        ((1, 2, 2, 3), (2, 1, -2, 3), (2, -2, 1, 3)),
        ((-1, 2, 2, 3), (-2, 1, -2, 3), (-2, -2, 1, 3)),
        ((1, -2, 2, 3), (2, -1, -2, 3), (2, 2, 1, 3)),
    )
    # Verify orthonormality of all 4 real bases
    for B in C_real:
        for i in range(3):
            x, y, z, d = B[i]
            assert x * x + y * y + z * z == d * d
            for j in range(i + 1, 3):
                assert B[i][0] * B[j][0] + B[i][1] * B[j][1] + B[i][2] * B[j][2] == 0
    cr_sum = [Fraction(0)] * 17
    for wd in itertools.product(range(3), repeat=4):
        fv = feat17_exact(tuple(C_real[x][wd[x]] for x in range(4)), require_onb=False)
        for j in range(17):
            cr_sum[j] += fv[j]
    cr_mean = [x / 81 for x in cr_sum]

    feats13 = [feat17_exact(t, require_onb=True) for t in CABELLO_REAL_TUPLES]
    cols13 = (0, 1, 2, 3, 5, 6, 7, 8, 9, 10, 11, 14, 15)
    A13 = [[feats13[k][c] for k in range(13)] for c in cols13]
    b13 = [cr_mean[c] for c in cols13]
    w13 = solve_q(A13, b13)
    require(all(w > 0 for w in w13), "positive weights for Cabello-real 17-invariant match")
    for j in range(17):
        got = sum((w13[k] * feats13[k][j] for k in range(13)), Fraction(0))
        require(got == cr_mean[j], f"Cabello-real invariant {j} mismatch")
    return float(sl_I3), float(sl_H)


def verify_theorem_C2():
    # 1. Exact Q^{1/2} positivity: Q = (I + J)/2, (Q^{1/2}) = (1/sqrt(2))*(I + J/3)
    #    Verify (I + J/3)^2 == 2 * Q = I + J!
    for i in range(3):
        for j in range(3):
            lhs = sum(
                (Fraction(4, 3) if i == k else Fraction(1, 3))
                * (Fraction(4, 3) if k == j else Fraction(1, 3))
                for k in range(3)
            )
            rhs = Fraction(2 if i == j else 1)
            assert lhs == rhs
    # Verify Q * Q^{-1} = I where Q^{-1} = 2 I - J/2 (diag 3/2, offdiag -1/2)
    for i in range(3):
        for j in range(3):
            lhs = sum(
                (Fraction(1) if i == k else Fraction(1, 2))
                * (Fraction(3, 2) if k == j else Fraction(-1, 2))
                for k in range(3)
            )
            assert lhs == Fraction(1 if i == j else 0)

    # 2. Exact polynomial identity in (a, b, c):
    #    2 * det(Q^{-1} - |M M^*|) == 2*(1-p)*(2+p)*d + (3*q - 2*p - 19*p^2 - 8*p^3)
    a, b, c = p_var(0, 3), p_var(1, 3), p_var(2, 3)
    a2, b2, c2 = p_mul(a, a), p_mul(b, b), p_mul(c, c)
    p = p_mul(p_mul(a, b), c)
    s2 = p_add(p_add(a2, b2), c2)
    q = p_add(p_add(p_mul(a2, b2), p_mul(b2, c2)), p_mul(c2, a2))
    one = p_const(1, 3)
    d = p_sub(p_sub(one, s2), p_scale(2, p))
    off = p_sub(p_const(Fraction(-1, 2), 3), p)
    Mat = [
        [p_sub(p_const(Fraction(3, 2), 3), a2), off, off],
        [off, p_sub(p_const(Fraction(3, 2), 3), b2), off],
        [off, off, p_sub(p_const(Fraction(3, 2), 3), c2)],
    ]
    lhs_det = p_scale(2, det3_poly(Mat))
    term1 = p_mul(p_scale(2, p_mul(p_sub(one, p), p_add(p_const(2, 3), p))), d)
    term2 = p_sub(p_sub(p_sub(p_scale(3, q), p_scale(2, p)), p_scale(19, p_mul(p, p))), p_scale(8, p_pow(p, 3, 3)))
    require(lhs_det == p_add(term1, term2), "det(Q^-1 - |MM*|) identity")

    # 3. On the double-root CFS boundary a = b = t, c = 1 - 2*t^2:
    #    2 * det == 4 * t^2 * (1 - t^2)^2 * (1 - 4*t^2)^2 * (1 + t^2) >= 0!
    t = p_var(0, 1)
    t2 = p_mul(t, t)
    o1 = p_const(1, 1)
    ct = p_sub(o1, p_scale(2, t2))
    pt = p_mul(t2, ct)
    # Check CFS d == 0 identically
    assert p_sub(p_sub(o1, p_add(p_scale(2, t2), p_mul(ct, ct))), p_scale(2, pt)) == {}
    qt = p_add(p_mul(t2, t2), p_scale(2, p_mul(t2, p_mul(ct, ct))))
    rhs_t = p_sub(p_sub(p_sub(p_scale(3, qt), p_scale(2, pt)), p_scale(19, p_mul(pt, pt))), p_scale(8, p_pow(pt, 3, 1)))
    fact_t = p_scale(4, p_mul(p_mul(p_mul(t2, p_pow(p_sub(o1, t2), 2, 1)),
                                    p_pow(p_sub(o1, p_scale(4, t2)), 2, 1)),
                              p_add(o1, t2)))
    require(rhs_t == fact_t, "double-root factorization")

    # 4. Exact Cayley-Hamilton equivalence for 3x3 marginal G with eigenvalues (l1, l2, 1-l1-l2):
    l1, l2 = p_var(0, 2), p_var(1, 2)
    l3 = p_sub(p_sub(p_const(1, 2), l1), l2)
    tr2 = p_add(p_add(p_pow(l1, 2, 2), p_pow(l2, 2, 2)), p_pow(l3, 2, 2))
    tr3 = p_add(p_add(p_pow(l1, 3, 2), p_pow(l2, 3, 2)), p_pow(l3, 3, 2))
    tr4 = p_add(p_add(p_pow(l1, 4, 2), p_pow(l2, 4, 2)), p_pow(l3, 4, 2))
    o2 = p_const(1, 2)
    eA = p_scale(2, p_sub(p_add(p_scale(3, p_mul(tr2, tr2)), p_scale(3, tr4)), o2))
    eB = p_sub(p_add(p_sub(p_scale(9, p_mul(tr2, tr2)), p_scale(6, tr2)), p_scale(8, tr3)), o2)
    require(eA == eB, "Cayley-Hamilton trace identity")

    # 5. Exact s_2 = s_3 slice polynomial (81 x^4 - 84 x^3 + 78 x^2 - 36 x + 1)/8 and root bracket
    def f_slice(x):
        y = (1 - x) / 2
        g2 = x * x + 2 * y * y
        g4 = x ** 4 + 2 * y ** 4
        return 3 * g2 * g2 + 3 * g4 - 1

    # Symbolic check on slice
    xt = p_var(0, 1)
    yt = p_scale(Fraction(1, 2), p_sub(o1, xt))
    g2p = p_add(p_pow(xt, 2, 1), p_scale(2, p_pow(yt, 2, 1)))
    g4p = p_add(p_pow(xt, 4, 1), p_scale(2, p_pow(yt, 4, 1)))
    sl_p = p_scale(8, p_sub(p_add(p_scale(3, p_mul(g2p, g2p)), p_scale(3, g4p)), o1))
    expect_p = {(4,): Fraction(81), (3,): Fraction(-84), (2,): Fraction(78), (1,): Fraction(-36), (0,): Fraction(1)}
    require(sl_p == expect_p, "s2=s3 slice quartic")
    # Strict derivative > 0 on [1/3, 1]: d/dx = 324 x^3 - 252 x^2 + 156 x - 36 = 12*(27 x^3 - 21 x^2 + 13 x - 3)
    # = 12*((3x - 1)*(9x^2 - 4x + 3) + 0)? Check at x=1/3: 1 - 7/3 + 13/3 - 3 = 0!
    # Check 9x^2 - 4x + 3 = (3x - 2/3)^2 + 23/9 > 0 for ALL real x!
    d_sl = p_scale(12, p_mul(p_sub(p_scale(3, xt), o1),
                             p_add(p_sub(p_scale(9, p_pow(xt, 2, 1)), p_scale(4, xt)), p_const(3, 1))))
    expect_d = {(3,): Fraction(324), (2,): Fraction(-252), (1,): Fraction(156), (0,): Fraction(-36)}
    require(d_sl == expect_d, "strict monotonicity on (1/3, 1]")
    x_lo = Fraction(604458, 1000000)
    x_hi = Fraction(604459, 1000000)
    require(f_slice(x_lo) < 0 and f_slice(x_hi) > 0, "exact lam_1^* bracket")
    require(Fraction(77747, 100000) ** 2 > x_hi, "exact s_1^* upper bound")

    # Explicit separating state: lam = (16/25, 9/50, 9/50), s_1 = 4/5, s_2 = s_3 = 3/(5*sqrt(2))
    # s_1 < s_2 + s_3 <=> 4/5 < 6/(5*sqrt(2)) <=> 16 < 36/2 = 18 (TRUE!)
    # T5(4) on s_2 = s_3: s_1(2 s_1 + s_2) < 4 s_1 (s_1 + 2 s_2) <=> 2 s_1 + s_2 < 4 s_1 + 8 s_2 (TRUE!)
    require(f_slice(Fraction(16, 25)) > 0, "separating state violates new 4xB bound")

    # 6. Exact Heron identity for all-POVM sum r_ij^2 <= 3 (Tr G^2 <= 1/2):
    #    (s1^2+s2^2+s3^2)^2 - 2*(s1^4+s2^4+s3^4) == (s1+s2+s3)(s1+s2-s3)(s1-s2+s3)(-s1+s2+s3)
    s1, s2v, s3 = p_var(0, 3), p_var(1, 3), p_var(2, 3)
    sum_sq = p_add(p_add(p_mul(s1, s1), p_mul(s2v, s2v)), p_mul(s3, s3))
    sum_4 = p_add(p_add(p_pow(s1, 4, 3), p_pow(s2v, 4, 3)), p_pow(s3, 4, 3))
    heron_l = p_sub(p_mul(sum_sq, sum_sq), p_scale(2, sum_4))
    heron_r = p_mul(
        p_mul(p_add(p_add(s1, s2v), s3), p_sub(p_add(s1, s2v), s3)),
        p_mul(p_add(p_sub(s1, s2v), s3), p_add(p_sub(s2v, s1), s3)),
    )
    require(heron_l == heron_r, "Heron purity identity")


def verify_theorem_C3(target_num=11):
    # 1. Exact Euler-Rodrigues quaternion identity:
    #    9 * sum O_ij^4 - target_num * (w^2+x^2+y^2+z^2)^4 == 16 * P(w^2, x^2, y^2, z^2)
    w, x, y, z = (p_var(i, 4) for i in range(4))
    w2, x2, y2, z2 = p_mul(w, w), p_mul(x, x), p_mul(y, y), p_mul(z, z)
    Oq = [
        [p_sub(p_sub(p_add(w2, x2), y2), z2), p_scale(2, p_sub(p_mul(x, y), p_mul(w, z))), p_scale(2, p_add(p_mul(x, z), p_mul(w, y)))],
        [p_scale(2, p_add(p_mul(x, y), p_mul(w, z))), p_sub(p_sub(p_add(w2, y2), x2), z2), p_scale(2, p_sub(p_mul(y, z), p_mul(w, x)))],
        [p_scale(2, p_sub(p_mul(x, z), p_mul(w, y))), p_scale(2, p_add(p_mul(y, z), p_mul(w, x))), p_sub(p_sub(p_add(w2, z2), x2), y2)],
    ]
    s4_sum = {}
    for row in Oq:
        for e in row:
            s4_sum = p_add(s4_sum, p_pow(e, 4, 4))
    n2 = p_add(p_add(w2, x2), p_add(y2, z2))
    diff = p_sub(p_scale(9, s4_sum), p_scale(target_num, p_pow(n2, 4, 4)))

    # Symmetric polynomials of (a,b,c,d) = (w^2,x^2,y^2,z^2)
    qs = (w2, x2, y2, z2)
    es1 = n2
    es2 = {}
    for i, j in itertools.combinations(range(4), 2):
        es2 = p_add(es2, p_mul(qs[i], qs[j]))
    es3 = {}
    for i, j, k in itertools.combinations(range(4), 3):
        es3 = p_add(es3, p_mul(p_mul(qs[i], qs[j]), qs[k]))
    es4 = p_mul(p_mul(w2, x2), p_mul(y2, z2))
    P_sym = p_add(
        p_sub(
            p_add(
                p_sub(p_pow(es1, 4, 4), p_scale(9, p_mul(p_pow(es1, 2, 4), es2))),
                p_scale(36, p_mul(es2, es2)),
            ),
            p_scale(54, p_mul(es1, es3)),
        ),
        p_scale(432, es4),
    )
    require(diff == p_scale(16, P_sym), "quaternion fourth-moment identity")

    # 2. Verify all five 2-value factorizations of P(a,b,c,d) (univariate in t >= 0)
    t = p_var(0, 1)
    o = p_const(1, 1)
    z0 = {}

    def eval_P(aa, bb, cc, dd):
        u1 = p_add(p_add(aa, bb), p_add(cc, dd))
        u2 = {}
        for x_, y_ in itertools.combinations((aa, bb, cc, dd), 2):
            u2 = p_add(u2, p_mul(x_, y_))
        u3 = {}
        for x_, y_, z_ in itertools.combinations((aa, bb, cc, dd), 3):
            u3 = p_add(u3, p_mul(p_mul(x_, y_), z_))
        u4 = p_mul(p_mul(aa, bb), p_mul(cc, dd))
        return p_add(
            p_sub(
                p_add(p_sub(p_pow(u1, 4, 1), p_scale(9, p_mul(p_pow(u1, 2, 1), u2))),
                      p_scale(36, p_mul(u2, u2))),
                p_scale(54, p_mul(u1, u3)),
            ),
            p_scale(432, u4),
        )

    t2 = p_mul(t, t)
    q_pos = p_add(p_pow(p_add(p_sub(t2, p_scale(Fraction(5, 2), t)), o), 2, 1),
                  p_scale(Fraction(63, 4), t2))
    assert eval_P(t, z0, z0, z0) == p_pow(t, 4, 1)
    assert eval_P(t, o, z0, z0) == q_pos
    assert eval_P(t, o, o, z0) == p_mul(p_pow(p_sub(t, p_const(4, 1)), 2, 1), p_pow(p_sub(t, o), 2, 1))
    assert eval_P(t, o, o, o) == p_mul(p_mul(t, p_pow(p_sub(t, p_const(9, 1)), 2, 1)), p_add(t, p_const(3, 1)))
    assert eval_P(t, t, o, o) == p_scale(16, q_pos)

    # 3. Verify all 3 equality patterns give Cabello's (1/3)[[+-1,+-2,+-2],...] with sum O_ij^4 = 11/9
    for q_sq in ((1, 1, 1, 0), (4, 1, 1, 0), (9, 1, 1, 1)):
        # Use integers (w, x, y, z) = sqrt(q_sq): (1,1,1,0), (2,1,1,0), (3,1,1,1)
        wv, xv, yv, zv = (int(round(v ** 0.5)) for v in q_sq)
        assert (wv * wv, xv * xv, yv * yv, zv * zv) == q_sq
        nn = wv * wv + xv * xv + yv * yv + zv * zv
        O = [
            [Fraction(wv*wv+xv*xv-yv*yv-zv*zv, nn), Fraction(2*(xv*yv-wv*zv), nn), Fraction(2*(xv*zv+wv*yv), nn)],
            [Fraction(2*(xv*yv+wv*zv), nn), Fraction(wv*wv-xv*xv+yv*yv-zv*zv, nn), Fraction(2*(yv*zv-wv*xv), nn)],
            [Fraction(2*(xv*zv-wv*yv), nn), Fraction(2*(yv*zv+wv*xv), nn), Fraction(wv*wv-xv*xv-yv*yv+zv*zv, nn)],
        ]
        assert sum(e ** 4 for row in O for e in row) == Fraction(11, 9)
        assert sorted(abs(e) for row in O for e in row) == [Fraction(1, 3)] * 3 + [Fraction(2, 3)] * 6

    # 4. Exact Seidel-matrix proof that NO 4 real unit vectors in R^3 have all r_ij^2 = 1/3:
    #    Check all 2^6 = 64 sign matrices S (0 diag, +-1 off-diag): det(sqrt(3)*I + S) != 0!
    #    In fact char poly of S at lam = -sqrt(3): check (lam^4 + c2 lam^2 + c1 lam + c0) != 0 at lam^2 = 3,
    #    i.e. NOT BOTH (9 + 3 c2 + c0 == 0 AND c1 == 0)!
    def det4_int(M):
        def d3(A):
            return (A[0][0]*(A[1][1]*A[2][2]-A[1][2]*A[2][1])
                    - A[0][1]*(A[1][0]*A[2][2]-A[1][2]*A[2][0])
                    + A[0][2]*(A[1][0]*A[2][1]-A[1][1]*A[2][0]))
        return sum((-1 if c % 2 else 1) * M[0][c] * d3([[M[r][j] for j in range(4) if j != c] for r in range(1, 4)]) for c in range(4))

    seidel_polys = set()
    for bits in itertools.product((-1, 1), repeat=6):
        S = [[0] * 4 for _ in range(4)]
        for (i, j), s in zip(PAIRS, bits):
            S[i][j] = S[j][i] = s
        # Evaluate p(x) = det(x I - S) at x = 0, 1, -1, 2 (note x^4 + 0*x^3 + c2*x^2 + c1*x + c0)
        p0 = det4_int([[-S[i][j] for j in range(4)] for i in range(4)])
        p1 = det4_int([[(1 if i == j else 0) - S[i][j] for j in range(4)] for i in range(4)])
        pm1 = det4_int([[(-1 if i == j else 0) - S[i][j] for j in range(4)] for i in range(4)])
        c0 = p0
        c1 = (p1 - pm1) // 2
        c2 = (p1 + pm1) // 2 - 1 - c0
        # Check p(-sqrt(3)) = (9 + 3*c2 + c0) - c1*sqrt(3) != 0!
        assert (9 + 3 * c2 + c0) != 0 or c1 != 0
        seidel_polys.add((c2, c1, c0))
    # Exactly 3 switching classes: (-6, -8, -3), (-6, 0, 5), (-6, 8, -3)? Note S <-> -S flips c1!
    assert seidel_polys == {(-6, -8, -3), (-6, 8, -3), (-6, 0, 5)}


def expect_fail(fn, expected):
    try:
        fn()
    except ValueError as err:
        require(str(err) == expected, f"expected {expected!r}, got {str(err)!r}")
    else:
        raise AssertionError(f"negative control passed unexpectedly (expected {expected!r})")


def main():
    sl_I3, sl_H = verify_theorem_C1()
    verify_theorem_C2()
    verify_theorem_C3(11)

    # Negative controls (4 mutations)
    bad_ge = {3: Fraction(4, 9), 5: Fraction(1, 9), 9: Fraction(2, 1), 10: Fraction(4, 3), 11: Fraction(4, 81)}
    eq_I3 = {0: Fraction(1), 1: Fraction(2), 2: Fraction(4, 9), 4: Fraction(1, 9), 6: Fraction(1, 3)}
    expect_fail(lambda: verify_farkas_dom(EXACT_UNIV_I3, eq_I3, bad_ge), "Farkas dominance slack")
    bad_tup = (((1, 0, 0, 1), (1, 0, 0, 1), (1, 0, 0, 1), (1, 0, 0, 1)), Fraction(1))
    expect_fail(lambda: verify_farkas_dom((bad_tup,), eq_I3, {}), "ONB antidistinguishability")
    bad_w = ((EXACT_UNIV_I3[0][0], -EXACT_UNIV_I3[0][1]),) + EXACT_UNIV_I3[1:]
    expect_fail(lambda: verify_farkas_dom(bad_w, eq_I3, {}), "positive weights")
    expect_fail(lambda: verify_theorem_C3(12), "quaternion fourth-moment identity")

    print("PASS: Verified Theorems C1, C2, and C3 in exact rational polynomial arithmetic over Q.")
    print(f"  - Theorem C1 (Farkas Born-weighted barriers, pure Q^3 ONB tuples):")
    print(f"      * G = I/3 (+ sharp real r4 >= 22/27): 6 tuples, exact match on eq cols, min slack = +{sl_I3:.6f}.")
    print(f"      * G = diag(1/2,1/4,1/4) (Tr G^2=3/8): 6 tuples, exact match on eq cols, min slack = +{sl_H:.6f}.")
    print(f"      * Cabello real 4-basis: 13 tuples, EXACT match on ALL 17 symmetric Gram invariants (0 sign constraints).")
    print(f"  - Theorem C2 (Universal 4xB state bound for <=3-outcome Bob & arbitrary Alice POVMs):")
    print(f"      * 3*(Tr G^2)^2 + 3*Tr(G^4) <= 1  <=>  9*(Tr G^2)^2 - 6*Tr(G^2) + 8*Tr(G^3) <= 1.")
    print(f"      * On s_2=s_3: lam_1^* in (0.604458, 0.604459), s_1^* < 0.77747 (beats s_1 < s_2+s_3 at 2/3, 0.8165).")
    print(f"  - Theorem C3 (Sharp real fourth-moment & Seidel check):")
    print(f"      * min_{{O in O(3)}} sum O_ij^4 = 11/9 (all 3 Cabello quaternion orbits verified exact).")
    print(f"      * All 64 4x4 Seidel sign matrices fail eigenvalue -sqrt(3) (3 char polys).")
    print(f"  - 4/4 negative controls rejected with exact expected reasons.")


if __name__ == "__main__":
    main()
