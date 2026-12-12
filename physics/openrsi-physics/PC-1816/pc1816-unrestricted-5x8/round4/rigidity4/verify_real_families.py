#!/usr/bin/env python3
"""Exact standalone verifier proving W = empty globally over ALL O in O(3)
(all shared two-qutrit states, pure or mixed including rank-deficient marginals,
and all finite complex opposing POVMs) for THREE continuous 3-dimensional real
four-basis families (pure standard-library Python 3.9+, assertions enabled,
ZERO floating-point, ZERO trigonometry, ZERO square-root approximations!):

  (R1) {I, O, D_1 O, D_2 O}      for ALL O in O(3)
       (covers all 4 subsets containing I of every Cabello-type continuous
        real 5-basis sign-copy family {I, O, D_1 O, D_2 O, D_3 O} via S_3)
  (R2) {O, D_1 O, D_2 O, D_3 O}  for ALL O in O(3)
       (covers the unique 4-basis subset omitting I)
  (R3) {I, O, O^2, O^3}          for ALL O in O(3)
       (all cyclic real 4-basis quadruples, including 4-of-5 dodecahedron cubes)

where D_1 = diag(-1, 1, 1), D_2 = diag(1, -1, 1), D_3 = diag(1, 1, -1).

Why real duals exclude ALL complex states & ALL complex Bob POVMs:
  If G = sum_x S_x with G >= 0 (Tr G = 1) and S_x in PSD_C(a_x^perp) for real
  vectors a_x in R^3, then for any real symmetric matrix H with u^T H u >= 0
  on all real u in a_x^perp, H is also PSD on complex z = u + i v in a_x^perp
  (since z^* H z = u^T H u + v^T H v >= 0), so Tr(H G) >= 0. Summing over a
  word list with M = -sum H_w > 0 (real symmetric Sylvester PD => complex PD)
  gives 0 < Tr(M G) <= 0, contradiction!

Why the quaternion charts exhaust ALL O in O(3):
  - If det(O) = -1, replace O by -O in SO(3) (identical ray sets).
  - Every O in SO(3) is O(q) for some nonzero quaternion q = (w, x, y, z) in R^4.
  - For (R1), (R2): right-multiplying q by {1, i, j, k} puts the largest |coord|
    into w while right-multiplying O(q) (and each D_m O(q)) by diag(1,-1,-1),
    diag(-1,1,-1), or diag(-1,-1,1), leaving all 4 bases identical as ray sets.
    Rescaling gives w = 1, (x,y,z) in [-1,1]^3. Conjugating O by D_1, D_2, D_3
    flips any two signs of (x,y,z), forcing x >= 0, y >= 0; conjugating by
    S_01 = [[0,1,0],[1,0,0],[0,0,-1]] in SO(3) (swapping e_0 <-> e_1, hence
    D_1 <-> D_2 and fixing I, D_3) sends (x,y,z) -> (y,x,-z), forcing z >= 0.
    Thus [0,1]^3 covers ALL O in O(3) for (R1).
  - For (R2) = {O, D_1 O, D_2 O, D_3 O}: odd conjugations S O S^T flip the sign
    of xyz, so we use the full two-sided signed-permutation symmetry O -> S O T
    (S, T in SO(3) signed permutations): S (D_m O) T = (S D_m S^T)(S O T), which
    applies the global orthogonal operator S on the left, permutes {I,D_1,D_2,D_3}
    (normalized by all signed permutations), and permutes/sign-flips the 3 columns
    of every basis via T (leaving all 4 ray sets unchanged). Starting from
    w = 1, (x,y,z) in [0,1]^3:
      (i) Even (cyclic) conjugation by C_1 = [[0,1,0],[0,0,1],[1,0,0]] in SO(3)
          sends (x,y,z) -> (y,z,x), yielding either 0 <= x <= y <= z <= 1 (done)
          or the descending ordering 1 >= x >= y >= z >= 0.
     (ii) From 1 >= x >= y >= z >= 0, right-multiplying q by p_A = (1,0,-1,0)
          (O(p_A)/2 in SO(3) signed perm) or p_C = (1,-1,-1,1) (O(p_C)/4 in SO(3)
          signed perm) and conjugating by S in SO(3) (so T = O(p) S^T) gives:
          * Case (A), x+y+z <= 1: p_A + S_A = [[0,0,-1],[1,0,0],[0,-1,0]]
            (T_A = [[1,0,0],[0,0,-1],[0,1,0]]) -> q' = (1+y, x-z, x+z, 1-y),
            with 0 <= x-z <= x+z <= 1-y <= 1+y (diffs 2z, 1-x-y-z, 2y >= 0).
          * Case (C), x+y+z >= 1: p_C + S_C = [[1,0,0],[0,0,1],[0,-1,0]]
            (T_C = [[0,-1,0],[1,0,0],[0,0,1]]) ->
            q' = (1+x+y-z, x+y+z-1, 1-x+y+z, 1+x-y+z), with
            0 <= x+y+z-1 <= 1-x+y+z <= 1+x-y+z <= 1+x+y-z
            (diffs 2(1-x), 2(x-y), 2(y-z) >= 0; w' = 1+x+y-z >= 1 > 0).
          (Note: on the sub-case x+y-z >= 1, Case (B) using p_A +
           S_B = [[0,-1,0],[0,0,-1],[1,0,0]] (T_B = [[0,1,0],[-1,0,0],[0,0,1]])
           -> q' = (1+y, 1-y, x-z, x+z) also works and is verified below.)
    Rescaling q' by 1/w' puts every O in O(3) into w = 1, 0 <= x <= y <= z <= 1.
  - For (R3): replacing O by O^T = O^{-1} yields O^{-3} {O^3, O^2, O, I}
    (equivalent via simultaneous orthogonal O^3 and reversing order), flipping
    (x,y,z) -> (-x,-y,-z); conjugating by the 24 signed permutations in SO(3)
    preserves I as a ray set and applies any chiral signed permutation to (x,y,z).
    Together with q ~ -q (w >= 0), WLOG w >= 0 and 0 <= x <= y <= z. Normalizing
    max(w, z) = 1 yields Chart w1 (w=1, 0<=x<=y<=z<=1) and Chart z1 (z=1, 0<=w<=1, 0<=x<=y<=1).

Run:
  python3 -B verify_real_families.py [cert_real_families.json.gz]
"""
from fractions import Fraction
import gzip
import json
import math
import os
import sys
import time

if not __debug__:
    raise RuntimeError("Run verify_real_families.py with assertions enabled (no -O).")

SCALE = 10**10
SCALE4 = SCALE**4


def require(cond, msg):
    if not cond:
        raise ValueError(msg)


def quat_O_int(w, x, y, z):
    """Return integer Euler-Rodrigues matrix O_int and denominator n2 = w^2+x^2+y^2+z^2."""
    w2, x2, y2, z2 = w * w, x * x, y * y, z * z
    n2 = w2 + x2 + y2 + z2
    M = (
        (w2 + x2 - y2 - z2, 2 * (x * y - w * z), 2 * (x * z + w * y)),
        (2 * (x * y + w * z), w2 - x2 + y2 - z2, 2 * (y * z - w * x)),
        (2 * (x * z - w * y), 2 * (y * z + w * x), w2 - x2 - y2 + z2),
    )
    return M, n2


def mm3_int(A, B):
    return tuple(
        tuple(A[i][0] * B[0][j] + A[i][1] * B[1][j] + A[i][2] * B[2][j] for j in (0, 1, 2))
        for i in (0, 1, 2)
    )


def col_of(M, j):
    return (M[0][j], M[1][j], M[2][j])


def diag_mul(d, M):
    return tuple(tuple(d[i] * M[i][j] for j in (0, 1, 2)) for i in (0, 1, 2))


def verify_quaternion_identities():
    """Verify Euler-Rodrigues orthogonality and exact polynomial identities in Z[w,x,y,z].

    Every entry of O(q) has univariate degree <= 2 in each of (w,x,y,z), so
    O(q)^T O(q) - n2^2 I has univariate degree <= 4. Agreement on all 5^4 = 625
    tuples {-2,-1,0,1,2}^4 (for orthogonality) and all 3^4 = 81 tuples {0,1,2}^4
    (for degree-<=2 symmetry identities) proves exact identity in Z[w,x,y,z].
    """
    def tr3(A):
        return tuple(tuple(A[j][i] for j in (0, 1, 2)) for i in (0, 1, 2))

    def det3(A):
        return (
            A[0][0] * (A[1][1] * A[2][2] - A[1][2] * A[2][1])
            - A[0][1] * (A[1][0] * A[2][2] - A[1][2] * A[2][0])
            + A[0][2] * (A[1][0] * A[2][1] - A[1][1] * A[2][0])
        )

    def qmul(a, b):
        w1, x1, y1, z1 = a
        w2, x2, y2, z2 = b
        return (
            w1 * w2 - x1 * x2 - y1 * y2 - z1 * z2,
            w1 * x2 + x1 * w2 + y1 * z2 - z1 * y2,
            w1 * y2 - x1 * z2 + y1 * w2 + z1 * x2,
            w1 * z2 + x1 * y2 - y1 * x2 + z1 * w2,
        )

    def mv3(A, v):
        return tuple(A[i][0] * v[0] + A[i][1] * v[1] + A[i][2] * v[2] for i in (0, 1, 2))

    def assert_signed_perm_so3(A, scale=1):
        for row in A:
            assert sorted(abs(v) for v in row) == [0, 0, scale]
        for j in (0, 1, 2):
            assert sorted(abs(A[i][j]) for i in (0, 1, 2)) == [0, 0, scale]
        assert det3(A) == scale ** 3
        s2 = scale * scale
        assert mm3_int(tr3(A), A) == tuple(
            tuple(s2 if i == j else 0 for j in (0, 1, 2)) for i in (0, 1, 2)
        )

    D0 = ((1, 0, 0), (0, 1, 0), (0, 0, 1))
    D1 = ((-1, 0, 0), (0, 1, 0), (0, 0, 1))
    D2 = ((1, 0, 0), (0, -1, 0), (0, 0, 1))
    D3 = ((1, 0, 0), (0, 1, 0), (0, 0, -1))
    D_set = {D0, D1, D2, D3}

    S01 = ((0, 1, 0), (1, 0, 0), (0, 0, -1))
    S02 = ((0, 0, 1), (0, -1, 0), (1, 0, 0))
    S12 = ((-1, 0, 0), (0, 0, 1), (0, 1, 0))
    C1 = ((0, 1, 0), (0, 0, 1), (1, 0, 0))
    SA = ((0, 0, -1), (1, 0, 0), (0, -1, 0))
    SB = ((0, -1, 0), (0, 0, -1), (1, 0, 0))
    SC = ((1, 0, 0), (0, 0, 1), (0, -1, 0))
    pA = (1, 0, -1, 0)
    pC = (1, -1, -1, 1)
    OA, nA = quat_O_int(*pA)
    OC, nC = quat_O_int(*pC)
    assert nA == 2 and nC == 4
    assert_signed_perm_so3(OA, nA)
    assert_signed_perm_so3(OC, nC)
    TA = mm3_int(OA, tr3(SA))
    TB = mm3_int(OA, tr3(SB))
    TC = mm3_int(OC, tr3(SC))
    assert_signed_perm_so3(TA, nA)
    assert_signed_perm_so3(TB, nA)
    assert_signed_perm_so3(TC, nC)
    assert tuple(tuple(v // nA for v in r) for r in TA) == ((1, 0, 0), (0, 0, -1), (0, 1, 0))
    assert tuple(tuple(v // nA for v in r) for r in TB) == ((0, 1, 0), (-1, 0, 0), (0, 0, 1))
    assert tuple(tuple(v // nC for v in r) for r in TC) == ((0, -1, 0), (1, 0, 0), (0, 0, 1))

    for Sm in (S01, S02, S12, C1, SA, SB, SC):
        assert_signed_perm_so3(Sm, 1)
        assert {mm3_int(mm3_int(Sm, Dm), tr3(Sm)) for Dm in D_set} == D_set
    # For R1: S01 preserves I and D3, and swaps D1 <-> D2.
    assert mm3_int(mm3_int(S01, D1), tr3(S01)) == D2
    assert mm3_int(mm3_int(S01, D2), tr3(S01)) == D1

    # Orthogonality O(q)^T O(q) == n2^2 I has univariate degree <= 4; check 5^4 = 625 points.
    g5 = (-2, -1, 0, 1, 2)
    for w in g5:
        for x in g5:
            for y in g5:
                for z in g5:
                    O, n2 = quat_O_int(w, x, y, z)
                    prod = mm3_int(tr3(O), O)
                    assert prod == tuple(
                        tuple(n2 * n2 if i == j else 0 for j in (0, 1, 2)) for i in (0, 1, 2)
                    )

    # All symmetry identities below have univariate degree <= 2; check 3^4 = 81 points.
    grid = (0, 1, 2)
    for w in grid:
        for x in grid:
            for y in grid:
                for z in grid:
                    O, n2 = quat_O_int(w, x, y, z)
                    Ot = tr3(O)
                    # Right mult by i, j, k => column sign flips
                    for q2, sg in (
                        ((-x, w, z, -y), (1, -1, -1)),
                        ((-y, -z, w, x), (-1, 1, -1)),
                        ((-z, y, -x, w), (-1, -1, 1)),
                    ):
                        O2, n2b = quat_O_int(*q2)
                        assert n2b == n2
                        assert O2 == tuple(
                            tuple(O[i][j] * sg[j] for j in (0, 1, 2)) for i in (0, 1, 2)
                        )
                    # Conjugations by D1, D2, D3
                    for q2, sg in (
                        ((w, x, -y, -z), (-1, 1, 1)),
                        ((w, -x, y, -z), (1, -1, 1)),
                        ((w, -x, -y, z), (1, 1, -1)),
                    ):
                        O2, _ = quat_O_int(*q2)
                        assert O2 == tuple(
                            tuple(sg[i] * O[i][j] * sg[j] for j in (0, 1, 2)) for i in (0, 1, 2)
                        )
                    # Conjugations by S01, S02, S12 and cyclic C1
                    for q2, Sm in (
                        ((w, y, x, -z), S01),
                        ((w, z, -y, x), S02),
                        ((w, -x, z, y), S12),
                        ((w, y, z, x), C1),
                    ):
                        O2, _ = quat_O_int(*q2)
                        assert O2 == mm3_int(mm3_int(Sm, O), tr3(Sm))
                    # R2 two-sided signed-perm reductions (Cases A, B, C)
                    rA = qmul((w, x, y, z), pA)
                    rC = qmul((w, x, y, z), pC)
                    for q2, raw, Sm, Tm, sc in (
                        ((w + y, x - z, x + z, w - y), rA, SA, TA, nA),
                        ((w + y, w - y, x - z, x + z), rA, SB, TB, nA),
                        ((w + x + y - z, x + y + z - w, w - x + y + z, w + x - y + z), rC, SC, TC, nC),
                    ):
                        assert q2 == (raw[0],) + mv3(Sm, raw[1:])
                        O2, n2b = quat_O_int(*q2)
                        assert n2b == sc * n2
                        assert O2 == mm3_int(mm3_int(Sm, O), Tm)
                    # Inverse O^T == O(w, -x, -y, -z)
                    Oinv, _ = quat_O_int(w, -x, -y, -z)
                    assert Oinv == Ot


def psd_on_real_perp_int(a0, a1, a2, a01, a02, a12, vx, vy, vz):
    """Exact pure-int check that real symmetric A is PSD on v^perp (v != 0 in Z^3)."""
    if vx != 0:
        # u0 = (-vy, vx, 0), u1 = (-vz, 0, vx)
        u0x, u0y, u0z = -vy, vx, 0
        u1x, u1y, u1z = -vz, 0, vx
    elif vy != 0:
        u0x, u0y, u0z = vy, 0, 0
        u1x, u1y, u1z = 0, -vz, vy
    else:
        assert vz != 0
        return a0 >= 0 and a1 >= 0 and a0 * a1 >= a01 * a01

    au0x = a0 * u0x + a01 * u0y + a02 * u0z
    au0y = a01 * u0x + a1 * u0y + a12 * u0z
    au0z = a02 * u0x + a12 * u0y + a2 * u0z
    p = u0x * au0x + u0y * au0y + u0z * au0z
    if p < 0:
        return False
    au1x = a0 * u1x + a01 * u1y + a02 * u1z
    au1y = a01 * u1x + a1 * u1y + a12 * u1z
    au1z = a02 * u1x + a12 * u1y + a2 * u1z
    q = u1x * au1x + u1y * au1y + u1z * au1z
    if q < 0:
        return False
    r = u0x * au1x + u0y * au1y + u0z * au1z
    return p * q >= r * r


def strictly_pd_real_int(m0, m1, m2, m01, m02, m12):
    if m0 <= 0:
        return False
    p2 = m0 * m1 - m01 * m01
    if p2 <= 0:
        return False
    det = (m0 * m1 * m2 + 2 * m01 * m02 * m12
           - m0 * m12 * m12 - m1 * m02 * m02 - m2 * m01 * m01)
    return det > 0


def isqrt_ceil(n):
    if n <= 0:
        return 0
    return math.isqrt(n - 1) + 1


def verify_box_dual(fam, chart, p0, p1, p2, d0, d1, d2, items):
    require(isinstance(items, list) and len(items) >= 1, "empty dual list")
    # Clear common power of 2 for exact integer q_0, q_min, hw!
    dm = max(d0, d1, d2) + 1
    S = 1 << dm
    m0_i = (2 * p0 + 1) << (dm - d0 - 1)
    m1_i = (2 * p1 + 1) << (dm - d1 - 1)
    m2_i = (2 * p2 + 1) << (dm - d2 - 1)
    l0_i = p0 << (dm - d0)
    l1_i = p1 << (dm - d1)
    l2_i = p2 << (dm - d2)
    h0_i = 1 << (dm - d0 - 1)
    h1_i = 1 << (dm - d1 - 1)
    h2_i = 1 << (dm - d2 - 1)

    if chart == "w1":
        qw, qx, qy, qz = S, m0_i, m1_i, m2_i
        nmin2 = S * S + l0_i * l0_i + l1_i * l1_i + l2_i * l2_i
    elif chart == "z1":
        qw, qx, qy, qz = m0_i, m1_i, m2_i, S
        nmin2 = l0_i * l0_i + l1_i * l1_i + l2_i * l2_i + S * S
    else:
        raise ValueError("unknown chart")

    n02 = qw * qw + qx * qx + qy * qy + qz * qz
    hw2 = h0_i * h0_i + h1_i * h1_i + h2_i * h2_i

    # Exact integer eps_i >= SCALE * 2 * ||hw|| / sqrt(||qmin|| * ||q0||)
    # Equivalently eps_i^4 * (nmin2 * n02) >= 16 * hw2^2 * SCALE^4!
    num4 = 16 * hw2 * hw2 * SCALE4
    den4 = nmin2 * n02
    eps2_ceil = isqrt_ceil((num4 + den4 - 1) // den4)
    eps_i = isqrt_ceil(eps2_ceil)
    assert eps_i ** 4 * den4 >= num4

    # Exact integer bases (unnormalized columns — scaling a column leaves v^perp unchanged!)
    O_int, _ = quat_O_int(qw, qx, qy, qz)
    I3 = ((1, 0, 0), (0, 1, 0), (0, 0, 1))
    if fam == "R1":
        Bs = (I3, O_int, diag_mul((-1, 1, 1), O_int), diag_mul((1, -1, 1), O_int))
        mults = (0, 1, 1, 1)
    elif fam == "R2":
        Bs = (O_int, diag_mul((-1, 1, 1), O_int), diag_mul((1, -1, 1), O_int), diag_mul((1, 1, -1), O_int))
        mults = (1, 1, 1, 1)
    elif fam == "R3":
        O2 = mm3_int(O_int, O_int)
        O3 = mm3_int(O2, O_int)
        Bs = (I3, O_int, O2, O3)
        mults = (0, 1, 2, 3)
    else:
        raise ValueError(f"unknown family {fam!r}")

    cols = tuple(tuple(col_of(B, a) for a in (0, 1, 2)) for B in Bs)
    eps_i2 = eps_i * eps_i

    s0 = s1 = s2 = s01 = s02 = s12 = 0
    for rec in items:
        require(isinstance(rec, list) and len(rec) == 7 and all(type(x) is int for x in rec),
                "malformed dual record")
        wi, h0, h1, h2, h01, h02, h12 = rec
        require(0 <= wi < 81, "word index out of range")
        w0 = wi // 27
        w1 = (wi // 9) % 3
        w2 = (wi // 3) % 3
        w3 = wi % 3

        # 3 * ||H - (tr H / 3) I||_F^2 = 2*(h0^2+h1^2+h2^2 - h0*h1 - h0*h2 - h1*h2) + 6*(h01^2+h02^2+h12^2)
        h0_sq_x3 = (2 * (h0 * h0 + h1 * h1 + h2 * h2 - h0 * h1 - h0 * h2 - h1 * h2)
                    + 6 * (h01 * h01 + h02 * h02 + h12 * h12))
        # Base shift for mult=1: req1 >= 2 * eps_O * ||H_0||_F * SCALE
        # req1^2 * 3 >= 4 * eps_i^2 * h0_sq_x3
        req1 = isqrt_ceil((4 * eps_i2 * h0_sq_x3 + 2) // 3)
        assert 3 * req1 * req1 >= 4 * eps_i2 * h0_sq_x3

        h0s, h1s, h2s = h0 * SCALE, h1 * SCALE, h2 * SCALE
        h01s, h02s, h12s = h01 * SCALE, h02 * SCALE, h12 * SCALE
        for x, wx in ((0, w0), (1, w1), (2, w2), (3, w3)):
            mx = mults[x]
            vx, vy, vz = cols[x][wx]
            if mx == 0:
                require(psd_on_real_perp_int(h0, h1, h2, h01, h02, h12, vx, vy, vz),
                        "fixed plane PSD")
            else:
                sh = mx * req1
                require(psd_on_real_perp_int(h0s - sh, h1s - sh, h2s - sh, h01s, h02s, h12s, vx, vy, vz),
                        "robust plane PSD")

        s0 -= h0; s1 -= h1; s2 -= h2
        s01 -= h01; s02 -= h02; s12 -= h12

    require(strictly_pd_real_int(s0, s1, s2, s01, s02, s12), "Sylvester PD")


def verify_sym_skip(fam, chart, p0, p1, p2, d0, d1, d2):
    """Verify closed box is strictly outside the sorted canonical simplex."""
    lo0, hi0 = Fraction(p0, 1 << d0), Fraction(p0 + 1, 1 << d0)
    lo1, hi1 = Fraction(p1, 1 << d1), Fraction(p1 + 1, 1 << d1)
    lo2, hi2 = Fraction(p2, 1 << d2), Fraction(p2 + 1, 1 << d2)
    if (fam == "R2" and chart == "w1") or (fam == "R3" and chart == "w1"):
        require(lo0 > hi1 or lo1 > hi2, "invalid X simplex skip")
    elif fam == "R3" and chart == "z1":
        require(lo1 > hi2, "invalid X simplex skip")
    else:
        raise ValueError("invalid X simplex skip")


def verify_chart(entry, exp_fam=None, exp_chart=None):
    require(isinstance(entry, dict), "chart key mismatch")
    fam = entry.get("fam")
    chart = entry.get("chart")
    if exp_fam is not None:
        require(fam == exp_fam and chart == exp_chart, "chart key mismatch")
    require(fam in ("R1", "R2", "R3") and chart in ("w1", "z1"), "unknown chart")
    require("tree" in entry, "missing chart tree")
    cnt = {"B": 0, "X": 0, "D": 0, "words": 0, "max_d": 0}
    vol = Fraction(0)
    sample_D = None
    sample_X = None
    stack = [(entry["tree"], 0, 0, 0, 0, 0, 0)]
    while stack:
        node, p0, p1, p2, d0, d1, d2 = stack.pop()
        require(isinstance(node, list) and len(node) >= 1, "malformed tree node")
        tag = node[0]
        depth = d0 + d1 + d2
        if depth > cnt["max_d"]:
            cnt["max_d"] = depth
        if tag == "B":
            require(len(node) == 4, "malformed B node")
            ax = node[1]
            require(type(ax) is int and 0 <= ax < 3, "invalid split axis")
            cnt["B"] += 1
            ps = [p0, p1, p2]
            ds = [d0, d1, d2]
            ds[ax] += 1
            pl = list(ps); pl[ax] = 2 * ps[ax]
            pr = list(ps); pr[ax] = 2 * ps[ax] + 1
            stack.append((node[3], pr[0], pr[1], pr[2], ds[0], ds[1], ds[2]))
            stack.append((node[2], pl[0], pl[1], pl[2], ds[0], ds[1], ds[2]))
        elif tag == "X":
            require(len(node) == 1, "malformed X node")
            verify_sym_skip(fam, chart, p0, p1, p2, d0, d1, d2)
            vol += Fraction(1, 1 << depth)
            cnt["X"] += 1
            if sample_X is None:
                sample_X = (fam, chart, p0, p1, p2, d0, d1, d2)
        elif tag == "D":
            require(len(node) == 2, "malformed D node")
            verify_box_dual(fam, chart, p0, p1, p2, d0, d1, d2, node[1])
            vol += Fraction(1, 1 << depth)
            cnt["D"] += 1
            cnt["words"] += len(node[1])
            if sample_D is None and len(node[1]) >= 2:
                sample_D = (fam, chart, p0, p1, p2, d0, d1, d2, node[1])
        else:
            raise ValueError(f"unknown tag {tag!r}")
    require(vol == Fraction(1), "exact unit cube volume")
    return cnt, sample_D, sample_X


def expect_fail(fn, expected):
    try:
        fn()
    except ValueError as err:
        require(str(err) == expected, f"expected {expected!r}, got {str(err)!r}")
    else:
        raise AssertionError(f"negative control passed unexpectedly (expected {expected!r})")


def main():
    t0 = time.time()
    verify_quaternion_identities()
    default_p = os.path.join(os.path.dirname(os.path.abspath(__file__)), "cert_real_families.json.gz")
    path = sys.argv[1] if len(sys.argv) > 1 else default_p
    opener = gzip.open if path.endswith(".gz") else open
    with opener(path, "rt", encoding="utf-8") as f:
        data = json.load(f)

    require(isinstance(data, dict), "root must be dict")
    required_keys = ("R1_w1", "R2_w1", "R3_w1", "R3_z1")
    for k in required_keys:
        require(k in data, f"missing chart {k}")

    summary = []
    any_D = None
    for k in required_keys:
        exp_fam, exp_chart = k.split("_")
        cnt, sD, _ = verify_chart(data[k], exp_fam, exp_chart)
        summary.append((k, cnt))
        if any_D is None and sD is not None:
            any_D = sD

    # Negative controls (6 mutations)
    expect_fail(lambda: verify_sym_skip("R1", "w1", 0, 0, 0, 0, 0, 0), "invalid X simplex skip")
    expect_fail(lambda: verify_sym_skip("R2", "w1", 0, 0, 0, 0, 0, 0), "invalid X simplex skip")
    fam, chart, p0, p1, p2, d0, d1, d2, items = any_D
    dropped_ok = False
    for i in range(len(items)):
        try:
            verify_box_dual(fam, chart, p0, p1, p2, d0, d1, d2, items[:i] + items[i+1:])
        except ValueError as err:
            if str(err) == "Sylvester PD":
                dropped_ok = True
                break
    require(dropped_ok, "negative control drop dual")
    expect_fail(lambda: verify_box_dual(fam, chart, 0, 0, 0, 0, 0, 0, items), "robust plane PSD")
    expect_fail(lambda: verify_chart(data["R1_w1"], "R2", "w1"), "chart key mismatch")
    expect_fail(lambda: verify_box_dual(fam, "bad", p0, p1, p2, d0, d1, d2, items), "unknown chart")

    print(f"PASS: Exact global impossibility (W = empty for ALL O in O(3), all states, all complex POVMs) "
          f"verified in {time.time()-t0:.2f}s!")
    for k, cnt in summary:
        print(f"  - {k:6s}: B={cnt['B']:5d}, X={cnt['X']:4d}, D={cnt['D']:5d}, "
              f"avg_w={cnt['words']/max(1,cnt['D']):.2f}, duals={cnt['words']:6d}, max_d={cnt['max_d']}, vol=1")
    print("  - 6/6 negative controls rejected with exact expected reasons.")


if __name__ == "__main__":
    main()
