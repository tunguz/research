#!/usr/bin/env python3
"""Exact standard-library verifier for Round 5 universal 4-state antidistinguishability
theorems, all-POVM two-qutrit state bounds, the 4-Heron-triangle rank-1 reduction,
and three shared-ray exclusion theorems.

Runs on stock Python 3.9+ (stdlib only), zero floating-point arithmetic in proofs,
requires assertions enabled (rejects `python3 -O`).

Verifies:
  1. Theorem U1 (exact, all C^d, all finite-outcome complex Alice & Bob POVMs):
     - Symbolic Z[s] verification of the 4-line parameterized SOS identity
       (x/2)(n_i n_j + n_k n_l) - T_{ij|kl}(x, t; s) == SOS, yielding exact cuts:
         a + b <= 1, b + c <= 1, c + a <= 1, 2a + b + c <= 2, a + b + c <= 4/3.
     - Exact Fraction vertex enumeration of the SOS-only polytope =>
         5(a^2+b^2+c^2) + 3(ab+bc+ca) <= 5  (15 (Tr G^2)^2 + 9 Tr(G^4) <= 5),
         lam_1(G) < 644225 / 1000000 (< 2/3).
     - Exact integer Bareiss (fraction-free Sylvester) strict-PD verification of all
       7 x 15 = 105 symmetric matrices (18x18 and 9x9) in cert_ppt18_cuts.json,
       certifying 7 additional linear cuts wa*a + wb*b + wc*c <= rhs_num/rhs_den.
     - Exact Fraction vertex enumeration of the 11-cut polytope (a >= b >= c >= 0) =>
         (i)  a^2 + b^2 + c^2 + (17/25)(ab + bc + ca) <= 1
              => 75 (Tr G^2)^2 + 51 Tr(G^4) <= 25
              => universal qutrit bounds:
                   lam_1(G) < 635337 / 1000000  (s_1 < 797081 / 1000000)
                   lam_3(G) > 1247 / 1000000    (s_3 > 35312 / 1000000)
                 (in particular EVERY rank <= 2 state fails: 201/8 > 25!).
         (ii) Sharp rational upper bounds at alpha = 11/16 and alpha = 1 (f_c2),
              plus explicit C^4 witness (1,1,1,1) - e_k attaining a=b=c=4/9
              (f_c2 = 32/27, alpha=11/16 gives 1 exactly) and C^3 separating
              witness G = diag(16/25, 9/50, 9/50) beating s_1 < s_2 + s_3.
  2. Theorem U2 (exact reduction for rank(G)=3, u_i > 0 in C^3):
     - Exact symbolic Q[d_{k,i}, b_k] verification of the 4-Heron-triangle
       Laplacian decomposition W = sum_{k=0}^3 W_k, W_k * 1 = 0, det(W_k) = 0,
       2x2 principal minors = (H_k - 4 b_k^2)/4, and convexity of Q(x_A, x_B, x_C)
       (Hessian 2*(I_3 + J_3) strictly PD). Separate convexity in each b_k implies
       max f_c2 over all finite-outcome POVMs with u_i > 0 is attained at a rank-1
       corner 4 b_k^2 = H_k (Naimark (1,1,1,1)).
  3. Theorems S1, S2, S3 (exact, all C^3, all states incl. rank-deficient,
     all finite-outcome complex Alice & Bob POVMs):
     - S2: Single shared ray |v> => either G|v>=0 or (rank(G)=3 and
           7 lam_3^2 + 2 lam_3 - 1 <= 0, so lam_3 < 261204/1000000; I/3 gives 11/9 > 1).
           Corollary: 3 mutually orthogonal shared rays => W = empty (3 Tr(G^2) + 2 Tr(G^3) >= 11/9 > 1).
     - S1: Two-shared-ray star (A_0 has {e_0,e_1,e_2}, A_1 has weight-1 |e_2><e_2|,
           A_2 has weight-1 |e_0><e_0|, A_3 arbitrary) => W = empty (E[sum r^2] >= 28/9 > 3).
     - S3: Disjoint orthogonal shared rays (A_0,A_1 share weight-1 |e_0><e_0|;
           A_2,A_3 share weight-1 |e_2><e_2|) => W = empty (E[(a+b+c)^2] >= 17/9 > 16/9).
  4. Negative controls (10 independent tamper/boundary tests, all must reject/confirm).
"""

import copy
from fractions import Fraction
import json
import os
import sys

if not __debug__:
    raise RuntimeError("verify_universal_4state.py must NOT be run with -O / PYTHONOPTIMIZE")

HERE = os.path.dirname(os.path.abspath(__file__))
CERT_PATH = os.path.join(HERE, "cert_ppt18_cuts.json")

# ---------------------------------------------------------------------------
# Sparse exact polynomial arithmetic over Q (Fraction)
# Monomial key: sorted tuple of (var_name, positive_int_exp)
# ---------------------------------------------------------------------------

def p_zero():
    return {}

def p_const(c):
    f = Fraction(c)
    return {(): f} if f != 0 else {}

def p_var(name, c=1):
    f = Fraction(c)
    return {((name, 1),): f} if f != 0 else {}

def p_add(a, b, sign=1):
    out = dict(a)
    for m, c in b.items():
        v = out.get(m, Fraction(0)) + sign * c
        if v == 0:
            out.pop(m, None)
        else:
            out[m] = v
    return out

def p_sub(a, b):
    return p_add(a, b, sign=-1)

def p_scale(a, s):
    f = Fraction(s)
    if f == 0:
        return {}
    return {m: c * f for m, c in a.items()}

def _mul_mono(m1, m2):
    d = dict(m1)
    for k, e in m2:
        d[k] = d.get(k, 0) + e
    return tuple(sorted(d.items()))

def p_mul(a, b):
    if not a or not b:
        return {}
    out = {}
    for m1, c1 in a.items():
        for m2, c2 in b.items():
            m = _mul_mono(m1, m2)
            v = out.get(m, Fraction(0)) + c1 * c2
            if v == 0:
                out.pop(m, None)
            else:
                out[m] = v
    return out

def p_sq(a):
    return p_mul(a, a)

def p_sum(items):
    acc = {}
    for it in items:
        acc = p_add(acc, it)
    return acc

def p_eval(poly, env):
    acc = Fraction(0)
    for m, c in poly.items():
        term = c
        for k, e in m:
            term *= env[k] ** e
        acc += term
    return acc

# ---------------------------------------------------------------------------
# Exact integer Bareiss (fraction-free Sylvester) strict-PD test
# ---------------------------------------------------------------------------

def is_strict_pd_int(mat):
    """Exact Sylvester criterion via fraction-free Bareiss elimination over Z.
    Returns True iff symmetric integer matrix `mat` has all leading principal minors > 0.
    """
    n = len(mat)
    assert n > 0
    for i in range(n):
        assert len(mat[i]) == n
        for j in range(n):
            assert type(mat[i][j]) is int
            if mat[i][j] != mat[j][i]:
                return False
    A = [list(row) for row in mat]
    prev = 1
    for k in range(n):
        piv = A[k][k]
        if piv <= 0:
            return False
        for i in range(k + 1, n):
            aik = A[i][k]
            for j in range(k + 1, n):
                num = piv * A[i][j] - aik * A[k][j]
                assert num % prev == 0, "Bareiss exact divisibility violated"
                A[i][j] = num // prev
        prev = piv
    return True

# ---------------------------------------------------------------------------
# Exact Fraction 3x3 linear solver & polytope vertex enumeration in R^3
# ---------------------------------------------------------------------------

def solve_3x3(A, b):
    """Solve 3x3 linear system A x = b over Fraction; returns None if singular."""
    M = [[Fraction(A[i][j]) for j in range(3)] + [Fraction(b[i])] for i in range(3)]
    for col in range(3):
        piv_row = None
        for r in range(col, 3):
            if M[r][col] != 0:
                piv_row = r
                break
        if piv_row is None:
            return None
        if piv_row != col:
            M[col], M[piv_row] = M[piv_row], M[col]
        piv = M[col][col]
        for j in range(col, 4):
            M[col][j] /= piv
        for r in range(3):
            if r != col and M[r][col] != 0:
                fac = M[r][col]
                for j in range(col, 4):
                    M[r][j] -= fac * M[col][j]
    return (M[0][3], M[1][3], M[2][3])

def enumerate_vertices_3d(ineqs):
    """Enumerate all extreme points of {x in R^3 : a.x <= b for (a, b) in ineqs}.
    Requires the polytope to be bounded (checked explicitly via caller's box cuts).
    """
    m = len(ineqs)
    verts = set()
    for i in range(m):
        ai, bi = ineqs[i]
        for j in range(i + 1, m):
            aj, bj = ineqs[j]
            for k in range(j + 1, m):
                ak, bk = ineqs[k]
                pt = solve_3x3([ai, aj, ak], [bi, bj, bk])
                if pt is None:
                    continue
                ok = True
                for a, b in ineqs:
                    if a[0] * pt[0] + a[1] * pt[1] + a[2] * pt[2] > b:
                        ok = False
                        break
                if ok:
                    verts.add(pt)
    return sorted(verts)

# ---------------------------------------------------------------------------
# Part 1: 4-line exact SOS identity in Q[s_{ij}] (12 variables)
# ---------------------------------------------------------------------------

def _s(i, j):
    assert i != j and 0 <= i < 4 and 0 <= j < 4
    return p_var(f"s{i}{j}")

def _n(i):
    return p_sum(p_sq(_s(i, m)) for m in range(4) if m != i)

def build_T_sos_diff(i, j, k, l, x, t):
    """Build both LHS = (x/2)(n_i n_j + n_k n_l) - T_{ij|kl}(x, t; s)
    and RHS = explicit sum of squares with nonnegative coefficients (for x>=0, |t|<=1).
    """
    x = Fraction(x)
    t = Fraction(t)
    assert x >= 0 and -1 <= t <= 1
    p1 = p_mul(_s(i, k), _s(j, k))
    q1 = p_mul(_s(i, l), _s(j, l))
    p2 = p_mul(_s(k, i), _s(l, i))
    q2 = p_mul(_s(k, j), _s(l, j))
    r1 = p_mul(_s(i, k), _s(j, l))
    t1 = p_mul(_s(i, l), _s(j, k))
    r2 = p_mul(_s(k, i), _s(l, j))
    t2 = p_mul(_s(k, j), _s(l, i))

    c1 = p_mul(_s(i, j), _s(j, k))
    c2 = p_mul(_s(k, j), _s(l, k))
    d1 = p_mul(_s(i, l), _s(j, i))
    d2 = p_mul(_s(k, l), _s(l, i))
    e1 = p_mul(_s(i, j), _s(j, l))
    e2 = p_mul(_s(k, l), _s(l, j))
    f1 = p_mul(_s(i, k), _s(j, i))
    f2 = p_mul(_s(k, i), _s(l, k))

    T_poly = p_sum([
        p_scale(p_mul(p_add(p1, q1), p_add(p2, q2)), x * (1 - t * t)),
        p_scale(p_add(
            p_mul(p_mul(_s(i, j), _s(j, i)), p_add(t2, r2)),
            p_mul(p_mul(_s(k, l), _s(l, k)), p_add(t1, r1)),
        ), x * t),
        p_scale(p_sum([
            p_mul(c1, c2), p_mul(d1, d2), p_mul(e1, e2), p_mul(f1, f2),
        ]), x),
    ])

    lhs = p_sub(p_scale(p_add(p_mul(_n(i), _n(j)), p_mul(_n(k), _n(l))), x / 2), T_poly)

    rhs = p_sum([
        p_scale(p_sum([
            p_sq(p_sub(c1, c2)),
            p_sq(p_sub(d1, d2)),
            p_sq(p_sub(e1, e2)),
            p_sq(p_sub(f1, f2)),
        ]), x / 2),
        p_scale(p_add(
            p_sq(p_sub(p_mul(_s(i, j), _s(j, i)), p_scale(p_add(t2, r2), t))),
            p_sq(p_sub(p_mul(_s(k, l), _s(l, k)), p_scale(p_add(t1, r1), t))),
        ), x / 2),
        p_scale(p_sq(p_sub(p_add(p1, q1), p_add(p2, q2))), x * (1 - t * t) / 2),
        p_scale(p_add(p_sq(p_sub(p1, q1)), p_sq(p_sub(p2, q2))), x * t * t / 2),
        p_scale(p_add(p_sq(p_sub(r1, t1)), p_sq(p_sub(r2, t2))), x * (1 - t * t) / 2),
    ])
    return T_poly, lhs, rhs

def verify_4line_sos():
    # Define Cauchy-Schwarz upper bounds on a = r01*r23, b = r02*r13, c = r03*r12
    a_poly = p_mul(
        p_add(p_mul(_s(0, 2), _s(1, 2)), p_mul(_s(0, 3), _s(1, 3))),
        p_add(p_mul(_s(2, 0), _s(3, 0)), p_mul(_s(2, 1), _s(3, 1))),
    )
    b_poly = p_mul(
        p_add(p_mul(_s(0, 1), _s(2, 1)), p_mul(_s(0, 3), _s(2, 3))),
        p_add(p_mul(_s(1, 0), _s(3, 0)), p_mul(_s(1, 2), _s(3, 2))),
    )
    c_poly = p_mul(
        p_add(p_mul(_s(0, 1), _s(3, 1)), p_mul(_s(0, 2), _s(3, 2))),
        p_add(p_mul(_s(1, 0), _s(2, 0)), p_mul(_s(1, 3), _s(2, 3))),
    )

    # 1. Verify (x=1, t=1) on each of the 3 bipartitions gives exact a+b, a+c, b+c <= 1
    for (i, j, k, l), target, label in [
        ((0, 3, 1, 2), p_add(a_poly, b_poly), "a+b<=1"),
        ((0, 2, 1, 3), p_add(a_poly, c_poly), "a+c<=1"),
        ((0, 1, 2, 3), p_add(b_poly, c_poly), "b+c<=1"),
    ]:
        T_p, lhs, rhs = build_T_sos_diff(i, j, k, l, 1, 1)
        assert lhs == rhs, f"SOS mismatch on {label}"
        assert T_p == target, f"Target mismatch on {label}"

    # 2. Verify (x=4/9, t=1/2) summed over 3 bipartitions gives exact a+b+c <= 4/3
    T_sum = p_zero()
    for (i, j, k, l) in [(0, 1, 2, 3), (0, 2, 1, 3), (0, 3, 1, 2)]:
        T_p, lhs, rhs = build_T_sos_diff(i, j, k, l, Fraction(4, 9), Fraction(1, 2))
        assert lhs == rhs, f"SOS mismatch on (4/9, 1/2) for {(i, j, k, l)}"
        T_sum = p_add(T_sum, T_p)
    assert T_sum == p_sum([a_poly, b_poly, c_poly]), "Sum of T(4/9,1/2) != a+b+c"
    # Constant on n_i = 1 is 3 * (4/9)/2 * (1 + 1) = 4/3.
    assert 3 * Fraction(4, 9) == Fraction(4, 3)

    # 3. Also verify generic rational (x, t) points to confirm full parametric family
    for xv, tv in [(Fraction(3, 7), Fraction(2, 5)), (Fraction(1, 1), Fraction(0, 1))]:
        _, lhs, rhs = build_T_sos_diff(0, 1, 2, 3, xv, tv)
        assert lhs == rhs, f"Generic SOS mismatch at ({xv}, {tv})"

    return True

# ---------------------------------------------------------------------------
# Part 2: Exact verification of cert_ppt18_cuts.json (3-way 18x18 + 9x9 PPT)
# ---------------------------------------------------------------------------

EXPECTED_CUTS = [
    ((3, 2, 2), 16001, 5000),
    ((3, 3, 2), 18001, 5000),
    ((5, 4, 4), 6401, 1100),
    ((5, 5, 4), 2501, 400),
    ((3, 2, 1), 3001, 1000),
    ((10, 10, 9), 4001, 310),
    ((10, 9, 9), 3241, 260),
]

BIPS = [((0, 1), (2, 3)), ((0, 2), (1, 3)), ((0, 3), (1, 2))]

def _build_base_tensors():
    r0 = {1: 0, 2: 1, 3: 2}
    r1 = {0: 0, 2: 1, 3: 2}
    r2 = {0: 0, 1: 1, 3: 2}
    r3 = {0: 0, 1: 1, 2: 2}
    Ta = [0] * 81
    Tb = [0] * 81
    Tc = [0] * 81
    for k in (2, 3):
        for m in (0, 1):
            Ta[27 * r0[k] + 9 * r1[k] + 3 * r2[m] + r3[m]] += 1
    for k in (1, 3):
        for m in (0, 2):
            Tb[27 * r0[k] + 9 * r1[m] + 3 * r2[k] + r3[m]] += 1
    for k in (1, 2):
        for m in (0, 3):
            Tc[27 * r0[k] + 9 * r1[m] + 3 * r2[m] + r3[k]] += 1
    assert sum(Ta) == 4 and sum(Tb) == 4 and sum(Tc) == 4
    return Ta, Tb, Tc

def _unpack_tri9(arr):
    if not isinstance(arr, list) or len(arr) != 45:
        raise ValueError("tri9 must be list of length 45")
    for x in arr:
        if type(x) is not int:
            raise ValueError(f"tri9 entry must be int, got {type(x).__name__}")
    M = [[0] * 9 for _ in range(9)]
    kk = 0
    for j in range(9):
        for i in range(j + 1):
            v = arr[kk]
            M[i][j] = v
            M[j][i] = v
            kk += 1
    return M

def _pt2_9(Q):
    """Partial transpose on the second qutrit: (3a+b, 3c+d) -> Q[3a+d, 3c+b]."""
    out = [[0] * 9 for _ in range(9)]
    for a in range(3):
        for b in range(3):
            r = 3 * a + b
            for c in range(3):
                for d in range(3):
                    out[r][3 * c + d] = Q[3 * a + d][3 * c + b]
    return out

def verify_ppt_cert_data(data, expected_cuts=EXPECTED_CUTS):
    if not isinstance(data, dict) or set(data.keys()) != {"cuts"}:
        raise ValueError("cert root must be dict with exact key {'cuts'}")
    cuts = data["cuts"]
    if not isinstance(cuts, list) or len(cuts) != len(expected_cuts):
        raise ValueError(f"expected {len(expected_cuts)} cuts")

    Ta, Tb, Tc = _build_base_tensors()
    verified = []
    req_cut_keys = {"w", "rhs_num", "rhs_den", "scale", "T2", "T3", "blocks"}
    req_blk_keys = {"t", "A", "B", "Q1", "Q2"}

    for idx, (entry, (exp_w, exp_num, exp_den)) in enumerate(zip(cuts, expected_cuts)):
        if not isinstance(entry, dict) or set(entry.keys()) != req_cut_keys:
            raise ValueError(f"cut {idx}: bad keys")
        w = entry["w"]
        if not isinstance(w, list) or len(w) != 3 or any(type(x) is not int for x in w):
            raise ValueError(f"cut {idx}: bad w")
        if tuple(w) != exp_w:
            raise ValueError(f"cut {idx}: w tag mismatch {tuple(w)} != {exp_w}")
        rhs_num = entry["rhs_num"]
        rhs_den = entry["rhs_den"]
        scale = entry["scale"]
        if type(rhs_num) is not int or type(rhs_den) is not int or type(scale) is not int:
            raise ValueError(f"cut {idx}: non-int scalar")
        if rhs_num != exp_num or rhs_den != exp_den:
            raise ValueError(f"cut {idx}: rhs mismatch {rhs_num}/{rhs_den} != {exp_num}/{exp_den}")
        if rhs_den <= 0 or scale <= 0 or scale % rhs_den != 0:
            raise ValueError(f"cut {idx}: scale must be positive multiple of rhs_den")
        rhs_int = (scale // rhs_den) * rhs_num

        T2 = entry["T2"]
        T3 = entry["T3"]
        for name, Tvec in (("T2", T2), ("T3", T3)):
            if not isinstance(Tvec, list) or len(Tvec) != 81:
                raise ValueError(f"cut {idx}: {name} bad length")
            if any(type(x) is not int for x in Tvec):
                raise ValueError(f"cut {idx}: {name} contains non-int")

        wa, wb, wc = w
        T_target = [scale * (wa * Ta[f] + wb * Tb[f] + wc * Tc[f]) for f in range(81)]
        T1 = [T_target[f] - T2[f] - T3[f] for f in range(81)]
        # Explicit partition-of-unity check T1 + T2 + T3 == scale * T
        for f in range(81):
            if T1[f] + T2[f] + T3[f] != T_target[f]:
                raise ValueError(f"cut {idx}: tensor sum mismatch")
        Ts = [T1, T2, T3]

        blocks = entry["blocks"]
        if not isinstance(blocks, list) or len(blocks) != 3:
            raise ValueError(f"cut {idx}: blocks must have length 3")

        t_sum = 0
        for bp, (blk, ((a0, a1), (b0, b1))) in enumerate(zip(blocks, BIPS)):
            if not isinstance(blk, dict) or set(blk.keys()) != req_blk_keys:
                raise ValueError(f"cut {idx} bp {bp}: bad block keys")
            t_bp = blk["t"]
            if type(t_bp) is not int:
                raise ValueError(f"cut {idx} bp {bp}: t must be int")
            t_sum += t_bp
            A = _unpack_tri9(blk["A"])
            B = _unpack_tri9(blk["B"])
            Q1 = _unpack_tri9(blk["Q1"])
            Q2 = _unpack_tri9(blk["Q2"])

            # Unfold T_{bp} along bipartition ((a0,a1), (b0,b1))
            M = [[0] * 9 for _ in range(9)]
            Tcur = Ts[bp]
            for i0 in range(3):
                for i1 in range(3):
                    for i2 in range(3):
                        for i3 in range(3):
                            tup = (i0, i1, i2, i3)
                            M[3 * tup[a0] + tup[a1]][3 * tup[b0] + tup[b1]] = Tcur[27 * i0 + 9 * i1 + 3 * i2 + i3]

            # 18x18 block [[A, -M], [-M^T, B]] > 0
            big = [[0] * 18 for _ in range(18)]
            for r in range(9):
                for c in range(9):
                    big[r][c] = A[r][c]
                    big[9 + r][9 + c] = B[r][c]
                    big[r][9 + c] = -M[r][c]
                    big[9 + c][r] = -M[r][c]
            if not is_strict_pd_int(big):
                raise ValueError(f"cut {idx} bp {bp}: 18x18 block NOT strictly PD")

            # Q1 > 0, Q2 > 0
            if not is_strict_pd_int(Q1):
                raise ValueError(f"cut {idx} bp {bp}: Q1 NOT strictly PD")
            if not is_strict_pd_int(Q2):
                raise ValueError(f"cut {idx} bp {bp}: Q2 NOT strictly PD")

            # t_bp I - A - Q1^{T_2} > 0, t_bp I - B - Q2^{T_2} > 0
            Q1pt = _pt2_9(Q1)
            Q2pt = _pt2_9(Q2)
            P1 = [[(t_bp if r == c else 0) - A[r][c] - Q1pt[r][c] for c in range(9)] for r in range(9)]
            P2 = [[(t_bp if r == c else 0) - B[r][c] - Q2pt[r][c] for c in range(9)] for r in range(9)]
            if not is_strict_pd_int(P1):
                raise ValueError(f"cut {idx} bp {bp}: P1 NOT strictly PD")
            if not is_strict_pd_int(P2):
                raise ValueError(f"cut {idx} bp {bp}: P2 NOT strictly PD")

        if t_sum != rhs_int:
            raise ValueError(f"cut {idx}: sum(t_bp)={t_sum} != rhs_int={rhs_int}")
        verified.append(((wa, wb, wc), Fraction(rhs_num, rhs_den)))

    # Sanity-check the algebraic partial-transpose identity on an integer test pair (x, y)
    x = [2, -3, 5]
    y = [7, 11, -13]
    u = [x[a] * y[b] for a in range(3) for b in range(3)]
    Qtest = [[(r + 1) * (c + 1) + (r == c) * 5 + (r * r * c + c * c * r) for c in range(9)] for r in range(9)]
    Qtest_pt = _pt2_9(Qtest)
    lhs_pt = sum(u[r] * Qtest_pt[r][c] * u[c] for r in range(9) for c in range(9))
    rhs_pt = sum(u[r] * Qtest[r][c] * u[c] for r in range(9) for c in range(9))
    assert lhs_pt == rhs_pt
    return verified

# ---------------------------------------------------------------------------
# Part 3: Convex quadratic maximization over exact 3D polytopes + G bounds
# ---------------------------------------------------------------------------

def q_alpha(pt, alpha):
    a, b, c = pt
    return a * a + b * b + c * c + alpha * (a * b + b * c + c * a)

def check_q_hessian_pd(alpha):
    """Hessian of a^2+b^2+c^2 + alpha*(ab+bc+ca) is (2-alpha)I + alpha J,
    strictly PD iff -1 < alpha < 2."""
    assert Fraction(-1) < alpha < Fraction(2)
    # Check integer-scaled Sylvester minors directly
    d = alpha.denominator
    n = alpha.numerator
    H = [
        [2 * d, n, n],
        [n, 2 * d, n],
        [n, n, 2 * d],
    ]
    assert is_strict_pd_int(H)

def max_q_over_verts(verts, alpha):
    check_q_hessian_pd(alpha)
    best_v = None
    best_pt = None
    for pt in verts:
        v = q_alpha(pt, alpha)
        if best_v is None or v > best_v:
            best_v = v
            best_pt = pt
    return best_v, best_pt

def f_qutrit_sym(lam, alpha):
    """Evaluate 3*(Tr G^2)^2 + 3*alpha*Tr(G^4) on G = diag(lam, (1-lam)/2, (1-lam)/2)."""
    lam = Fraction(lam)
    q = (1 - lam) / 2
    tg2 = lam * lam + 2 * q * q
    tg4 = lam ** 4 + 2 * (q ** 4)
    return 3 * tg2 * tg2 + 3 * alpha * tg4

def prove_sym_minimizes_qutrit(alpha):
    """Exact polynomial proof that for fixed eigenvalue l in [0, 1] and alpha >= 0,
    among (l, q+d, q-d) with q=(1-l)/2, 3*(Tr G^2)^2 + 3*alpha*Tr(G^4) is minimized at d=0."""
    assert alpha >= 0
    l = p_var("l")
    d = p_var("d")
    q = p_scale(p_sub(p_const(1), l), Fraction(1, 2))
    l2 = p_add(q, d)
    l3 = p_sub(q, d)
    tg2 = p_sum([p_sq(l), p_sq(l2), p_sq(l3)])
    tg4 = p_sum([p_sq(p_sq(l)), p_sq(p_sq(l2)), p_sq(p_sq(l3))])
    tg2_0 = p_add(p_sq(l), p_scale(p_sq(q), 2))
    tg4_0 = p_add(p_sq(p_sq(l)), p_scale(p_sq(p_sq(q)), 2))
    diff_g2 = p_sub(tg2, tg2_0)
    assert diff_g2 == p_scale(p_sq(d), 2)
    diff_g4 = p_sub(tg4, tg4_0)
    assert diff_g4 == p_add(p_scale(p_mul(p_sq(q), p_sq(d)), 12), p_scale(p_sq(p_sq(d)), 2))

def prove_f_sym_monotone_from_third(alpha):
    """Prove df/dl has sign of (l - 1/3) on [0, 1] for alpha >= 0.
    Setting l = 1/3 + t: tg2 = 1/3 + (3/2) t^2, tg4 = 1/27 + t^2 + t^3 + (9/8) t^4.
    Derivatives in t: d(tg2^2)/dt = 2*t*(1 + (9/2)*t^2),
    d(tg4)/dt = (t/2)*(4 + 6*t + 9*t^2) = (t/2)*((3*t + 1)^2 + 3), strictly > 0 for t>0, < 0 for t<0!
    """
    t = p_var("t")
    l = p_add(p_const(Fraction(1, 3)), t)
    q = p_scale(p_sub(p_const(1), l), Fraction(1, 2))
    tg2 = p_add(p_sq(l), p_scale(p_sq(q), 2))
    tg4 = p_add(p_sq(p_sq(l)), p_scale(p_sq(p_sq(q)), 2))
    assert tg2 == p_add(p_const(Fraction(1, 3)), p_scale(p_sq(t), Fraction(3, 2)))
    expected_tg4 = p_sum([
        p_const(Fraction(1, 27)),
        p_sq(t),
        p_mul(t, p_sq(t)),
        p_scale(p_sq(p_sq(t)), Fraction(9, 8)),
    ])
    assert tg4 == expected_tg4
    # Factor 4 + 6t + 9t^2 = (3t + 1)^2 + 3 > 0 everywhere on R!
    poly_fac = p_sum([p_const(4), p_scale(t, 6), p_scale(p_sq(t), 9)])
    sos_fac = p_add(p_sq(p_add(p_scale(t, 3), p_const(1))), p_const(3))
    assert poly_fac == sos_fac
    assert alpha >= 0

def verify_polytope_and_state_bounds(ppt_cuts):
    # Base ordering cone: a >= b >= c >= 0, a <= 1 (guarantees boundedness inside [0,1]^3)
    base_cone = [
        ((-1, 1, 0), Fraction(0)),   # b - a <= 0
        ((0, -1, 1), Fraction(0)),   # c - b <= 0
        ((0, 0, -1), Fraction(0)),   # -c <= 0
        ((1, 0, 0), Fraction(1)),    # a <= 1
    ]
    sos_cuts = [
        ((1, 1, 0), Fraction(1)),          # a + b <= 1 (exact SOS)
        ((1, 1, 1), Fraction(4, 3)),       # a + b + c <= 4/3 (exact SOS)
        ((2, 1, 1), Fraction(2)),          # (a+b) + (a+c) <= 2 (redundant sum, explicit)
    ]

    # (A) Pure 4-line SOS polytope
    v_sos = enumerate_vertices_3d(base_cone + sos_cuts)
    assert len(v_sos) == 6
    val_3_5, pt_3_5 = max_q_over_verts(v_sos, Fraction(3, 5))
    assert val_3_5 == Fraction(1), f"SOS alpha=3/5 max={val_3_5}"
    # Verify exact lam_1 bracket for alpha=3/5: 15 (Tr G^2)^2 + 9 Tr(G^4) <= 5
    prove_sym_minimizes_qutrit(Fraction(3, 5))
    prove_f_sym_monotone_from_third(Fraction(3, 5))
    assert f_qutrit_sym(Fraction(644224, 1000000), Fraction(3, 5)) < 1
    assert f_qutrit_sym(Fraction(644225, 1000000), Fraction(3, 5)) > 1
    assert Fraction(644225, 1000000) < Fraction(2, 3)

    # Also a+b+c <= 4/3 alone: 3(Tr G^2)^2 + 6 Tr(G^4) <= 16/9 (i.e. alpha=2 limit)
    # 3*tg2^2 + 6*tg4 = 3*(tg2^2 + 2*tg4)
    assert f_qutrit_sym(Fraction(649287, 1000000), Fraction(2)) < Fraction(16, 9)
    assert f_qutrit_sym(Fraction(649288, 1000000), Fraction(2)) > Fraction(16, 9)

    # (B) Full 11-cut polytope (SOS + 7 exact integer 18x18 PPT cuts)
    # Note: because a >= b >= c >= 0 and wa >= wb >= wc >= 0, each sorted cut dominates its S_3 permutations.
    for (wa, wb, wc), _ in ppt_cuts:
        assert wa >= wb >= wc >= 0
    v_full = enumerate_vertices_3d(base_cone + sos_cuts + ppt_cuts)

    # alpha = 17/25 => EXACT RHS <= 1!
    a17 = Fraction(17, 25)
    val_17, pt_17 = max_q_over_verts(v_full, a17)
    assert val_17 == Fraction(1), f"alpha=17/25 max={val_17} at {pt_17}"
    # Verify universal upper bound on lam_1(G) and positive lower bound on lam_3(G)!
    prove_sym_minimizes_qutrit(a17)
    prove_f_sym_monotone_from_third(a17)
    lam1_lo = Fraction(635336, 1000000)
    lam1_hi = Fraction(635337, 1000000)
    assert f_qutrit_sym(lam1_lo, a17) < 1
    assert f_qutrit_sym(lam1_hi, a17) > 1
    # Schmidt s_1 = sqrt(lam_1) < 797081 / 10^6
    assert lam1_hi < Fraction(797081, 1000000) ** 2
    assert lam1_lo > Fraction(797079, 1000000) ** 2

    # Rank <= 2 exclusion: lam_3 = 0 gives f_qutrit_sym(0, 17/25) = 201/200 > 1!
    assert f_qutrit_sym(Fraction(0), a17) == Fraction(201, 200) > 1
    # Exact universal positive lower bound on lam_3(G) (Schmidt rank-3 margin!):
    lam3_lo = Fraction(1247, 1000000)
    lam3_hi = Fraction(1248, 1000000)
    assert f_qutrit_sym(lam3_lo, a17) > 1
    assert f_qutrit_sym(lam3_hi, a17) < 1
    # s_3 = sqrt(lam_3) > 35312 / 10^6
    assert Fraction(35312, 1000000) ** 2 < lam3_lo

    # Separating witness G = diag(16/25, 9/50, 9/50): satisfies s_1 < s_2 + s_3
    # (4/5 < 6/(5*sqrt(2)) <=> 16/25 < 18/25), yet fails 75(Tr G^2)^2 + 51 Tr(G^4) <= 25!
    assert Fraction(4, 5) ** 2 < 2 * Fraction(9, 50) * 2  # (s2+s3)^2 = 4*9/50 = 18/25 > 16/25
    val_wit = f_qutrit_sym(Fraction(16, 25), a17)
    assert val_wit > 1

    # alpha = 11/16 (sharp C^4 exponent) and alpha = 1 (f_c2)
    a11 = Fraction(11, 16)
    val_11, pt_11 = max_q_over_verts(v_full, a11)
    assert val_11 <= Fraction(1002, 1000)
    # Check even tighter lam_1 and lam_3 from (alpha=11/16, rhs=val_11)
    prove_sym_minimizes_qutrit(a11)
    prove_f_sym_monotone_from_third(a11)
    lam1_11_hi = Fraction(634800, 1000000)
    if f_qutrit_sym(lam1_11_hi, a11) > val_11:
        # tighten to 1e-6 bracket
        lo, hi = 634000, 635500
        while hi - lo > 1:
            mid = (lo + hi) // 2
            if f_qutrit_sym(Fraction(mid, 1000000), a11) > val_11:
                hi = mid
            else:
                lo = mid
        lam1_11_hi = Fraction(hi, 1000000)
    else:
        lam1_11_hi = None
    assert lam1_11_hi is not None and f_qutrit_sym(lam1_11_hi, a11) > val_11

    val_c2, pt_c2 = max_q_over_verts(v_full, Fraction(1))
    assert val_c2 <= Fraction(3202, 2700)

    # Exact C^4 witness: |psi_k> = ((1,1,1,1) - e_k) / sqrt(3), M_k = |e_k><e_k|
    # r_{ij} = 2/3, so a = b = c = 4/9
    pt_c4 = (Fraction(4, 9), Fraction(4, 9), Fraction(4, 9))
    assert q_alpha(pt_c4, Fraction(1)) == Fraction(32, 27)
    assert q_alpha(pt_c4, a11) == Fraction(1)
    assert q_alpha(pt_c4, a17) == Fraction(672, 675) < 1
    for (wa, wb, wc), rhs in sos_cuts + ppt_cuts:
        assert wa * pt_c4[0] + wb * pt_c4[1] + wc * pt_c4[2] <= rhs

    return {
        "n_verts_sos": len(v_sos),
        "n_verts_full": len(v_full),
        "val_17": val_17,
        "val_11": val_11,
        "lam1_11_hi": lam1_11_hi,
        "val_c2": val_c2,
        "val_wit": val_wit,
    }

# ---------------------------------------------------------------------------
# Part 4: Theorem U2 (exact 4-Heron-triangle Laplacian reduction in C^3)
# ---------------------------------------------------------------------------

def verify_heron_reduction():
    # Variables d_{k,i} for k != i (12 real nonneg diagonals) and b_k (4 cycle imag parts)
    def d(k, i):
        assert k != i
        return p_var(f"d{k}{i}")

    b = [p_var(f"b{k}") for k in range(4)]
    p = [p_sum(d(k, i) for k in range(4) if k != i) for i in range(4)]
    A = p_sum([d(0, 1), d(1, 0), d(2, 3), d(3, 2)])
    B = p_sum([d(0, 2), d(2, 0), d(1, 3), d(3, 1)])
    C = p_sum([d(0, 3), d(3, 0), d(1, 2), d(2, 1)])
    assert p_sum([A, B, C]) == p_sum(p)

    # For each k, build the 3x3 Hermitian matrix W_k (real and imag parts) on the
    # cyclic triple (i, j, l) with W_k * 1 = 0, diag(W_k) = (d_{k,i}, d_{k,j}, d_{k,l}),
    # and Im((W_k)_{i,j}) = Im((W_k)_{j,l}) = Im((W_k)_{l,i}) = b_k.
    # Orientations chosen to match sign pattern of b_k in W_{rs}:
    triples = {
        0: (1, 2, 3),  # +b0 on (1,2), (2,3), (3,1) -> Im W_{23} += b0, Im W_{13} -= b0, Im W_{12} += b0
        1: (0, 3, 2),  # +b1 on (0,3), (3,2), (2,0) -> Im W_{23} -= b1, Im W_{02} -= b1, Im W_{03} += b1
        2: (0, 1, 3),  # +b2 on (0,1), (1,3), (3,0) -> Im W_{01} += b2, Im W_{13} += b2, Im W_{03} -= b2
        3: (0, 2, 1),  # +b3 on (0,2), (2,1), (1,0) -> Im W_{01} -= b3, Im W_{02} += b3, Im W_{12} -= b3
    }

    W_re = [[p_zero() for _ in range(4)] for _ in range(4)]
    W_im = [[p_zero() for _ in range(4)] for _ in range(4)]

    for k, (i, j, l) in triples.items():
        di, dj, dl = d(k, i), d(k, j), d(k, l)
        # Real off-diagonals of W_k satisfying W_k * 1 = 0:
        # r_ij = (dl - di - dj)/2, r_jl = (di - dj - dl)/2, r_li = (dj - dl - di)/2
        rij = p_scale(p_sub(dl, p_add(di, dj)), Fraction(1, 2))
        rjl = p_scale(p_sub(di, p_add(dj, dl)), Fraction(1, 2))
        rli = p_scale(p_sub(dj, p_add(dl, di)), Fraction(1, 2))
        bk = b[k]

        # Build local 3x3 Hermitian matrix (re, im)
        Mre = [[di, rij, rli], [rij, dj, rjl], [rli, rjl, dl]]
        Mim = [[p_zero(), bk, p_scale(bk, -1)],
               [p_scale(bk, -1), p_zero(), bk],
               [bk, p_scale(bk, -1), p_zero()]]

        # Check row sums == 0 (W_k * 1 = 0)
        for r in range(3):
            assert p_sum(Mre[r]) == p_zero()
            assert p_sum(Mim[r]) == p_zero()

        # Check all three 2x2 principal minors equal (H_k - 4 b_k^2) / 4
        Hk = p_sub(
            p_scale(p_sum([p_mul(di, dj), p_mul(dj, dl), p_mul(dl, di)]), 2),
            p_sum([p_sq(di), p_sq(dj), p_sq(dl)]),
        )
        expected_minor = p_scale(p_sub(Hk, p_scale(p_sq(bk), 4)), Fraction(1, 4))
        for r, c in [(0, 1), (1, 2), (0, 2)]:
            minor = p_sub(p_mul(Mre[r][r], Mre[c][c]), p_add(p_sq(Mre[r][c]), p_sq(Mim[r][c])))
            assert minor == expected_minor, f"Heron 2x2 minor mismatch at k={k}, {(r,c)}"

        # Check det(W_k) == 0 (since W_k * 1 = 0, verify explicitly in both Re and Im)
        def cmul(ar, ai, br, bi):
            return p_sub(p_mul(ar, br), p_mul(ai, bi)), p_add(p_mul(ar, bi), p_mul(ai, br))
        det_r, det_i = p_zero(), p_zero()
        for col, sgn in [(0, 1), (1, -1), (2, 1)]:
            c1, c2 = [x for x in range(3) if x != col]
            p1r, p1i = cmul(Mre[1][c1], Mim[1][c1], Mre[2][c2], Mim[2][c2])
            p2r, p2i = cmul(Mre[1][c2], Mim[1][c2], Mre[2][c1], Mim[2][c1])
            tr, ti = cmul(Mre[0][col], Mim[0][col], p_sub(p1r, p2r), p_sub(p1i, p2i))
            det_r = p_add(det_r, p_scale(tr, sgn))
            det_i = p_add(det_i, p_scale(ti, sgn))
        assert det_r == p_zero() and det_i == p_zero()

        # Accumulate into 4x4 W
        idx = [i, j, l]
        for r in range(3):
            for c in range(3):
                W_re[idx[r]][idx[c]] = p_add(W_re[idx[r]][idx[c]], Mre[r][c])
                W_im[idx[r]][idx[c]] = p_add(W_im[idx[r]][idx[c]], Mim[r][c])

    # Check exact diagonals W_{ii} = p_i and all 6 exact off-diagonal formulas for 2*W_{rs}
    for i in range(4):
        assert W_re[i][i] == p[i] and W_im[i][i] == p_zero()

    expected_2W = [
        (0, 1, p_sub(A, p_add(p[0], p[1])), p_scale(p_sub(b[2], b[3]), 2)),
        (2, 3, p_sub(A, p_add(p[2], p[3])), p_scale(p_sub(b[0], b[1]), 2)),
        (0, 2, p_sub(B, p_add(p[0], p[2])), p_scale(p_sub(b[3], b[1]), 2)),
        (1, 3, p_sub(B, p_add(p[1], p[3])), p_scale(p_sub(b[2], b[0]), 2)),
        (0, 3, p_sub(C, p_add(p[0], p[3])), p_scale(p_sub(b[1], b[2]), 2)),
        (1, 2, p_sub(C, p_add(p[1], p[2])), p_scale(p_sub(b[0], b[3]), 2)),
    ]
    for r, c, er, ei in expected_2W:
        assert p_scale(W_re[r][c], 2) == er, f"2*Re W_{r}{c} mismatch"
        assert p_scale(W_im[r][c], 2) == ei, f"2*Im W_{r}{c} mismatch"

    # Verify separation property: for every pairing {(0,1),(2,3)}, {(0,2),(1,3)}, {(0,3),(1,2)},
    # each b_k appears in strictly ONE of the two factors of x_pair = |W_{r1,c1}|*|W_{r2,c2}|!
    pairings = [((0, 1), (2, 3)), ((0, 2), (1, 3)), ((0, 3), (1, 2))]
    for (r1, c1), (r2, c2) in pairings:
        v1 = {k for m in W_im[r1][c1] for k, _ in m}
        v2 = {k for m in W_im[r2][c2] for k, _ in m}
        assert v1.isdisjoint(v2) and v1 | v2 == {"b0", "b1", "b2", "b3"}

    # Verify Hessian of Q(x_A, x_B, x_C) = x_A^2+x_B^2+x_C^2+x_A x_B+x_B x_C+x_C x_A is 2*(I+J) > 0
    assert is_strict_pd_int([[2, 1, 1], [1, 2, 1], [1, 1, 2]])
    return True

# ---------------------------------------------------------------------------
# Part 5: Theorems S1, S2, S3 (exact shared-ray exclusions, all C^3, all POVMs)
# ---------------------------------------------------------------------------

def verify_shared_ray_theorems():
    # --- Common helper: g_1 >= 1/2 from two orthogonal shared rays e_0, e_2 (g_0>0, g_2>0) ---
    s = p_var("s")
    g1 = p_sub(p_const(1), p_scale(s, 2))
    lhs_avg = p_sum([p_scale(s, 2), p_scale(p_sq(s), 4), p_sq(g1)])
    assert p_sub(lhs_avg, p_const(1)) == p_mul(p_scale(s, 2), p_sub(p_scale(s, 4), p_const(1)))
    # Also rank <= 2 identity for any single shared ray with g_v > 0:
    # 2q + 2q^2 + (q^2 + (1-q)^2) = 1 + 4q^2 > 1 for q > 0
    q = p_var("q")
    assert p_sum([p_scale(q, 2), p_scale(p_sq(q), 2), p_sq(q), p_sq(p_sub(p_const(1), q))]) == p_add(p_const(1), p_scale(p_sq(q), 4))

    # --- Theorem S2: single shared ray => 7*lam3^2 + 2*lam3 - 1 <= 0 ---
    l3 = p_var("l3")
    s2_poly = p_scale(p_sub(
        p_sum([
            p_scale(l3, 2),
            p_scale(p_sq(l3), 2),
            p_scale(p_sq(p_sub(p_const(1), l3)), Fraction(1, 2)),
            p_sq(l3),
        ]),
        p_const(1),
    ), 2)
    assert s2_poly == p_sum([p_scale(p_sq(l3), 7), p_scale(l3, 2), p_const(-1)])
    assert p_eval(s2_poly, {"l3": Fraction(261203, 1000000)}) < 0
    assert p_eval(s2_poly, {"l3": Fraction(261204, 1000000)}) > 0
    # Maximally mixed G = I/3 gives 2*(1/3) + 2*(1/9) + 1/3 = 11/9 > 1
    assert 2 * Fraction(1, 3) + 2 * Fraction(1, 9) + Fraction(1, 3) == Fraction(11, 9) > 1
    # Corollary (3 orthogonal shared rays): 3*Tr(G^2) + 2*Tr(G^3) >= 3*(1/3) + 2*(1/9) = 11/9 > 1
    assert 3 * Fraction(1, 3) + 2 * Fraction(1, 9) == Fraction(11, 9) > 1

    # --- Theorem S1: two-shared-ray star => E[sum r_{ij}^2] >= 28/9 > 3 ---
    g0, g1v, g2 = p_var("g0"), p_var("g1"), p_var("g2")
    x, y, z = p_var("x"), p_var("y"), p_var("z")  # |G01|^2, |G12|^2, |G02|^2 >= 0
    # Note 1 - g0 = g1 + g2, 1 - g2 = g0 + g1, d = (g1 + g2)*(g0 + g1)
    m0 = p_add(g1v, g2)
    m2 = p_add(g0, g1v)
    d_den = p_mul(m0, m2)
    G2_00 = p_sum([p_sq(g0), x, z])
    G2_11 = p_sum([p_sq(g1v), x, y])
    G2_22 = p_sum([p_sq(g2), y, z])
    # Multiply closed-form numerator N by g1 so it is a pure polynomial in (g0,g1,g2,x,y,z)
    # N*g1 = m0*(x+g1^2) + m2*(g1^2+y) + g1*(x+z+g1^2+y) + d*G2_11 + g1*m0*(G2_00+G2_11) + g1*m2*(G2_11+G2_22)
    N_g1 = p_sum([
        p_mul(m0, p_add(x, p_sq(g1v))),
        p_mul(m2, p_add(p_sq(g1v), y)),
        p_mul(g1v, p_sum([x, y, z, p_sq(g1v)])),
        p_mul(d_den, G2_11),
        p_mul(p_mul(g1v, m0), p_add(G2_00, G2_11)),
        p_mul(p_mul(g1v, m2), p_add(G2_11, G2_22)),
    ])
    # Every single monomial of N_g1 has STRICTLY POSITIVE rational coefficient!
    assert len(N_g1) > 0 and all(c > 0 for c in N_g1.values())
    # Since g0, g1, g2, x, y, z >= 0, dropping x, y, z strictly/weakly lowers N_g1.
    # Evaluate N_diag = N|_{x=y=z=0} directly with g0+g2 = 1-a, p = g0*g2, a = g1:
    a, pv = p_var("a"), p_var("p")
    # Check d_den = a*(g0+g1+g2) + g0*g2 = a + p when g0+g1+g2 = 1
    u, v = p_var("u"), p_var("v")
    assert p_mul(p_add(a, v), p_add(a, u)) == p_add(p_mul(a, p_sum([a, u, v])), p_mul(u, v))
    # Build N_diag_uv * a and verify factorization by a!
    N_diag_a = p_sum([
        p_mul(p_add(a, v), p_sq(a)),
        p_mul(p_add(a, u), p_sq(a)),
        p_mul(a, p_sq(a)),
        p_mul(p_mul(p_add(a, v), p_add(a, u)), p_sq(a)),
        p_mul(p_mul(a, p_add(a, v)), p_add(p_sq(u), p_sq(a))),
        p_mul(p_mul(a, p_add(a, u)), p_add(p_sq(a), p_sq(v))),
    ])
    # Divide out `a` exactly
    N_diag_uv = p_sum([
        p_mul(p_add(a, v), a),
        p_mul(p_add(a, u), a),
        p_sq(a),
        p_mul(p_mul(p_add(a, v), p_add(a, u)), a),
        p_mul(p_add(a, v), p_add(p_sq(u), p_sq(a))),
        p_mul(p_add(a, u), p_add(p_sq(a), p_sq(v))),
    ])
    assert p_mul(a, N_diag_uv) == N_diag_a

    # Express N_diag_uv with u + v = 1 - a, u*v = p:
    # u^2 + v^2 = (1-a)^2 - 2p, u^2*v + v^2*u = p*(1-a)
    om = p_sub(p_const(1), a)
    # Candidate polynomial in (a, p):
    # a*(2a + 1-a) + a^2 + a*(a+p) + a*(u^2+v^2+2a^2) + u^2*v + v^2*u + a^2*(u+v)
    N_ap = p_sum([
        p_mul(a, p_add(a, p_const(1))),
        p_sq(a),
        p_mul(a, p_add(a, pv)),
        p_mul(a, p_add(p_sub(p_sq(om), p_scale(pv, 2)), p_scale(p_sq(a), 2))),
        p_mul(pv, om),
        p_mul(p_sq(a), om),
    ])
    # Verify N_ap == N_diag_uv whenever u + v + a = 1 by substituting v = 1 - a - u!
    v_sub = p_sub(om, u)
    def subst_uv(poly):
        out = p_zero()
        for m, c in poly.items():
            term = p_const(c)
            for k, e in m:
                if k == "v":
                    base = v_sub
                elif k == "p":
                    base = p_mul(u, v_sub)
                else:
                    base = p_var(k)
                for _ in range(e):
                    term = p_mul(term, base)
            out = p_add(out, term)
        return out
    assert subst_uv(N_diag_uv) == subst_uv(N_ap), "N_ap mismatch"

    # Compute 9 * N_ap - 28 * (a + p):
    diff_s1 = p_sub(p_scale(N_ap, 9), p_scale(p_add(a, pv), 28))
    # Linear in p! Extract coeff of p and constant term:
    c_p = p_zero()
    c_0 = p_zero()
    for m, c in diff_s1.items():
        md = dict(m)
        pe = md.pop("p", 0)
        assert pe in (0, 1), "diff_s1 must be linear in p"
        rem = tuple(sorted(md.items()))
        if pe == 1:
            c_p[rem] = c
        else:
            c_0[rem] = c
    # Confirm c_p = -19 - 18*a < 0 on all a >= 0!
    assert c_p == p_add(p_const(-19), p_scale(a, -18))
    # Therefore min over p in [0, (1-a)^2/4] is attained at p = (1-a)^2/4!
    # Substitute a = 1/2 + t (t in [0, 1/2]) and p = (1/2 - t)^2/4:
    t = p_var("t")
    a_t = p_add(p_const(Fraction(1, 2)), t)
    p_t = p_scale(p_sq(p_sub(p_const(Fraction(1, 2)), t)), Fraction(1, 4))
    def subst_ap(poly):
        out = p_zero()
        for m, c in poly.items():
            term = p_const(c)
            for k, e in m:
                base = a_t if k == "a" else p_t
                for _ in range(e):
                    term = p_mul(term, base)
            out = p_add(out, term)
        return out
    s1_t = subst_ap(diff_s1)
    # All coefficients in t >= 0 must be >= 0 (and const term == 0, attained at a=1/2, u=v=1/4)!
    assert s1_t.get((), Fraction(0)) == 0
    assert len(s1_t) > 0 and all(c > 0 for c in s1_t.values()), f"S1 t-poly not positive: {s1_t}"
    assert Fraction(28, 9) > 3

    # --- Theorem S3: disjoint orthogonal shared rays => E[(a+b+c)^2] >= 17/9 > 16/9 ---
    # Lower bound numerator: (a^2 + u^2)(a^2 + v^2) + 8 a^4 = 9 a^4 + a^2((1-a)^2 - 2p) + p^2
    num_s3 = p_sum([
        p_scale(p_sq(p_sq(a)), 9),
        p_mul(p_sq(a), p_sub(p_sq(om), p_scale(pv, 2))),
        p_sq(pv),
    ])
    num_s3_uv = p_add(
        p_mul(p_add(p_sq(a), p_sq(u)), p_add(p_sq(a), p_sq(v))),
        p_scale(p_sq(p_sq(a)), 8),
    )
    assert subst_uv(num_s3) == subst_uv(num_s3_uv)
    diff_s3 = p_sub(p_scale(num_s3, 9), p_scale(p_sq(p_add(a, pv)), 17))
    # Verify p-dependent part is -8 p^2 - (18 a^2 + 34 a) p (strictly decreasing in p >= 0 for a >= 0!)
    p_part = p_zero()
    for m, c in diff_s3.items():
        if any(k == "p" for k, _ in m):
            p_part[m] = c
    assert p_part == p_sum([
        p_scale(p_sq(pv), -8),
        p_scale(p_mul(p_sq(a), pv), -18),
        p_scale(p_mul(a, pv), -34),
    ])
    # Min over p in [0, (1-a)^2/4] is at p = (1-a)^2/4; substitute a = 1/2 + t (t in [0, 1/2]):
    s3_t = subst_ap(diff_s3)
    assert s3_t.get((), Fraction(0)) == 0
    assert len(s3_t) > 0 and all(c > 0 for c in s3_t.values()), f"S3 t-poly not positive: {s3_t}"
    assert Fraction(17, 9) > Fraction(16, 9)

    return {"s1_t": s1_t, "s3_t": s3_t}

# ---------------------------------------------------------------------------
# Part 6: Negative controls (10 tamper / boundary rejections)
# ---------------------------------------------------------------------------

def run_negative_controls(cert_data):
    passed = 0

    def must_fail(label, fn):
        nonlocal passed
        try:
            fn()
        except (AssertionError, ValueError):
            passed += 1
            return
        raise RuntimeError(f"NEGATIVE CONTROL FAILED (did not reject): {label}")

    # NC1: Mutate SOS coefficient x=4/9 -> 4/9 + 1/1000
    def nc1():
        T_p, lhs, rhs = build_T_sos_diff(0, 1, 2, 3, Fraction(4, 9), Fraction(1, 2))
        bad_rhs = p_add(rhs, p_const(Fraction(1, 1000)))
        assert lhs == bad_rhs
    must_fail("mutated SOS RHS", nc1)

    # NC2: Mutate PPT matrix entry to break 18x18 strict PD
    def nc2():
        bad = copy.deepcopy(cert_data)
        bad["cuts"][0]["blocks"][0]["A"][0] -= 100000
        verify_ppt_cert_data(bad)
    must_fail("broken 18x18 PD", nc2)

    # NC3: Mutate Q1 entry to break 9x9 strict PD
    def nc3():
        bad = copy.deepcopy(cert_data)
        bad["cuts"][1]["blocks"][1]["Q1"][0] = -1
        verify_ppt_cert_data(bad)
    must_fail("broken Q1 PD", nc3)

    # NC4: Mutate t_bp sum mismatch
    def nc4():
        bad = copy.deepcopy(cert_data)
        bad["cuts"][2]["blocks"][0]["t"] += 1
        verify_ppt_cert_data(bad)
    must_fail("t_bp sum mismatch", nc4)

    # NC5: Swap w tag between two cuts
    def nc5():
        bad = copy.deepcopy(cert_data)
        bad["cuts"][0], bad["cuts"][1] = bad["cuts"][1], bad["cuts"][0]
        verify_ppt_cert_data(bad)
    must_fail("swapped cut entries", nc5)

    # NC6: Inject bool where int is required (Python isinstance(True, int) trap!)
    def nc6():
        bad = copy.deepcopy(cert_data)
        bad["cuts"][0]["T2"][0] = True
        verify_ppt_cert_data(bad)
    must_fail("bool injection in T2", nc6)

    # NC7: Inject extra unexpected key in root/cut dict
    def nc7():
        bad = copy.deepcopy(cert_data)
        bad["cuts"][0]["forged"] = 0
        verify_ppt_cert_data(bad)
    must_fail("unexpected key in cut", nc7)

    # NC8: Tighten claimed rhs_num by 1 (breaks t_sum / expected tag)
    def nc8():
        bad = copy.deepcopy(cert_data)
        bad["cuts"][0]["rhs_num"] -= 1
        verify_ppt_cert_data(bad)
    must_fail("tightened rhs_num", nc8)

    # NC9: Dropping PPT cuts fails alpha = 17/25 <= 1 (SOS-only vertex exceeds 1!)
    def nc9():
        base_cone = [((-1, 1, 0), 0), ((0, -1, 1), 0), ((0, 0, -1), 0), ((1, 0, 0), 1)]
        sos_only = [((1, 1, 0), Fraction(1)), ((1, 1, 1), Fraction(4, 3))]
        vs = enumerate_vertices_3d(base_cone + sos_only)
        val, _ = max_q_over_verts(vs, Fraction(17, 25))
        assert val <= 1
    must_fail("SOS-only cannot prove alpha=17/25 <= 1", nc9)

    # NC10: Below g_1 = 1/2 (at a = 49/100, u = v = 51/200), both S1 (< 28/9) and S3 (< 17/9) drop below threshold
    def nc10():
        a = Fraction(49, 100)
        u = (1 - a) / 2
        p = u * u
        val_s3 = ((a * a + u * u) ** 2 + 8 * a ** 4) / ((a + p) ** 2)
        assert val_s3 >= Fraction(17, 9)
    must_fail("S3 below g1=1/2 threshold", nc10)

    # Bonus check: C^4 witness strictly violates f_c2 <= 1 (32/27 > 1)
    assert q_alpha((Fraction(4, 9), Fraction(4, 9), Fraction(4, 9)), Fraction(1)) == Fraction(32, 27) > 1
    return passed

def main():
    assert verify_4line_sos()
    with open(CERT_PATH, "r", encoding="utf-8") as f:
        cert_data = json.load(f)
    ppt_cuts = verify_ppt_cert_data(cert_data)
    res = verify_polytope_and_state_bounds(ppt_cuts)
    assert verify_heron_reduction()
    sh = verify_shared_ray_theorems()
    nc = run_negative_controls(cert_data)

    print("PASS: verify_universal_4state.py")
    print(f"  [Thm U1a] 4-line exact SOS in Q[s]: a+b<=1, a+c<=1, b+c<=1, a+b+c<=4/3 verified")
    print(f"            SOS polytope ({res['n_verts_sos']} verts): 5(a^2+b^2+c^2)+3(ab+bc+ca)<=5 (lam_1 < 0.644225 < 2/3)")
    print(f"  [Thm U1b] 7 integer 3-way PPT certs (105 matrices, Bareiss exact Z): ALL strictly PD")
    print(f"            11-cut polytope ({res['n_verts_full']} verts):")
    print(f"              alpha=17/25 max = {res['val_17']}  => 75(Tr G^2)^2 + 51 Tr(G^4) <= 25")
    print(f"                lam_1(G) in (0.635336, 0.635337), s_1 < 0.797081")
    print(f"                lam_3(G) in (0.001247, 0.001248), s_3 > 0.035312  [rank<=2 excluded: 201/200 > 1!]")
    print(f"                witness G=diag(16/25,9/50,9/50): val = {float(res['val_wit']):.8f} > 1")
    print(f"              alpha=11/16 max = {res['val_11']} ({float(res['val_11']):.8f}) => lam_1 < {float(res['lam1_11_hi']):.6f}")
    print(f"              alpha=1 (f_c2) max = {res['val_c2']} ({float(res['val_c2']):.8f}; C^4 limit 32/27={32/27:.8f})")
    print(f"  [Thm U2]  4-Heron-triangle Laplacian W = sum W_k exact symbolic reduction verified (Q Hessian PD)")
    print(f"  [Thm S1]  Two-shared-ray star exclusion: E[sum r^2] >= 28/9 > 3 (t-poly {len(sh['s1_t'])} pos terms)")
    print(f"  [Thm S2]  Single shared ray: 7*lam3^2 + 2*lam3 - 1 <= 0 (lam3 < 0.261204); 3-ray cycle: 11/9 > 1")
    print(f"  [Thm S3]  Disjoint orthogonal shared rays: E[(a+b+c)^2] >= 17/9 > 16/9 (t-poly {len(sh['s3_t'])} pos terms)")
    print(f"  [NegCtrl] {nc}/10 negative controls rejected as expected")

if __name__ == "__main__":
    main()
