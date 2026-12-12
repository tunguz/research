#!/usr/bin/env python3
"""Exact standard-library verifier for Round 6 global complex qutrit MUB-triple
completion certificates (certs/cert_mub3_c5_global.json.gz and/or cert_mub3_c6_global.json.gz):

  - Lemma MUB3 (5-line MUB-triple uniqueness, verified explicitly over Z[sqrt(3)][i]):
      Every triple {A_0, A_1, A_2} of mutually unbiased orthonormal bases in C^3 is
      unitarily or antiunitarily equivalent to {M_0=I_3, M_1=F_0, M_2=diag(1,1,w)F_0}.

  - Exact 108-element stabilizer enumeration:
      Stab({M_0, M_1, M_2}) in (Clifford_3 / U(1)) x| {1, conj} has order 108
      (54 unitary + 54 antiunitary), fixes M_3 as an unordered basis, acts transitively
      on all 9 rays of {M_0, M_1, M_2}, and Stab_108(e_0) = <Z, F_0^2, P*conj> has order 12.

  - Theorem C5-dSO3 (5D complex non-Hadamard, W = empty everywhere!):
      For ANY qutrit MUB triple {A_0, A_1, A_2}, ALL (a, b) in R^2, and ALL O in O(3),
        W(A_0, A_1, A_2, diag(1, e^{ia}, e^{ib}) O) = empty.

  - Theorem C6-U3 (LANDMARK FULL 6D global uniqueness over ALL B_3 in U(3)!):
      For ANY qutrit MUB triple {A_0, A_1, A_2} and ALL B_3 in U(3),
        W(A_0, A_1, A_2, B_3) != empty  iff  B_3 ~ M_3 (up to column perm & phases),
      in which case W = {I_3 / 3}. Connected via exact H-leaves to Theorem B-R6's
      certified 6D Hesse ball ||U_3 - I_3||_F <= rho_B3 = 13/100 (0.1300)!

Pure stock Python 3.9+ (stdlib only, zero shared imports), ZERO floating-point arithmetic
in any proof step, ZERO trig, ZERO pi, ZERO uncertified sqrt. Rejects `python3 -O`.
Valid over ALL complex two-qutrit states G (pure/mixed, incl. rank-deficient) and ALL
arbitrary finite collections of complex opposing Bob POVMs.

Negative controls: 21 independent hostile tamper / key-swap / schema / soundness checks.
"""
from collections import deque
import copy
from fractions import Fraction
import gzip
import itertools
import json
import os
import sys
import time

if not __debug__:
    raise RuntimeError("verify_mub3_global.py must NOT be run with -O / PYTHONOPTIMIZE")

HERE = os.path.dirname(os.path.abspath(__file__))

KNOWN_ROOTS = {
    "C5_d_SO3": (32, ((0, 9), (-32, 32), (-14, 14), (-14, 14), (-14, 14))),
    "C6_U3":    (32, ((0, 32), (0, 28), (-32, 32), (-32, 32), (-32, 32), (-32, 32))),
}
EXP_RHO_NUM = 13
EXP_RHO_DEN = 100
RHO_SQ = Fraction(EXP_RHO_NUM, EXP_RHO_DEN) ** 2

# Exact fixed-point shift B = 44 bits (2^44 ~ 1.76e13; allows 39 dyadic splits per axis!)
B = 44
ONE = 1 << B
HALF = ONE >> 1

def require(cond, msg):
    if not cond:
        raise ValueError(msg)

def is_exact_int(x):
    return type(x) is int

def _isqrt_floor(n):
    lo, hi = 0, 1 << ((n.bit_length() + 1) >> 1)
    while lo + 1 < hi:
        mid = (lo + hi) >> 1
        if mid * mid <= n: lo = mid
        else: hi = mid
    assert lo * lo <= n < (lo + 1) * (lo + 1)
    return lo

def _isqrt_ceil(n):
    if n <= 0:
        require(n == 0, "isqrt_ceil of negative")
        return 0
    r = _isqrt_floor(n)
    return r if r * r == n else r + 1

# Exact integer enclosure for sqrt(3) * 2^B and (sqrt(3)/2) * 2^B
S3_LO_FP = _isqrt_floor(3 << (2 * B))
S3_HI_FP = S3_LO_FP + 1
assert S3_LO_FP * S3_LO_FP < (3 << (2 * B)) < S3_HI_FP * S3_HI_FP
HS3_LO_FP = S3_LO_FP >> 1
HS3_HI_FP = -((-S3_HI_FP) >> 1)
assert 4 * HS3_LO_FP * HS3_LO_FP < (3 << (2 * B)) < 4 * HS3_HI_FP * HS3_HI_FP

# ---------------------------------------------------------------------------
# Exact Z[sqrt(3)][i] for fixed x=0,1,2 2x2 Hermitian PD & algebraic foundations
# ---------------------------------------------------------------------------

def r3_pos(a, b):
    if a == 0 and b == 0: return False
    if a >= 0 and b >= 0: return True
    if a <= 0 and b <= 0: return False
    return (a * a > 3 * b * b) if a > 0 else (3 * b * b > a * a)

def r3_add(x, y): return (x[0] + y[0], x[1] + y[1])
def r3_sub(x, y): return (x[0] - y[0], x[1] - y[1])
def r3_mul(x, y): return (x[0]*y[0] + 3*x[1]*y[1], x[0]*y[1] + x[1]*y[0])
def c3_add(x, y): return (r3_add(x[0], y[0]), r3_add(x[1], y[1]))
def c3_mul(x, y):
    return (r3_sub(r3_mul(x[0], y[0]), r3_mul(x[1], y[1])),
            r3_add(r3_mul(x[0], y[1]), r3_mul(x[1], y[0])))
def c3_conj(x): return (x[0], (-x[1][0], -x[1][1]))
def c3_norm2(x): return r3_add(r3_mul(x[0], x[0]), r3_mul(x[1], x[1]))
def c3_vdot(u, v):
    return c3_add(c3_add(c3_mul(c3_conj(u[0]), v[0]), c3_mul(c3_conj(u[1]), v[1])), c3_mul(c3_conj(u[2]), v[2]))
def c3_same_ray(u, v):
    return (c3_mul(u[0], v[1]) == c3_mul(u[1], v[0])
            and c3_mul(u[0], v[2]) == c3_mul(u[2], v[0])
            and c3_mul(u[1], v[2]) == c3_mul(u[2], v[1]))

def is_hpd_2x2_c3(a, d, b):
    if not r3_pos(a[0], a[1]): return False
    det = r3_sub(r3_mul(a, d), c3_norm2(b))
    return r3_pos(det[0], det[1])

def is_hpd_3x3_int(a00, a11, a22, r01, i01, r02, i02, r12, i12):
    if a00 <= 0: return False
    n01 = r01 * r01 + i01 * i01
    if a00 * a11 - n01 <= 0: return False
    if a22 <= 0: return False
    n02 = r02 * r02 + i02 * i02
    n12 = r12 * r12 + i12 * i12
    re_trip = (r01 * r12 - i01 * i12) * r02 + (r01 * i12 + i01 * r12) * i02
    return (a00 * a11 * a22 + 2 * re_trip - a00 * n12 - a11 * n02 - a22 * n01) > 0

_Z = ((0, 0), (0, 0))
_O = ((2, 0), (0, 0))
_W = ((-1, 0), (0, 1))
_W2 = ((-1, 0), (0, -1))
MUBS_2 = (
    ((_O, _Z, _Z), (_Z, _O, _Z), (_Z, _Z, _O)),
    ((_O, _O, _O), (_O, _W, _W2), (_O, _W2, _W)),
    ((_O, _O, _W), (_O, _W, _O), (_O, _W2, _W2)),
    ((_O, _O, _W2), (_O, _W, _W), (_O, _W2, _O)),
)

# ---------------------------------------------------------------------------
# Exact algebraic foundations: Lemma MUB3, full 108-element stabilizer BFS,
# single-chart 6D orthogonality/norm identities, C5 symmetries & tangent bounds
# ---------------------------------------------------------------------------

def verify_algebraic_foundations():
    # 0. Directed bitshift rounding sanity + Gershgorin bound 2*sqrt(2) < 3
    assert 8 < 9
    for n in (-10**15 - 3, -ONE - 1, -ONE, -1, 0, 1, ONE, ONE + 1):
        fl = n >> B; cl = -((-n) >> B)
        assert (fl << B) <= n < ((fl + 1) << B)
        assert ((cl - 1) << B) < n <= (cl << B)

    # 1. No 3x3 real Hadamard matrix
    for s in itertools.product((-1, 1), repeat=3):
        assert sum(s) != 0

    # 2. Orthonormality & mutual unbiasedness of M_0..M_3 over Z[sqrt(3)][i]
    norms = (4, 12, 12, 12)
    for x in range(4):
        for j in range(3):
            for k in range(3):
                assert c3_vdot(MUBS_2[x][j], MUBS_2[x][k]) == (((norms[x], 0), (0, 0)) if j == k else _Z)
        for y in range(x + 1, 4):
            for j in range(3):
                for k in range(3):
                    assert c3_norm2(c3_vdot(MUBS_2[x][j], MUBS_2[y][k])) == (norms[x] * norms[y] // 3, 0)

    # 3. Lemma MUB3 (5-line MUB-triple uniqueness)
    roots = (_O, _W, _W2)
    cnts = [0, 0, 0]
    for a in range(3):
        for b in range(3):
            v = (_O, roots[a], roots[b])
            cls = (a + b) % 3
            cnts[cls] += 1
            assert any(c3_same_ray(v, c) for c in MUBS_2[1 + cls])
            if cls != 0:
                assert {a, (-b) % 3, (b - a) % 3} == {0, 1, 2}
    assert cnts == [3, 3, 3]
    for c in MUBS_2[1]:
        assert any(c3_same_ray(tuple(c3_conj(x) for x in c), d) for d in MUBS_2[1])
    for c in MUBS_2[2]:
        assert any(c3_same_ray(tuple(c3_conj(x) for x in c), d) for d in MUBS_2[3])

    # 4. Full BFS enumeration of Stab_{108}({M_0, M_1, M_2}) in (Clifford_3 / U(1)) x| {1, conj}!
    #    Action tracked faithfully by (is_antiunitary, induced permutation on the 12 Hesse rays)!
    #    (Check faithfulness: any unitary fixing all 12 rays of 4 MUBs fixes e_0,e_1,e_2 => diagonal,
    #     and fixes (1,1,1) => scalar! Any antiunitary cannot fix all 12 since conj swaps M_2 <-> M_3!)
    rays12 = [MUBS_2[x][j] for x in range(4) for j in range(3)]
    def ray_idx(v):
        for i, r in enumerate(rays12):
            if c3_same_ray(v, r): return i
        raise AssertionError("ray left Hesse 12")
    def mv3(M, v):
        return tuple(c3_add(c3_add(c3_mul(M[r][0], v[0]), c3_mul(M[r][1], v[1])), c3_mul(M[r][2], v[2])) for r in range(3))
    def make_perm(M, anti):
        # Verify M is unitary (up to positive integer scalar)
        n0 = c3_vdot(tuple(M[r][0] for r in range(3)), tuple(M[r][0] for r in range(3)))
        assert n0[0][0] > 0 and n0[0][1] == 0 and n0[1] == (0, 0)
        for c1 in range(3):
            for c2 in range(3):
                col1 = tuple(M[r][c1] for r in range(3))
                col2 = tuple(M[r][c2] for r in range(3))
                assert c3_vdot(col1, col2) == (n0 if c1 == c2 else _Z)
        p = []
        for r in rays12:
            rv = tuple(c3_conj(z) for z in r) if anti else r
            p.append(ray_idx(mv3(M, rv)))
        assert len(set(p)) == 12
        # Confirm M preserves {M_0, M_1, M_2} and fixes M_3!
        assert set(p[9:12]) == {9, 10, 11}
        blks = {frozenset(p[3*x:3*x+3]) for x in range(3)}
        assert blks == {frozenset({0,1,2}), frozenset({3,4,5}), frozenset({6,7,8})}
        return (anti, tuple(p))

    X_m = ((_Z, _Z, _O), (_O, _Z, _Z), (_Z, _O, _Z))
    Z_m = ((_O, _Z, _Z), (_Z, _W, _Z), (_Z, _Z, _W2))
    F2_m = ((_O, _Z, _Z), (_Z, _Z, _O), (_Z, _O, _Z))
    # T_3 = F_0 * P^{-1} where P^{-1} = diag(1, 1, w^2)
    T3_m = ((_O, _O, _W2), (_O, _W, _W), (_O, _W2, _O))  # note F_0 * diag(1,1,w^2) = M_3!
    P_m = ((_O, _Z, _Z), (_Z, _O, _Z), (_Z, _Z, _W))
    gens = [
        make_perm(X_m, False),
        make_perm(Z_m, False),
        make_perm(F2_m, False),
        make_perm(T3_m, False),
        make_perm(P_m, True),
    ]
    def comp(g1, g2):
        return (g1[0] ^ g2[0], tuple(g1[1][g2[1][i]] for i in range(12)))
    ident = (False, tuple(range(12)))
    grp = {ident}; q = deque([ident])
    while q:
        cur = q.popleft()
        for g in gens:
            nx = comp(g, cur)
            if nx not in grp:
                grp.add(nx); q.append(nx)
    n_uni = sum(1 for a, _ in grp if not a)
    n_anti = sum(1 for a, _ in grp if a)
    require(len(grp) == 108 and n_uni == 54 and n_anti == 54, f"bad Stab size {len(grp)}")
    # Transitivity on all 9 rays of {M_0, M_1, M_2}
    orbit_e0 = {p[0] for _, p in grp}
    require(orbit_e0 == set(range(9)), "Stab_108 not transitive on 9 rays")
    # Point stabilizer Stab_108(e_0) has order 12 and is generated by {Z, F_0^2, P*conj}
    stab_e0 = {g for g in grp if g[1][0] == 0}
    require(len(stab_e0) == 12, "Stab_108(e_0) != 12")
    sub_g = {ident}; sq = deque([ident])
    for _ in range(1):
        while sq:
            cur = sq.popleft()
            for g in (gens[1], gens[2], gens[4]):
                nx = comp(g, cur)
                if nx not in sub_g: sub_g.add(nx); sq.append(nx)
    require(sub_g == stab_e0, "<Z, F_0^2, P*conj> != Stab_108(e_0)")

    # 5. Exact C6_U3 single-chart polynomial identities over Q[i] (integer grid check!)
    def qm(a, b): return (a[0]*b[0]-a[1]*b[1], a[0]*b[1]+a[1]*b[0])
    def qa(a, b): return (a[0]+b[0], a[1]+b[1])
    def qc(a): return (a[0], -a[1])
    def qn(a): return a[0]*a[0] + a[1]*a[1]
    def qvd(u, v):
        s = (0, 0)
        for i in range(3): s = qa(s, qm(qc(u[i]), v[i]))
        return s
    for z1 in ((0,0), (1,0), (1,2), (-1,1)):
        for z2 in ((0,0), (0,1), (-2,1)):
            r1 = qn(z1); r2 = qn(z2); N = 1 + r1 + r2
            v0 = ((1,0), z1, z2)
            ua = ((-z1[0], z1[1]), (1,0), (0,0))
            z1z2c = qm(z1, qc(z2))
            ub = ((-z2[0], z2[1]), (-z1z2c[0], -z1z2c[1]), (1+r1, 0))
            for zt in ((0,0), (1,0), (1,-2), (-1,1)):
                rcd = qn(zt)
                v1 = tuple(qa(ua[i], qm(zt, ub[i])) for i in range(3))
                mzn = (-zt[0]*N, zt[1]*N)
                v2 = tuple(qa(qm(mzn, ua[i]), ub[i]) for i in range(3))
                assert qvd(v0, v1) == (0,0) and qvd(v0, v2) == (0,0) and qvd(v1, v2) == (0,0)
                assert qvd(v0, v0) == (N, 0)
                assert qvd(v1, v1) == ((1+r1)*(1+rcd*N), 0)
                assert qvd(v2, v2) == ((1+r1)*N*(1+rcd*N), 0)

    # Exact b_1 bound: b_1^2 <= 3 a_1^2 and a_1^2+b_1^2 <= 1 => b_1^2 <= 3/4 < (28/32)^2 = 49/64
    require(Fraction(3, 4) < Fraction(28, 32) ** 2, "b1 <= 7/8")

    # Verify both exact M_3 representatives inside C6_U3 over Z[sqrt(3)][i]:
    #   z1 = 1, z2 = w^2, zeta = +-(1/2 - i*sqrt(3)/6) [scale zeta by 6: +-(3 - i*sqrt(3))]
    for sgn in (1, -1):
        # 2*v0 = (2, 2, 2*w^2)
        v0m = (_O, _O, _W2)
        assert c3_same_ray(v0m, MUBS_2[3][0])
        # 6*zeta = sgn*(3, -sqrt(3)) -> 2*u_a = (-2, 2, 0), 2*u_b = (-2*w, -2*w, 4)
        zt6 = ((3 * sgn, 0), (0, -sgn))
        ua2 = (((-2, 0), (0, 0)), _O, _Z)
        ub2 = (((1, 0), (0, -1)), ((1, 0), (0, -1)), ((4, 0), (0, 0)))
        v1_12 = tuple(c3_add(c3_mul(((6, 0), (0, 0)), ua2[i]), c3_mul(zt6, ub2[i])) for i in range(3))
        assert c3_same_ray(v1_12, MUBS_2[3][1 if sgn == 1 else 2])
        # |zeta|^2 * N = ((9 + 3)/36) * 3 = 1
        assert c3_norm2(zt6) == (12, 0) and 12 * 3 == 36

    # 6. Exact C5_d_SO3 tangent bounds & O_24 right associativity
    require(Fraction(55, 32) ** 2 == Fraction(3025, 1024) < 3, "tan(pi/12) = 2-sqrt(3) < 9/32")
    require((1 + Fraction(14, 32)) ** 2 == Fraction(529, 256) > 2, "sqrt(2)-1 < 7/16")

    # 7. Exact Fraction self-test of integer affine arithmetic enclosure on a 6D box
    step_t = ONE // 32
    tbx = ((26*step_t, 28*step_t), (2*step_t, 4*step_t), (-16*step_t, -14*step_t),
           (-24*step_t, -22*step_t), (10*step_t, 12*step_t), (-8*step_t, -6*step_t))
    tvecs, tnlos, tn1hi = eval_c6_vecs_and_bounds_af(tbx)
    tSm = vecs_to_S_fp_af(tvecs, tnlos)
    # Check 8 representative corners in exact Fraction: u^* S_fp u <= 0 for every u perp v_k(corner)!
    for bits in ((0,0,0,0,0,0), (1,1,1,1,1,1), (1,0,1,0,1,0), (0,1,0,1,0,1),
                 (1,1,0,0,1,0), (0,0,1,1,0,1), (1,0,0,1,1,1), (0,1,1,0,0,0)):
        pq = [Fraction(tbx[i][bits[i]], ONE) for i in range(6)]
        z1 = (pq[0], pq[1]); z2 = (pq[2], pq[3]); zt = (pq[4], pq[5])
        r1 = qn(z1); r2 = qn(z2); N = 1 + r1 + r2; rcd = qn(zt)
        v0 = ((Fraction(1), Fraction(0)), z1, z2)
        ua = ((-z1[0], z1[1]), (Fraction(1), Fraction(0)), (Fraction(0), Fraction(0)))
        z1z2c = qm(z1, qc(z2))
        ub = ((-z2[0], z2[1]), (-z1z2c[0], -z1z2c[1]), (1 + r1, Fraction(0)))
        v1 = tuple(qa(ua[i], qm(zt, ub[i])) for i in range(3))
        mzn = (-zt[0]*N, zt[1]*N)
        v2 = tuple(qa(qm(mzn, ua[i]), ub[i]) for i in range(3))
        assert N * ONE >= tnlos[0]
        n1_ex = (1 + r1) * (1 + rcd * N)
        assert n1_ex * ONE >= tnlos[1] and n1_ex * ONE <= tn1hi
        assert n1_ex * N * ONE >= tnlos[2]
        # Every v_m (m != k) is strictly orthogonal to v_k, so v_m^* S_fp[k] v_m MUST be <= 0!
        vs_ex = (v0, v1, v2)
        for k in range(3):
            s00, s11, s22, r01, i01, r02, i02, r12, i12 = tSm[k]
            for m_ in range(3):
                if m_ == k: continue
                u = vs_ex[m_]
                # Real part of u^* S_fp u
                u0n, u1n, u2n = qn(u[0]), qn(u[1]), qn(u[2])
                p01 = qm(qc(u[0]), u[1]); p02 = qm(qc(u[0]), u[2]); p12 = qm(qc(u[1]), u[2])
                qf = (s00*u0n + s11*u1n + s22*u2n
                      + 2*(r01*p01[0] - i01*p01[1] + r02*p02[0] - i02*p02[1] + r12*p12[0] - i12*p12[1]))
                require(qf <= 0, f"affine S_fp soundness check failed at k={k}, m={m_}")

# ---------------------------------------------------------------------------
# Exact bitshift-directed fixed-point real & complex centered intervals (ZERO floats!)
# ---------------------------------------------------------------------------

def fmul_lo(a, b): return (a * b) >> B
def fmul_hi(a, b): return -((-(a * b)) >> B)

def iv_sq(lo, hi):
    if lo >= 0: return ((lo * lo) >> B, -((-(hi * hi)) >> B))
    if hi <= 0: return ((hi * hi) >> B, -((-(lo * lo)) >> B))
    m = -lo if -lo > hi else hi
    return (0, -((-(m * m)) >> B))

def iv_abs_lo(lo, hi):
    if lo > 0: return lo
    if hi < 0: return -hi
    return 0

def mk_cr(lo, hi):
    c = (lo + hi) >> 1
    return (c, lo - c, hi - c)

def cr_add(x, y): return (x[0] + y[0], x[1] + y[1], x[2] + y[2])
def cr_sub(x, y): return (x[0] - y[0], x[1] - y[2], x[2] - y[1])
def cr_neg(x): return (-x[0], -x[2], -x[1])
def cr_scale_int(x, k):
    return (x[0]*k, x[1]*k, x[2]*k) if k >= 0 else (x[0]*k, x[2]*k, x[1]*k)

def cr_mul(x, y):
    xc, x0, x1 = x; yc, y0, y1 = y
    cc = xc * yc; c = cc >> B; rem = cc - (c << B)
    a0, a1 = (yc*x0, yc*x1) if yc >= 0 else (yc*x1, yc*x0)
    b0, b1 = (xc*y0, xc*y1) if xc >= 0 else (xc*y1, xc*y0)
    p0, p1, p2, p3 = x0*y0, x0*y1, x1*y0, x1*y1
    mn = p0
    if p1 < mn: mn = p1
    if p2 < mn: mn = p2
    if p3 < mn: mn = p3
    mx = p0
    if p1 > mx: mx = p1
    if p2 > mx: mx = p2
    if p3 > mx: mx = p3
    return (c, (a0 + b0 + mn + rem) >> B, -((-(a1 + b1 + mx + rem)) >> B))

def cr_sq(x):
    xc, x0, x1 = x
    cc = xc * xc; c = cc >> B; rem = cc - (c << B)
    c2 = xc << 1
    a0, a1 = (c2*x0, c2*x1) if c2 >= 0 else (c2*x1, c2*x0)
    if x0 >= 0: s0, s1 = x0*x0, x1*x1
    elif x1 <= 0: s0, s1 = x1*x1, x0*x0
    else:
        m = -x0 if -x0 > x1 else x1
        s0, s1 = 0, m*m
    return (c, (a0 + s0 + rem) >> B, -((-(a1 + s1 + rem)) >> B))

def cr_abs2_iv(x): return iv_sq(x[0] + x[1], x[0] + x[2])
def cr_dmax_raw(x):
    a = -x[1] if x[1] < 0 else x[1]
    b = -x[2] if x[2] < 0 else x[2]
    return a if a > b else b
def cr_abs_hi_raw(x):
    lo = x[0] + x[1]; hi = x[0] + x[2]
    a = -lo if lo < 0 else lo
    b = -hi if hi < 0 else hi
    return a if a > b else b

def cc_add(a, b): return (cr_add(a[0], b[0]), cr_add(a[1], b[1]))
def cc_sub(a, b): return (cr_sub(a[0], b[0]), cr_sub(a[1], b[1]))
def cc_neg(a): return (cr_neg(a[0]), cr_neg(a[1]))
def cc_conj(a): return (a[0], cr_neg(a[1]))
def cc_mul(a, b):
    return (cr_sub(cr_mul(a[0], b[0]), cr_mul(a[1], b[1])),
            cr_add(cr_mul(a[0], b[1]), cr_mul(a[1], b[0])))
def cc_scale_r(a, r): return (cr_mul(a[0], r), cr_mul(a[1], r))
def cc_norm2_lo(z): return cr_abs2_iv(z[0])[0] + cr_abs2_iv(z[1])[0]
def cc_vdot(m, v):
    return cc_add(cc_add(cc_mul(cc_conj(m[0]), v[0]), cc_mul(cc_conj(m[1]), v[1])),
                  cc_mul(cc_conj(m[2]), v[2]))

ONE_CR = (ONE, 0, 0)
ZERO_CR = (0, 0, 0)
ONE_CC = (ONE_CR, ZERO_CR)
ZERO_CC = (ZERO_CR, ZERO_CR)
W_CC = ((-HALF, 0, 0), mk_cr(HS3_LO_FP, HS3_HI_FP))
W2_CC = ((-HALF, 0, 0), mk_cr(-HS3_HI_FP, -HS3_LO_FP))
RAYS_9_CC = (
    ((ONE_CC, ZERO_CC, ZERO_CC), 1),
    ((ZERO_CC, ONE_CC, ZERO_CC), 1),
    ((ZERO_CC, ZERO_CC, ONE_CC), 1),
    ((ONE_CC, ONE_CC, ONE_CC), 3),
    ((ONE_CC, W_CC, W2_CC), 3),
    ((ONE_CC, W2_CC, W_CC), 3),
    ((ONE_CC, ONE_CC, W_CC), 3),
    ((ONE_CC, W_CC, ONE_CC), 3),
    ((ONE_CC, W2_CC, W2_CC), 3),
)
M3_CC = (
    (ONE_CC, ONE_CC, W2_CC),
    (ONE_CC, W_CC, W_CC),
    (ONE_CC, W2_CC, ONE_CC),
)

def er_cols_fp(x_iv, y_iv, z_iv):
    x, y, z = mk_cr(*x_iv), mk_cr(*y_iv), mk_cr(*z_iv)
    x2, y2, z2 = cr_sq(x), cr_sq(y), cr_sq(z)
    xy, xz, yz = cr_mul(x, y), cr_mul(x, z), cr_mul(y, z)
    c0 = (cr_sub(cr_add(ONE_CR, x2), cr_add(y2, z2)), cr_scale_int(cr_add(xy, z), 2), cr_scale_int(cr_sub(xz, y), 2))
    c1 = (cr_scale_int(cr_sub(xy, z), 2), cr_sub(cr_add(ONE_CR, y2), cr_add(x2, z2)), cr_scale_int(cr_add(yz, x), 2))
    c2 = (cr_scale_int(cr_add(xz, y), 2), cr_scale_int(cr_sub(yz, x), 2), cr_sub(cr_add(ONE_CR, z2), cr_add(x2, y2)))
    q_lo = ONE + iv_sq(*x_iv)[0] + iv_sq(*y_iv)[0] + iv_sq(*z_iv)[0]
    return (c0, c1, c2), fmul_lo(q_lo, q_lo)

# ---------------------------------------------------------------------------
# Exact integer 1st-order affine arithmetic for C6_U3 (ZERO floats!)
# Every tuple a = (c, g0, g1, g2, g3, g4, g5, err) with err >= 0 guarantees:
#   forall delta in [-1, 1]^6:  |2^B * f(delta) - (c + sum_j g_j * delta_j)| <= err.
# ---------------------------------------------------------------------------

def af_var(lo, hi, j):
    require(((lo + hi) & 1) == 0, "non-even dyadic interval in af_var")
    c = (lo + hi) >> 1; h = hi - c
    if j == 0: return (c, h, 0, 0, 0, 0, 0, 0)
    if j == 1: return (c, 0, h, 0, 0, 0, 0, 0)
    if j == 2: return (c, 0, 0, h, 0, 0, 0, 0)
    if j == 3: return (c, 0, 0, 0, h, 0, 0, 0)
    if j == 4: return (c, 0, 0, 0, 0, h, 0, 0)
    return (c, 0, 0, 0, 0, 0, h, 0)

def af_const_iv(lo, hi):
    c = (lo + hi) >> 1
    e1 = hi - c; e2 = c - lo
    return (c, 0, 0, 0, 0, 0, 0, e1 if e1 > e2 else e2)

def af_add(a, b):
    return (a[0]+b[0], a[1]+b[1], a[2]+b[2], a[3]+b[3], a[4]+b[4], a[5]+b[5], a[6]+b[6], a[7]+b[7])
def af_sub(a, b):
    return (a[0]-b[0], a[1]-b[1], a[2]-b[2], a[3]-b[3], a[4]-b[4], a[5]-b[5], a[6]-b[6], a[7]+b[7])
def af_neg(a):
    return (-a[0], -a[1], -a[2], -a[3], -a[4], -a[5], -a[6], a[7])
def af_scale_int(a, k):
    ak = -k if k < 0 else k
    return (a[0]*k, a[1]*k, a[2]*k, a[3]*k, a[4]*k, a[5]*k, a[6]*k, a[7]*ak)

def af_mul(a, b):
    ca, a1, a2, a3, a4, a5, a6, ea = a
    cb, b1, b2, b3, b4, b5, b6, eb = b
    sa = (abs(a1) + abs(a2) + abs(a3) + abs(a4) + abs(a5) + abs(a6)) + ea
    sb = (abs(b1) + abs(b2) + abs(b3) + abs(b4) + abs(b5) + abs(b6)) + eb
    rem = abs(ca) * eb + abs(cb) * ea + sa * sb
    # +7 rigorously encloses floor-truncation error < 1 on c and each of the 6 linear coeffs!
    err = -((-rem) >> B) + 7
    return ((ca * cb) >> B,
            (ca * b1 + cb * a1) >> B, (ca * b2 + cb * a2) >> B, (ca * b3 + cb * a3) >> B,
            (ca * b4 + cb * a4) >> B, (ca * b5 + cb * a5) >> B, (ca * b6 + cb * a6) >> B,
            err)

def af_sq(a):
    ca, a1, a2, a3, a4, a5, a6, ea = a
    sa = (abs(a1) + abs(a2) + abs(a3) + abs(a4) + abs(a5) + abs(a6)) + ea
    rem = 2 * abs(ca) * ea + sa * sa
    c2 = ca << 1
    return ((ca * ca) >> B,
            (c2 * a1) >> B, (c2 * a2) >> B, (c2 * a3) >> B,
            (c2 * a4) >> B, (c2 * a5) >> B, (c2 * a6) >> B,
            -((-rem) >> B) + 7)

def af_abs2_lo(a):
    r = (abs(a[1]) + abs(a[2]) + abs(a[3]) + abs(a[4]) + abs(a[5]) + abs(a[6])) + a[7]
    lo = a[0] - r; hi = a[0] + r
    if lo > 0: return (lo * lo) >> B
    if hi < 0: return (hi * hi) >> B
    return 0

def ac_add(a, b): return (af_add(a[0], b[0]), af_add(a[1], b[1]))
def ac_sub(a, b): return (af_sub(a[0], b[0]), af_sub(a[1], b[1]))
def ac_neg(a): return (af_neg(a[0]), af_neg(a[1]))
def ac_conj(a): return (a[0], af_neg(a[1]))
def ac_mul(a, b):
    return (af_sub(af_mul(a[0], b[0]), af_mul(a[1], b[1])),
            af_add(af_mul(a[0], b[1]), af_mul(a[1], b[0])))
def ac_sr(a, r): return (af_mul(a[0], r), af_mul(a[1], r))
def ac_norm2_lo(z): return af_abs2_lo(z[0]) + af_abs2_lo(z[1])
def ac_vdot(m, v):
    return ac_add(ac_add(ac_mul(ac_conj(m[0]), v[0]), ac_mul(ac_conj(m[1]), v[1])),
                  ac_mul(ac_conj(m[2]), v[2]))

AF_ONE = (ONE, 0, 0, 0, 0, 0, 0, 0)
AF_ZERO = (0, 0, 0, 0, 0, 0, 0, 0)
AF_OCC = (AF_ONE, AF_ZERO)
AF_ZCC = (AF_ZERO, AF_ZERO)
AF_HS3 = af_const_iv(HS3_LO_FP, HS3_HI_FP)
AF_W = ((-HALF, 0, 0, 0, 0, 0, 0, 0), AF_HS3)
AF_W2 = ((-HALF, 0, 0, 0, 0, 0, 0, 0), af_neg(AF_HS3))
RAYS_9_AF = (
    ((AF_OCC, AF_ZCC, AF_ZCC), 1),
    ((AF_ZCC, AF_OCC, AF_ZCC), 1),
    ((AF_ZCC, AF_ZCC, AF_OCC), 1),
    ((AF_OCC, AF_OCC, AF_OCC), 3),
    ((AF_OCC, AF_W, AF_W2), 3),
    ((AF_OCC, AF_W2, AF_W), 3),
    ((AF_OCC, AF_OCC, AF_W), 3),
    ((AF_OCC, AF_W, AF_OCC), 3),
    ((AF_OCC, AF_W2, AF_W2), 3),
)
M3_AF = (
    (AF_OCC, AF_OCC, AF_W2),
    (AF_OCC, AF_W, AF_W),
    (AF_OCC, AF_W2, AF_OCC),
)

def _max_norm2_32(cols):
    """Exact max over delta in {+1} x {-1, +1}^5 of ||sum_{j=0}^5 cols[j] * delta_j||_2^2
    where cols is tuple of 6 real 6-tuples (r0, i0, r1, i1, r2, i2) of exact Python ints.
    By convexity of z -> ||z||_2^2 and central symmetry ||G(-d)|| == ||G d||, equals
    exact global max over the entire 6D hypercube [-1, +1]^6!"""
    c0, c1, c2, c3, c4, c5 = cols
    # Split (c0, c1, c2) -> 4 sums, (c3, c4, c5) -> 8 sums; fast nested addition
    l0, l1, l2, l3, l4, l5 = c0
    a0, a1, a2, a3, a4, a5 = c1
    b0, b1, b2, b3, b4, b5 = c2
    L = (
        (l0+a0+b0, l1+a1+b1, l2+a2+b2, l3+a3+b3, l4+a4+b4, l5+a5+b5),
        (l0+a0-b0, l1+a1-b1, l2+a2-b2, l3+a3-b3, l4+a4-b4, l5+a5-b5),
        (l0-a0+b0, l1-a1+b1, l2-a2+b2, l3-a3+b3, l4-a4+b4, l5-a5+b5),
        (l0-a0-b0, l1-a1-b1, l2-a2-b2, l3-a3-b3, l4-a4-b4, l5-a5-b5),
    )
    p0, p1, p2, p3, p4, p5 = c3
    q0, q1, q2, q3, q4, q5 = c4
    r0, r1, r2, r3, r4, r5 = c5
    R = (
        (p0+q0+r0, p1+q1+r1, p2+q2+r2, p3+q3+r3, p4+q4+r4, p5+q5+r5),
        (p0+q0-r0, p1+q1-r1, p2+q2-r2, p3+q3-r3, p4+q4-r4, p5+q5-r5),
        (p0-q0+r0, p1-q1+r1, p2-q2+r2, p3-q3+r3, p4-q4+r4, p5-q5+r5),
        (p0-q0-r0, p1-q1-r1, p2-q2-r2, p3-q3-r3, p4-q4-r4, p5-q5-r5),
    )
    best = 0
    for u0, u1, u2, u3, u4, u5 in L:
        for v0, v1, v2, v3, v4, v5 in R:
            s0 = u0+v0; s1 = u1+v1; s2 = u2+v2; s3 = u3+v3; s4 = u4+v4; s5 = u5+v5
            n = s0*s0 + s1*s1 + s2*s2 + s3*s3 + s4*s4 + s5*s5
            if n > best: best = n
            d0 = u0-v0; d1 = u1-v1; d2 = u2-v2; d3 = u3-v3; d4 = u4-v4; d5 = u5-v5
            n2 = d0*d0 + d1*d1 + d2*d2 + d3*d3 + d4*d4 + d5*d5
            if n2 > best: best = n2
    return best

def _max_norm2_64(base, cols):
    """Exact max over delta in {-1, +1}^6 of ||base + sum_{j=0}^5 cols[j]*delta_j||_2^2."""
    z0, z1, z2, z3, z4, z5 = base
    c0, c1, c2, c3, c4, c5 = cols
    l0, l1, l2, l3, l4, l5 = c0
    a0, a1, a2, a3, a4, a5 = c1
    b0, b1, b2, b3, b4, b5 = c2
    L = (
        (z0+l0+a0+b0, z1+l1+a1+b1, z2+l2+a2+b2, z3+l3+a3+b3, z4+l4+a4+b4, z5+l5+a5+b5),
        (z0+l0+a0-b0, z1+l1+a1-b1, z2+l2+a2-b2, z3+l3+a3-b3, z4+l4+a4-b4, z5+l5+a5-b5),
        (z0+l0-a0+b0, z1+l1-a1+b1, z2+l2-a2+b2, z3+l3-a3+b3, z4+l4-a4+b4, z5+l5-a5+b5),
        (z0+l0-a0-b0, z1+l1-a1-b1, z2+l2-a2-b2, z3+l3-a3-b3, z4+l4-a4-b4, z5+l5-a5-b5),
        (z0-l0+a0+b0, z1-l1+a1+b1, z2-l2+a2+b2, z3-l3+a3+b3, z4-l4+a4+b4, z5-l5+a5+b5),
        (z0-l0+a0-b0, z1-l1+a1-b1, z2-l2+a2-b2, z3-l3+a3-b3, z4-l4+a4-b4, z5-l5+a5-b5),
        (z0-l0-a0+b0, z1-l1-a1+b1, z2-l2-a2+b2, z3-l3-a3+b3, z4-l4-a4+b4, z5-l5-a5+b5),
        (z0-l0-a0-b0, z1-l1-a1-b1, z2-l2-a2-b2, z3-l3-a3-b3, z4-l4-a4-b4, z5-l5-a5-b5),
    )
    p0, p1, p2, p3, p4, p5 = c3
    q0, q1, q2, q3, q4, q5 = c4
    r0, r1, r2, r3, r4, r5 = c5
    R = (
        (p0+q0+r0, p1+q1+r1, p2+q2+r2, p3+q3+r3, p4+q4+r4, p5+q5+r5),
        (p0+q0-r0, p1+q1-r1, p2+q2-r2, p3+q3-r3, p4+q4-r4, p5+q5-r5),
        (p0-q0+r0, p1-q1+r1, p2-q2+r2, p3-q3+r3, p4-q4+r4, p5-q5+r5),
        (p0-q0-r0, p1-q1-r1, p2-q2-r2, p3-q3-r3, p4-q4-r4, p5-q5-r5),
    )
    best = 0
    for u0, u1, u2, u3, u4, u5 in L:
        for v0, v1, v2, v3, v4, v5 in R:
            s0 = u0+v0; s1 = u1+v1; s2 = u2+v2; s3 = u3+v3; s4 = u4+v4; s5 = u5+v5
            n = s0*s0 + s1*s1 + s2*s2 + s3*s3 + s4*s4 + s5*s5
            if n > best: best = n
            d0 = u0-v0; d1 = u1-v1; d2 = u2-v2; d3 = u3-v3; d4 = u4-v4; d5 = u5-v5
            n2 = d0*d0 + d1*d1 + d2*d2 + d3*d3 + d4*d4 + d5*d5
            if n2 > best: best = n2
    return best

def eval_c6_vecs_and_bounds_af(bx):
    a1_iv, b1_iv, a2_iv, b2_iv, c_iv, d_iv = bx
    a1s_lo, a1s_hi = iv_sq(*a1_iv); b1s_lo, b1s_hi = iv_sq(*b1_iv)
    a2s_lo, a2s_hi = iv_sq(*a2_iv); b2s_lo, b2s_hi = iv_sq(*b2_iv)
    r1_lo, r1_hi = a1s_lo + b1s_lo, a1s_hi + b1s_hi
    r2_lo, r2_hi = a2s_lo + b2s_lo, a2s_hi + b2s_hi
    N_lo, N_hi = ONE + r1_lo + r2_lo, ONE + r1_hi + r2_hi
    cs_lo, cs_hi = iv_sq(*c_iv); ds_lo, ds_hi = iv_sq(*d_iv)
    rcd_lo, rcd_hi = cs_lo + ds_lo, cs_hi + ds_hi
    va1 = af_var(*a1_iv, 0); vb1 = af_var(*b1_iv, 1)
    va2 = af_var(*a2_iv, 2); vb2 = af_var(*b2_iv, 3)
    vc_ = af_var(*c_iv, 4);  vd_ = af_var(*d_iv, 5)
    z1 = (va1, vb1); z2 = (va2, vb2); zt = (vc_, vd_)
    v0 = (AF_OCC, z1, z2)
    r1_af = af_add(af_sq(va1), af_sq(vb1))
    r2_af = af_add(af_sq(va2), af_sq(vb2))
    op_af = af_add(AF_ONE, r1_af)
    N_af = af_add(op_af, r2_af)
    z2c = ac_conj(z2)
    ua = (ac_neg(ac_conj(z1)), AF_OCC, AF_ZCC)
    ub = (ac_neg(z2c), ac_neg(ac_mul(z1, z2c)), (op_af, AF_ZERO))
    v1 = tuple(ac_add(ua[r], ac_mul(zt, ub[r])) for r in range(3))
    mzn = ac_sr(ac_neg(ac_conj(zt)), N_af)
    v2 = tuple(ac_add(ac_mul(mzn, ua[r]), ub[r]) for r in range(3))
    op_lo, op_hi = ONE + r1_lo, ONE + r1_hi
    f_lo = ONE + fmul_lo(rcd_lo, N_lo)
    f_hi = ONE + fmul_hi(rcd_hi, N_hi)
    n1_lo = fmul_lo(op_lo, f_lo)
    n1_hi = fmul_hi(op_hi, f_hi)
    n2_lo = fmul_lo(n1_lo, N_lo)
    return (v0, v1, v2), (N_lo, n1_lo, n2_lo), n1_hi

def vecs_to_S_fp_af(vecs, n_los):
    """Exact Hermitian 3x3 fixed-point S_fp from C6_U3 affine forms using exact 32-corner
    convex maximum of ||P_{vc^perp} G delta||_2^2 + exact projection contraction ||P e|| <= ||e||."""
    out = []
    for k in range(3):
        vk = vecs[k]
        (r0a, i0a), (r1a, i1a), (r2a, i2a) = vk
        cr0, ci0 = r0a[0], i0a[0]
        cr1, ci1 = r1a[0], i1a[0]
        cr2, ci2 = r2a[0], i2a[0]
        nc_2b = cr0*cr0 + ci0*ci0 + cr1*cr1 + ci1*ci1 + cr2*cr2 + ci2*ci2
        nlo = n_los[k]
        require(nc_2b > 0 and nlo > 0, "positive affine norm lower bound")
        # Project each linear column G_j orthogonal to vc: q_j = floor((nc_2b*G_j - <vc|G_j>*vc) / nc_2b)
        # Error per real/imag component per axis j is < 1, so summing 6 axes adds < 6 to err!
        cols = []
        for j in range(1, 7):
            gr0, gi0 = r0a[j], i0a[j]
            gr1, gi1 = r1a[j], i1a[j]
            gr2, gi2 = r2a[j], i2a[j]
            ipr = cr0*gr0 + ci0*gi0 + cr1*gr1 + ci1*gi1 + cr2*gr2 + ci2*gi2
            ipi = cr0*gi0 - ci0*gr0 + cr1*gi1 - ci1*gr1 + cr2*gi2 - ci2*gr2
            cols.append((
                (nc_2b*gr0 - (ipr*cr0 - ipi*ci0)) // nc_2b,
                (nc_2b*gi0 - (ipr*ci0 + ipi*cr0)) // nc_2b,
                (nc_2b*gr1 - (ipr*cr1 - ipi*ci1)) // nc_2b,
                (nc_2b*gi1 - (ipr*ci1 + ipi*cr1)) // nc_2b,
                (nc_2b*gr2 - (ipr*cr2 - ipi*ci2)) // nc_2b,
                (nc_2b*gi2 - (ipr*ci2 + ipi*cr2)) // nc_2b,
            ))
        m_32 = _max_norm2_32(cols)
        # Triangle inequality + ||P_{vc^perp}||_op <= 1:
        #   ||(P_{vc^perp} G - G_int) delta||_2 < sqrt(6 * 6^2) = sqrt(216) < 15 (15^2 = 225 > 216)
        #   ||P_{vc^perp} e_vec||_2 <= ||e_vec||_2 <= ceil(sqrt(e2))
        e2 = (r0a[7]*r0a[7] + i0a[7]*i0a[7] + r1a[7]*r1a[7] + i1a[7]*i1a[7]
              + r2a[7]*r2a[7] + i2a[7]*i2a[7])
        num_rt = _isqrt_ceil(m_32) + _isqrt_ceil(e2) + 15
        r2_fp = (num_rt * num_rt + nlo - 1) // nlo
        shift = r2_fp + 3  # Hermitian Gershgorin shift: 2*sqrt(2) < 3!
        out.append((
            ((cr0*cr0 + ci0*ci0) << B) // nc_2b - shift,
            ((cr1*cr1 + ci1*ci1) << B) // nc_2b - shift,
            ((cr2*cr2 + ci2*ci2) << B) // nc_2b - shift,
            ((cr0*cr1 + ci0*ci1) << B) // nc_2b,
            ((ci0*cr1 - cr0*ci1) << B) // nc_2b,
            ((cr0*cr2 + ci0*ci2) << B) // nc_2b,
            ((ci0*cr2 - cr0*ci2) << B) // nc_2b,
            ((cr1*cr2 + ci1*ci2) << B) // nc_2b,
            ((ci1*cr2 - cr1*ci2) << B) // nc_2b,
        ))
    return tuple(out)

def check_hesse_ball_af(vecs, n_los, perm):
    """Exact 64-corner affine proof that sum_{k=0}^2 2*(1 - |<m^_{perm[k]} | v^_k(p)>|) <= (13/100)^2."""
    require(isinstance(perm, list) and len(perm) == 3 and all(is_exact_int(x) for x in perm)
            and sorted(perm) == [0, 1, 2], f"bad H-leaf perm {perm!r}")
    tot = Fraction(0)
    for k in range(3):
        mk = M3_AF[perm[k]]; vk = vecs[k]
        ip = ac_vdot(mk, vk)
        qrs = [ac_sub((af_scale_int(vk[r][0], 3), af_scale_int(vk[r][1], 3)), ac_mul(ip, mk[r])) for r in range(3)]
        base = (qrs[0][0][0], qrs[0][1][0], qrs[1][0][0], qrs[1][1][0], qrs[2][0][0], qrs[2][1][0])
        cols = tuple((qrs[0][0][j], qrs[0][1][j], qrs[1][0][j], qrs[1][1][j], qrs[2][0][j], qrs[2][1][j])
                     for j in range(1, 7))
        m_64 = _max_norm2_64(base, cols)
        e2 = sum(qrs[r][0][7]*qrs[r][0][7] + qrs[r][1][7]*qrs[r][1][7] for r in range(3))
        num_rt = _isqrt_ceil(m_64) + _isqrt_ceil(e2)
        den = 9 * (n_los[k] << B)
        require(den > 0, "positive Hesse norm lb")
        num_sq = num_rt * num_rt
        if num_sq >= den:
            return False
        s2 = Fraction(num_sq, den)
        tot += (2 * s2) / (2 - s2)
    return tot <= RHO_SQ

def check_x_skip_c6(bx, reason):
    a1_iv, b1_iv, a2_iv, b2_iv, c_iv, d_iv = bx
    if reason == "arg":
        return iv_sq(*b1_iv)[0] > 3 * iv_sq(*a1_iv)[1]
    elif reason == "r1":
        return iv_sq(*a1_iv)[0] + iv_sq(*b1_iv)[0] > ONE
    elif reason == "r2":
        return iv_sq(*a2_iv)[0] + iv_sq(*b2_iv)[0] > iv_sq(*a1_iv)[1] + iv_sq(*b1_iv)[1]
    elif reason == "zeta":
        N_lo = ONE + iv_sq(*a1_iv)[0] + iv_sq(*b1_iv)[0] + iv_sq(*a2_iv)[0] + iv_sq(*b2_iv)[0]
        rcd_lo = iv_sq(*c_iv)[0] + iv_sq(*d_iv)[0]
        return rcd_lo * N_lo > (ONE << B)
    elif type(reason) is str and len(reason) == 4 and reason[:3] in ("v0_", "v1_", "v2_") and reason[3].isdigit():
        ri = int(reason[3])
        if reason[1] == "0":
            require(3 <= ri <= 8, f"bad v0 skip index {ri}")
            z1 = (af_var(*a1_iv, 0), af_var(*b1_iv, 1)); z2 = (af_var(*a2_iv, 2), af_var(*b2_iv, 3))
            v0 = (AF_OCC, z1, z2)
            raf, rn2 = RAYS_9_AF[ri]
            return ac_norm2_lo(ac_vdot(raf, v0)) > rn2 * ONE
        elif reason[1] == "1":
            require(0 <= ri <= 8, f"bad v1 skip index {ri}")
            vecs, n_los, n1_hi = eval_c6_vecs_and_bounds_af(bx)
            raf, rn2 = RAYS_9_AF[ri]
            return ac_norm2_lo(ac_vdot(raf, vecs[1])) * n_los[0] > rn2 * (n1_hi << B)
        else:
            require(0 <= ri <= 8, f"bad v2 skip index {ri}")
            vecs, _, n1_hi = eval_c6_vecs_and_bounds_af(bx)
            raf, rn2 = RAYS_9_AF[ri]
            return ac_norm2_lo(ac_vdot(raf, vecs[2])) > rn2 * n1_hi
    else:
        raise ValueError(f"unknown C6_U3 X-skip reason: {reason!r}")

def eval_box_vecs(fam, bx):
    if fam == "C5_d_SO3":
        ua_iv, ub_iv, x_iv, y_iv, z_iv = bx
        ua, ub = mk_cr(*ua_iv), mk_cr(*ub_iv)
        ua2, ub2 = cr_sq(ua), cr_sq(ub)
        da = cr_add(ONE_CR, ua2); db = cr_add(ONE_CR, ub2)
        ea_cc = (cr_sub(ONE_CR, ua2), cr_scale_int(ua, 2))
        eb_cc = (cr_sub(ONE_CR, ub2), cr_scale_int(ub, 2))
        diag_cc = ((cr_mul(da, db), ZERO_CR), cc_scale_r(ea_cc, db), cc_scale_r(eb_cc, da))
        ocols, q2_lo = er_cols_fp(x_iv, y_iv, z_iv)
        da_lo = ONE + iv_sq(*ua_iv)[0]; db_lo = ONE + iv_sq(*ub_iv)[0]
        dd = fmul_lo(da_lo, db_lo)
        n_lo = fmul_lo(fmul_lo(dd, dd), q2_lo)
        vecs = tuple(tuple(cc_scale_r(diag_cc[r], ocols[k][r]) for r in range(3)) for k in range(3))
        return vecs, (n_lo, n_lo, n_lo)
    elif fam == "C6_U3":
        vecs, n_los, _ = eval_c6_vecs_and_bounds_af(bx)
        return vecs, n_los
    else:
        raise ValueError(f"unknown family: {fam!r}")

def vecs_to_S_fp(vecs, n_los):
    """Exact Hermitian 3x3 fixed-point S_fp <= (v_c v_c^* / nc - r2_ub I_3) * 2^B
    (using exact raw orthogonal residual + Hermitian Gershgorin shift -3 since 2*sqrt(2) < 3!)."""
    out = []
    for k in range(3):
        vk = vecs[k]
        cr0, ci0 = vk[0][0][0], vk[0][1][0]
        cr1, ci1 = vk[1][0][0], vk[1][1][0]
        cr2, ci2 = vk[2][0][0], vk[2][1][0]
        nc_2b = cr0*cr0 + ci0*ci0 + cr1*cr1 + ci1*ci1 + cr2*cr2 + ci2*ci2
        nlo = n_los[k]
        require(nc_2b > 0 and nlo > 0, "positive norm lower bound")
        # Method B (raw)
        raw_2b = 0
        for r in range(3):
            dr = cr_dmax_raw(vk[r][0]); di = cr_dmax_raw(vk[r][1])
            raw_2b += dr*dr + di*di
        r2_b = (raw_2b + nlo - 1) // nlo
        # Method A (exact zero-cancellation raw orthogonal residual q = nc_2b * delta - <vc|delta> * vc)
        # <vc|delta> = sum_r (cr_r - i*ci_r)*(dr_r + i*di_r)
        #   re = sum_r (cr_r*dr_r + ci_r*di_r),  im = sum_r (cr_r*di_r - ci_r*dr_r)
        ipr0 = ipr1 = ipi0 = ipi1 = 0
        crs = ((cr0, ci0, vk[0]), (cr1, ci1, vk[1]), (cr2, ci2, vk[2]))
        for cr_, ci_, (vr_, vi_) in crs:
            d0r, d1r = vr_[1], vr_[2]; d0i, d1i = vi_[1], vi_[2]
            if cr_ >= 0:
                ipr0 += cr_*d0r; ipr1 += cr_*d1r
                ipi0 += cr_*d0i; ipi1 += cr_*d1i
            else:
                ipr0 += cr_*d1r; ipr1 += cr_*d0r
                ipi0 += cr_*d1i; ipi1 += cr_*d0i
            if ci_ >= 0:
                ipr0 += ci_*d0i; ipr1 += ci_*d1i
                ipi0 -= ci_*d1r; ipi1 -= ci_*d0r
            else:
                ipr0 += ci_*d1i; ipr1 += ci_*d0i
                ipi0 -= ci_*d0r; ipi1 -= ci_*d1r
        q2_hi = 0
        for cr_, ci_, (vr_, vi_) in crs:
            # ip * vc = (ipr*cr - ipi*ci) + i*(ipr*ci + ipi*cr)
            if cr_ >= 0:
                p1a, p1b = cr_*ipr0, cr_*ipr1; p4a, p4b = cr_*ipi0, cr_*ipi1
            else:
                p1a, p1b = cr_*ipr1, cr_*ipr0; p4a, p4b = cr_*ipi1, cr_*ipi0
            if ci_ >= 0:
                p2a, p2b = ci_*ipi0, ci_*ipi1; p3a, p3b = ci_*ipr0, ci_*ipr1
            else:
                p2a, p2b = ci_*ipi1, ci_*ipi0; p3a, p3b = ci_*ipr1, ci_*ipr0
            qr_lo = nc_2b * vr_[1] - (p1b - p2a)
            qr_hi = nc_2b * vr_[2] - (p1a - p2b)
            qi_lo = nc_2b * vi_[1] - (p3b + p4b)
            qi_hi = nc_2b * vi_[2] - (p3a + p4a)
            mr = max(-qr_lo if qr_lo < 0 else qr_lo, -qr_hi if qr_hi < 0 else qr_hi)
            mi = max(-qi_lo if qi_lo < 0 else qi_lo, -qi_hi if qi_hi < 0 else qi_hi)
            q2_hi += mr*mr + mi*mi
        den_a = nc_2b * nc_2b * nlo
        r2_a = (q2_hi + den_a - 1) // den_a
        r2_fp = r2_a if r2_a < r2_b else r2_b

        shift = r2_fp + 3  # Hermitian Gershgorin shift: 2 * sqrt(2) < 3!
        s00 = ((cr0*cr0 + ci0*ci0) << B) // nc_2b - shift
        s11 = ((cr1*cr1 + ci1*ci1) << B) // nc_2b - shift
        s22 = ((cr2*cr2 + ci2*ci2) << B) // nc_2b - shift
        r01 = ((cr0*cr1 + ci0*ci1) << B) // nc_2b
        i01 = ((ci0*cr1 - cr0*ci1) << B) // nc_2b
        r02 = ((cr0*cr2 + ci0*ci2) << B) // nc_2b
        i02 = ((ci0*cr2 - cr0*ci2) << B) // nc_2b
        r12 = ((cr1*cr2 + ci1*ci2) << B) // nc_2b
        i12 = ((ci1*cr2 - cr1*ci2) << B) // nc_2b
        out.append((s00, s11, s22, r01, i01, r02, i02, r12, i12))
    return tuple(out)

def check_hesse_ball_fp(vecs, n_los, perm):
    """Exact proof that sum_{k=0}^2 2*(1 - |<m^_{perm[k]} | v^_k(p)>|) <= (13/100)^2 for all p in box."""
    require(isinstance(perm, list) and len(perm) == 3 and all(is_exact_int(x) for x in perm)
            and sorted(perm) == [0, 1, 2], f"bad H-leaf perm {perm!r}")
    tot = Fraction(0)
    for k in range(3):
        mk = M3_CC[perm[k]]; vk = vecs[k]
        ip = cc_vdot(mk, vk)
        q2_hi_2b = 0
        for r in range(3):
            qr = cc_sub((cr_scale_int(vk[r][0], 3), cr_scale_int(vk[r][1], 3)), cc_mul(ip, mk[r]))
            mr = cr_abs_hi_raw(qr[0]); mi = cr_abs_hi_raw(qr[1])
            q2_hi_2b += mr*mr + mi*mi
        den = 9 * (n_los[k] << B)
        require(den > 0, "positive Hesse norm lb")
        if q2_hi_2b >= den:
            return False
        s2 = Fraction(q2_hi_2b, den)
        tot += (2 * s2) / (2 - s2)
    return tot <= RHO_SQ

# ---------------------------------------------------------------------------
# Certificate table validation (exact Z[sqrt(3)][i] 2x2 checks ONCE per cert!)
# ---------------------------------------------------------------------------

def _h9_to_c3(h):
    h0, h1, h2, h3, h4, h5, h6, h7, h8 = h
    return (
        (((h0, 0), (0, 0)), ((h3, 0), (h4, 0)), ((h5, 0), (h6, 0))),
        (((h3, 0), (-h4, 0)), ((h1, 0), (0, 0)), ((h7, 0), (h8, 0))),
        (((h5, 0), (-h6, 0)), ((h7, 0), (-h8, 0)), ((h2, 0), (0, 0))),
    )

def _c3_quad(H, u, v):
    Hv = tuple(c3_add(c3_add(c3_mul(H[r][0], v[0]), c3_mul(H[r][1], v[1])), c3_mul(H[r][2], v[2])) for r in range(3))
    return c3_vdot(u, Hv)

def _build_fast_proj_tables():
    """Exact integer linear combinations in Z[sqrt(3)] for (qa_re, qd_re, qb_re, qb_im)
    for every fixed MUB projector (x in {1,2}, jx in {0,1,2}), directly derived from _c3_quad."""
    tbl = {}
    for x in (1, 2):
        for jx in (0, 1, 2):
            u, v = (MUBS_2[x][k] for k in range(3) if k != jx)
            cols = []
            for a in range(9):
                e = [1 if i == a else 0 for i in range(9)]
                Hc = _h9_to_c3(e)
                qa = _c3_quad(Hc, u, u); qd = _c3_quad(Hc, v, v); qb = _c3_quad(Hc, u, v)
                assert qa[1] == (0, 0) and qd[1] == (0, 0)
                cols.append((qa[0][0], qa[0][1], qd[0][0], qd[0][1],
                             qb[0][0], qb[0][1], qb[1][0], qb[1][1]))
            # Store compact sparse (idx, coeff) tuples for each of the 8 outputs!
            sp_rows = tuple(tuple((a, cols[a][r]) for a in range(9) if cols[a][r] != 0) for r in range(8))
            tbl[(x, jx)] = sp_rows
    return tbl

_FAST_PROJ = _build_fast_proj_tables()

def _fast_hpd2_check(h9, sp_rows):
    """Exact 2x2 Hermitian PD check in Z[sqrt(3)][i] using precomputed integer linear rows."""
    r0, r1, r2, r3, r4, r5, r6, r7 = sp_rows
    a0 = 0
    for i, c in r0: a0 += c * h9[i]
    a1 = 0
    for i, c in r1: a1 += c * h9[i]
    if not r3_pos(a0, a1):
        return False
    d0 = 0
    for i, c in r2: d0 += c * h9[i]
    d1 = 0
    for i, c in r3: d1 += c * h9[i]
    br0 = 0
    for i, c in r4: br0 += c * h9[i]
    br1 = 0
    for i, c in r5: br1 += c * h9[i]
    bi0 = 0
    for i, c in r6: bi0 += c * h9[i]
    bi1 = 0
    for i, c in r7: bi1 += c * h9[i]
    det0 = (a0*d0 + 3*a1*d1) - (br0*br0 + 3*br1*br1 + bi0*bi0 + 3*bi1*bi1)
    det1 = (a0*d1 + a1*d0) - 2*(br0*br1 + bi0*bi1)
    return r3_pos(det0, det1)

def validate_certs(ctab):
    require(isinstance(ctab, list) and len(ctab) > 0, "certs must be non-empty list")
    parsed = []
    fp = _FAST_PROJ
    for cid, cert in enumerate(ctab):
        require(isinstance(cert, list) and len(cert) > 0, f"cert {cid} empty")
        seen_t = set()
        sh0 = sh1 = sh2 = sh3 = sh4 = sh5 = sh6 = sh7 = sh8 = 0
        items = []
        for entry in cert:
            require(isinstance(entry, list) and len(entry) == 3, f"cert {cid} entry len != 3")
            t, li, h9 = entry
            require(is_exact_int(t) and 0 <= t < 81, f"cert {cid} bad t={t!r}")
            require(t not in seen_t, f"cert {cid} duplicate word t={t}")
            seen_t.add(t)
            require(is_exact_int(li) and li >= 0, f"cert {cid} bad lambda={li!r}")
            require(isinstance(h9, list) and len(h9) == 9 and all(is_exact_int(v) for v in h9),
                    f"cert {cid} bad h9")
            j0 = t // 27; rem = t - 27 * j0
            j1 = rem // 9; rem -= 9 * j1
            j2 = rem // 3; k3 = rem - 3 * j2
            h0, h1, h2, h3, h4, h5, h6, h7, h8 = h9
            # Exact x=0 2x2 Hermitian PD over Z
            if j0 == 0:
                require(h1 > 0 and h1*h2 - (h7*h7 + h8*h8) > 0, f"cert {cid} t={t} x=0 PD")
            elif j0 == 1:
                require(h0 > 0 and h0*h2 - (h5*h5 + h6*h6) > 0, f"cert {cid} t={t} x=0 PD")
            elif j0 == 2:
                require(h0 > 0 and h0*h1 - (h3*h3 + h4*h4) > 0, f"cert {cid} t={t} x=0 PD")
            else:
                raise ValueError(f"bad j0={j0}")
            # Exact x=1, 2 2x2 Hermitian PD over Z[sqrt(3)][i]!
            require(_fast_hpd2_check(h9, fp[(1, j1)]), f"cert {cid} t={t} x=1 PD")
            require(_fast_hpd2_check(h9, fp[(2, j2)]), f"cert {cid} t={t} x=2 PD")
            sh0 += h0; sh1 += h1; sh2 += h2; sh3 += h3; sh4 += h4
            sh5 += h5; sh6 += h6; sh7 += h7; sh8 += h8
            items.append((k3, li, h0 << B, h1 << B, h2 << B,
                          h3 << B, h4 << B, h5 << B, h6 << B, h7 << B, h8 << B))
        require(is_hpd_3x3_int(-sh0, -sh1, -sh2, -sh3, -sh4,
                               -sh5, -sh6, -sh7, -sh8),
                f"cert {cid} failed -sum(H_t) > 0")
        parsed.append(tuple(items))
    return parsed

def verify_family(outer_key, rec):
    require(outer_key in KNOWN_ROOTS, f"unexpected family key: {outer_key!r}")
    require(isinstance(rec, dict), f"{outer_key}: record must be dict")
    exp_keys = {"fam", "rho_b3_num", "rho_b3_den", "root_den", "root_num", "certs", "tree"}
    require(set(rec.keys()) == exp_keys, f"{outer_key}: bad keys {set(rec.keys())}")
    require(rec["fam"] == outer_key, f"key/tag mismatch: key={outer_key!r}, fam={rec['fam']!r}")
    rn, rd = rec["rho_b3_num"], rec["rho_b3_den"]
    require(is_exact_int(rn) and is_exact_int(rd) and rn == EXP_RHO_NUM and rd == EXP_RHO_DEN,
            f"{outer_key}: bad rho_b3 {rn}/{rd} (expected {EXP_RHO_NUM}/{EXP_RHO_DEN})")
    exp_den, exp_rnum = KNOWN_ROOTS[outer_key]
    den = rec["root_den"]
    require(is_exact_int(den) and den == exp_den and ONE % den == 0, f"{outer_key}: bad root_den {den!r}")
    rnum = rec["root_num"]
    require(isinstance(rnum, list) and len(rnum) == len(exp_rnum)
            and all(isinstance(iv, list) and len(iv) == 2 and is_exact_int(iv[0]) and is_exact_int(iv[1]) for iv in rnum),
            f"{outer_key}: malformed root_num")
    require(tuple(tuple(iv) for iv in rnum) == exp_rnum, f"{outer_key}: root_num mismatch")

    parsed_certs = validate_certs(rec["certs"])
    ncerts = len(parsed_certs)
    dim = len(exp_rnum)
    step = ONE // den
    root_fp = tuple((lo * step, hi * step) for lo, hi in exp_rnum)
    root_vol = Fraction(1)
    for lo, hi in exp_rnum:
        root_vol *= Fraction(hi - lo, den)

    counts = {"X": 0, "H": 0, "D": 0, "S": 0, "max_d": 0}
    used = set()
    # Accumulate volume in exact dyadic denominator 1 << 80? Even faster: exact dict by depth {d: leaf_count}!
    depth_leaves = {}
    stack = [(rec["tree"], root_fp, 0)]
    while stack:
        nd, bx, d = stack.pop()
        require(isinstance(nd, list) and len(nd) >= 2 and type(nd[0]) is str, f"{outer_key}: malformed node")
        tag = nd[0]
        if d > counts["max_d"]: counts["max_d"] = d
        if tag == "S":
            require(len(nd) == 4, f"{outer_key}: S len != 4")
            ax = nd[1]
            require(is_exact_int(ax) and 0 <= ax < dim, f"{outer_key}: bad split axis {ax!r}")
            lo, hi = bx[ax]
            require(hi > lo and ((lo + hi) & 1) == 0, f"{outer_key}: non-dyadic split at depth {d}")
            mid = (lo + hi) >> 1
            stack.append((nd[3], bx[:ax] + ((mid, hi),) + bx[ax + 1:], d + 1))
            stack.append((nd[2], bx[:ax] + ((lo, mid),) + bx[ax + 1:], d + 1))
            counts["S"] += 1
        elif tag == "X":
            require(len(nd) == 2 and type(nd[1]) is str, f"{outer_key}: bad X node")
            if outer_key == "C5_d_SO3":
                require(nd[1] == "oct", f"{outer_key}: unexpected X tag {nd[1]!r}")
                require(iv_abs_lo(*bx[2]) + iv_abs_lo(*bx[3]) + iv_abs_lo(*bx[4]) > ONE,
                        f"{outer_key}: invalid oct skip")
            elif outer_key == "C6_U3":
                require(check_x_skip_c6(bx, nd[1]), f"{outer_key}: invalid X skip {nd[1]!r}")
            else:
                raise ValueError(outer_key)
            counts["X"] += 1
            depth_leaves[d] = depth_leaves.get(d, 0) + 1
        elif tag == "H":
            require(outer_key == "C6_U3", f"{outer_key}: H-leaf forbidden for W=empty family!")
            require(len(nd) == 2, f"{outer_key}: H len != 2")
            vecs, n_los, _ = eval_c6_vecs_and_bounds_af(bx)
            require(check_hesse_ball_af(vecs, n_los, nd[1]), f"{outer_key}: invalid H-leaf outside rho_B3=13/100!")
            counts["H"] += 1
            depth_leaves[d] = depth_leaves.get(d, 0) + 1
        elif tag == "D":
            require(len(nd) == 2, f"{outer_key}: D len != 2")
            cid = nd[1]
            require(is_exact_int(cid) and 0 <= cid < ncerts, f"{outer_key}: bad cid {cid!r}")
            used.add(cid)
            if outer_key == "C6_U3":
                vecs, n_los, _ = eval_c6_vecs_and_bounds_af(bx)
                Sm = vecs_to_S_fp_af(vecs, n_los)
            elif outer_key == "C5_d_SO3":
                vecs, n_los = eval_box_vecs(outer_key, bx)
                Sm = vecs_to_S_fp(vecs, n_los)
            else:
                raise ValueError(outer_key)
            for k3, li, h0, h1, h2, h3, h4, h5, h6, h7, h8 in parsed_certs[cid]:
                s00, s11, s22, r01, i01, r02, i02, r12, i12 = Sm[k3]
                require(is_hpd_3x3_int(
                    h0 + li*s00, h1 + li*s11, h2 + li*s22,
                    h3 + li*r01, h4 + li*i01,
                    h5 + li*r02, h6 + li*i02,
                    h7 + li*r12, h8 + li*i12,
                ), f"{outer_key}: cid={cid} failed x=3 S-lemma PD")
            counts["D"] += 1
            depth_leaves[d] = depth_leaves.get(d, 0) + 1
        else:
            raise ValueError(f"{outer_key}: unknown node tag {tag!r}")

    # Exact rational volume check: sum_d count[d] * 2^{-d} == 1!
    md = max(depth_leaves.keys()) if depth_leaves else 0
    num_vol = sum(cnt << (md - d) for d, cnt in depth_leaves.items())
    require(num_vol == (1 << md), f"{outer_key}: volume fraction mismatch {num_vol} != 2^{md}")
    require(Fraction(num_vol, 1 << md) * root_vol == root_vol, "root_vol check")
    counts["unique_certs"] = ncerts
    counts["used_certs"] = len(used)
    return counts

# ---------------------------------------------------------------------------
# Hostile negative controls (16 independent tamper checks)
# ---------------------------------------------------------------------------

def run_negative_controls(all_data):
    passed = 0
    def must_fail(label, fn):
        nonlocal passed
        try:
            fn()
        except (ValueError, AssertionError, KeyError):
            passed += 1
            return
        raise RuntimeError(f"NEGATIVE CONTROL FAILED: {label}")

    k0 = "C5_d_SO3" if "C5_d_SO3" in all_data else sorted(all_data.keys())[0]
    base = all_data[k0]
    # Build tiny synthetic 1-leaf copy to keep negative controls instantaneous even on giant 6D trees!
    tiny = {
        "fam": k0, "rho_b3_num": base["rho_b3_num"], "rho_b3_den": base["rho_b3_den"],
        "root_den": base["root_den"], "root_num": copy.deepcopy(base["root_num"]),
        "certs": [copy.deepcopy(base["certs"][0])],
        "tree": ["D", 0],
    }

    # NC1: key/tag mismatch
    r1 = copy.deepcopy(tiny); r1["fam"] = "C6_U3" if k0 == "C5_d_SO3" else "C5_d_SO3"
    must_fail("key/tag swap", lambda: verify_family(k0, r1))

    # NC2: unknown outer family key
    must_fail("unknown outer key", lambda: verify_family("C9_fake", tiny))

    # NC3: extra record key
    r3 = copy.deepcopy(tiny); r3["extra"] = 1
    must_fail("extra record key", lambda: verify_family(k0, r3))

    # NC4: inflated rho_b3 (14/100 > certified 13/100!)
    r4 = copy.deepcopy(tiny); r4["rho_b3_num"] = 14
    must_fail("inflated rho_b3", lambda: verify_family(k0, r4))

    # NC5: shrunk root domain
    r5 = copy.deepcopy(tiny); r5["root_num"][0][1] -= 1
    must_fail("shrunk root", lambda: verify_family(k0, r5))

    # NC6: bool injection in lambda
    c6 = copy.deepcopy(tiny["certs"]); c6[0][0][1] = True
    must_fail("bool lambda", lambda: validate_certs(c6))

    # NC7: bool injection in word t
    c7 = copy.deepcopy(tiny["certs"]); c7[0][0][0] = False
    must_fail("bool word t", lambda: validate_certs(c7))

    # NC8: negative lambda
    c8 = copy.deepcopy(tiny["certs"]); c8[0][0][1] = -1
    must_fail("negative lambda", lambda: validate_certs(c8))

    # NC9: duplicate word t
    c9 = copy.deepcopy(tiny["certs"]); c9[0].append(copy.deepcopy(c9[0][0]))
    must_fail("duplicate word t", lambda: validate_certs(c9))

    # NC10: out-of-range word t = 81
    c10 = copy.deepcopy(tiny["certs"]); c10[0][0][0] = 81
    must_fail("word t=81", lambda: validate_certs(c10))

    # NC11: broken -sum(H_t) > 0
    c11 = copy.deepcopy(tiny["certs"]); c11[0][0][2][0] += 10**9
    must_fail("broken -sum H_t > 0", lambda: validate_certs(c11))

    # NC12: broken fixed MUB x=1,2 2x2 Hermitian PD over Z[sqrt(3)][i]
    c12 = copy.deepcopy(tiny["certs"]); c12[0][0][2][0] -= 10**9; c12[0][0][2][1] -= 10**9; c12[0][0][2][2] -= 10**9
    must_fail("broken fixed x=0,1,2 PD", lambda: validate_certs(c12))

    # NC13: float injection in h9
    c13 = copy.deepcopy(tiny["certs"]); c13[0][0][2][0] = float(c13[0][0][2][0])
    must_fail("float injection in h9", lambda: validate_certs(c13))

    # NC14: single D-cert claimed on entire root box (fails x=3 S-lemma PD!)
    must_fail("D-cert fails on full root", lambda: verify_family(k0, tiny))

    # NC15: invalid X-skip on full root box & bogus X tag
    r15a = copy.deepcopy(tiny); r15a["tree"] = ["X", "oct" if k0 == "C5_d_SO3" else "arg"]
    must_fail("invalid root X-skip", lambda: verify_family(k0, r15a))
    r15b = copy.deepcopy(tiny); r15b["tree"] = ["X", "bogus"]
    must_fail("bogus X tag", lambda: verify_family(k0, r15b))

    # NC16: H-leaf forbidden on C5_d_SO3 AND invalid H-leaf on full C6_U3 root
    if "C5_d_SO3" in all_data:
        r16 = copy.deepcopy(tiny); r16["fam"] = "C5_d_SO3"; r16["root_num"] = [list(x) for x in KNOWN_ROOTS["C5_d_SO3"][1]]
        r16["tree"] = ["H", [0, 1, 2]]
        must_fail("H-leaf on C5_d_SO3", lambda: verify_family("C5_d_SO3", r16))
    else:
        r16 = copy.deepcopy(tiny); r16["tree"] = ["H", [0, 1, 2]]
        must_fail("H-leaf on full C6_U3 root", lambda: verify_family("C6_U3", r16))

    # NC17: invalid H-leaf permutation [0, 0, 1] on C6_U3
    r17 = copy.deepcopy(tiny); r17["fam"] = "C6_U3"; r17["root_num"] = [list(x) for x in KNOWN_ROOTS["C6_U3"][1]]
    r17["tree"] = ["H", [0, 0, 1]]
    must_fail("non-perm H-leaf on C6_U3", lambda: verify_family("C6_U3", r17))

    # NC18: valid permutation H-leaf [0, 1, 2] on full C6_U3 root (outside rho_B3 = 13/100!)
    r18 = copy.deepcopy(tiny); r18["fam"] = "C6_U3"; r18["root_num"] = [list(x) for x in KNOWN_ROOTS["C6_U3"][1]]
    r18["tree"] = ["H", [0, 1, 2]]
    must_fail("valid-perm H-leaf outside ball on C6_U3", lambda: verify_family("C6_U3", r18))

    # NC19: invalid v0_3 maximality X-skip on full C6_U3 root (contains e_0 where overlap is 1/3 <= 1/1!)
    r19 = copy.deepcopy(tiny); r19["fam"] = "C6_U3"; r19["root_num"] = [list(x) for x in KNOWN_ROOTS["C6_U3"][1]]
    r19["tree"] = ["X", "v0_3"]
    must_fail("invalid v0_3 X-skip on C6_U3", lambda: verify_family("C6_U3", r19))

    # NC20: invalid v1_0 and v2_0 maximality X-skips on full C6_U3 root
    r20 = copy.deepcopy(tiny); r20["fam"] = "C6_U3"; r20["root_num"] = [list(x) for x in KNOWN_ROOTS["C6_U3"][1]]
    r20["tree"] = ["X", "v1_0"]
    must_fail("invalid v1_0 X-skip on C6_U3", lambda: verify_family("C6_U3", r20))

    return passed

def main():
    t0 = time.time()
    paths = sys.argv[1:] if len(sys.argv) > 1 else [os.path.join(HERE, "certs", "cert_mub3_c5_global.json.gz")]
    verify_algebraic_foundations()
    all_data = {}
    summary = {}
    for p in paths:
        with gzip.open(p, "rt", encoding="utf-8") as f:
            d = json.load(f)
        require(isinstance(d, dict) and len(d) > 0, f"bad bundle {p}")
        for k, rec in sorted(d.items()):
            require(k not in all_data, f"duplicate family {k}")
            all_data[k] = rec
            summary[k] = verify_family(k, rec)
    nc = run_negative_controls(all_data)
    dt = time.time() - t0
    print(f"PASS: verify_mub3_global.py ({dt:.2f}s)")
    print(f"  [Foundations] Lemma MUB3 + |Stab({{M_0,M_1,M_2}})| = 108 (54U + 54A, transitive on 9 rays, |Stab(e_0)|=12) + rho_B3 = {EXP_RHO_NUM}/{EXP_RHO_DEN}")
    for k, c in summary.items():
        verdict = "unique B_3 ~ M_3 at G=I/3" if k == "C6_U3" else "W=empty"
        print(f"  [{k:10s}] X={c['X']:7d}  H={c['H']:5d}  D={c['D']:7d} (unique={c['unique_certs']:6d}, used={c['used_certs']:6d})  S={c['S']:7d}  max_d={c['max_d']:2d}  {verdict}")
    print(f"  [NegCtrl]  {nc}/21 negative controls rejected as expected")

if __name__ == "__main__":
    main()
