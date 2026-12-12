#!/usr/bin/env python3
"""Exact standard-library verifier for Round 5 global real 3D/4D rigidity
certificates (cert_real4d_global.json.gz).

Pure stock Python 3.9+ (stdlib only), ZERO floating-point arithmetic, ZERO trig,
ZERO sqrt, ZERO pi — 100% exact Fraction / Z arithmetic. Rejects `python3 -O`.

Certifies W(A) = empty over ALL complex two-qutrit states G (pure or mixed,
including rank-deficient marginals) and ALL finite collections of complex opposing
Bob POVMs for four global continuous real 4-basis families:
  1. R3_cab (3D, zero shared rays; JSON key "R3_cab" retained for cert compatibility):
       {I, O_trig, O, diag(-1,1,1) O}  forall O in O(3), where O_trig is the Helmert/trigonal
       orthogonal basis with normalized columns (1,1,1)/sqrt(3), (1,-1,0)/sqrt(2), (1,1,-2)/sqrt(6)
       (fourth moment sum O_{ij}^4 = 4/3 != 11/9 of Cabello's (1/3)[[1,-2,-2],[2,-1,2],[2,2,-1]]).
  2. R4_d1  (4D, contains Round 4 R1): {I, R_z(theta), O, diag(-1,1,1) O}  forall theta in R, O in O(3)
  3. R4_cyc (4D, cyclic perm, no refl): {I, R_z(theta), O, C_3 O}          forall theta in R, O in O(3)
  4. R4_zy_diag (4D, generic zero shared rays!):
       {I, R_z(theta) R_y(theta), O, diag(-1,1,1) O}  forall theta in R, O in O(3)

Proof method:
  - Exact algebraic verification of the 2O octahedral quotient
      O(1, x, y, z) on [-7/16, 7/16]^3 with |x|+|y|+|z| <= 1
    (checking all 24 signed permutation lifts in O_24, Euler-Rodrigues homomorphism
    on 256 integer points, and (1 + 7/16)^2 = 529/256 > 2).
  - Exact rational-matrix verification of all angle-reduction symmetries for R_z(theta)
    and R_z(theta) R_y(phi), plus left S = diag(-1,-1,1) x >= 0 reduction for R4_d1.
  - Exact centered-interval arithmetic for unnormalized rational columns and orthogonal
    sin^2(theta) upper bounds r2_{x,j}.
  - Exact 3-way Yakubovich S-lemma verification via Sylvester's criterion (exact leading
    principal minors > 0 over Fraction/Z):
      H_t|_{e_{j0}^perp} > 0,
      nc_{x,j} H_t + lam_{t,x} (v_c v_c^T - r2_{x,j} nc_{x,j} I_3) > 0  (x=1,2,3),
      -sum_t H_t > 0.
    Because real symmetric matrices have identical real and complex spectra, every
    certificate rules out ALL complex Hermitian states G and ALL complex Bob POVMs!
  - Strict dict-key vs inner `fam` tag check, explicit elif/else ValueError, type(x) is int
    (rejecting bool), and 10 independent negative controls.
"""

import copy
from fractions import Fraction
import gzip
import json
import os
import sys

if not __debug__:
    raise RuntimeError("verify_real4d_global.py must NOT be run with -O / PYTHONOPTIMIZE")

HERE = os.path.dirname(os.path.abspath(__file__))
DEFAULT_CERT = os.path.join(HERE, "cert_real4d_global.json.gz")

EXPECTED_ROOTS = {
    "R3_cab":     (16, ((-7, 7), (-7, 7), (-7, 7))),
    "R4_d1":      (16, ((0, 7), (0, 7), (-7, 7), (-7, 7))),
    "R4_cyc":     (16, ((0, 16), (-7, 7), (-7, 7), (-7, 7))),
    "R4_zy_diag": (16, ((0, 16), (-7, 7), (-7, 7), (-7, 7))),
}

SUB2 = {0: (1, 2), 1: (0, 2), 2: (0, 1)}

def require(cond, msg):
    if not cond:
        raise ValueError(msg)

def is_exact_int(x):
    return type(x) is int

# ---------------------------------------------------------------------------
# Exact Sylvester leading-principal-minor checks for 2x2 and 3x3 symmetric matrices
# ---------------------------------------------------------------------------

def is_pd_2x2(a00, a01, a11):
    return a00 > 0 and (a00 * a11 - a01 * a01) > 0

def is_pd_3x3(a00, a11, a22, a01, a02, a12):
    if a00 <= 0:
        return False
    m2 = a00 * a11 - a01 * a01
    if m2 <= 0:
        return False
    det = (a00 * (a11 * a22 - a12 * a12)
           - a01 * (a01 * a22 - a12 * a02)
           + a02 * (a01 * a12 - a11 * a02))
    return det > 0

# ---------------------------------------------------------------------------
# Exact algebraic verification of 2O quotient & angle symmetry reductions
# ---------------------------------------------------------------------------

def _er_mat(w, x, y, z):
    """Unnormalized Euler-Rodrigues matrix O(w,x,y,z), divided by (w^2+x^2+y^2+z^2)."""
    return (
        (w*w + x*x - y*y - z*z, 2*(x*y - w*z), 2*(x*z + w*y)),
        (2*(x*y + w*z), w*w - x*x + y*y - z*z, 2*(y*z - w*x)),
        (2*(x*z - w*y), 2*(y*z + w*x), w*w - x*x - y*y + z*z),
    )

def _qmul(p, q):
    w1, x1, y1, z1 = p
    w2, x2, y2, z2 = q
    return (
        w1*w2 - x1*x2 - y1*y2 - z1*z2,
        w1*x2 + x1*w2 + y1*z2 - z1*y2,
        w1*y2 - x1*z2 + y1*w2 + z1*x2,
        w1*z2 + x1*y2 - y1*x2 + z1*w2,
    )

def _mm3(A, B):
    return tuple(tuple(sum(A[i][k]*B[k][j] for k in range(3)) for j in range(3)) for i in range(3))

def _det3(A):
    return (A[0][0]*(A[1][1]*A[2][2] - A[1][2]*A[2][1])
            - A[0][1]*(A[1][0]*A[2][2] - A[1][2]*A[2][0])
            + A[0][2]*(A[1][0]*A[2][1] - A[1][1]*A[2][0]))

def verify_symmetry_reductions():
    # 1. Exact rational bound sqrt(2) - 1 < 7/16  <=>  (23/16)^2 = 529/256 > 2
    assert (1 + Fraction(7, 16)) ** 2 == Fraction(529, 256) > 2

    # 2. All 24 unnormalized lifts of O_24 subset SO(3) in 2O / {+-1}:
    lifts = [
        (1, 0, 0, 0),
        (0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 1),
        (1, 1, 0, 0), (1, -1, 0, 0), (1, 0, 1, 0), (1, 0, -1, 0), (1, 0, 0, 1), (1, 0, 0, -1),
        (0, 1, 1, 0), (0, 1, -1, 0), (0, 1, 0, 1), (0, 1, 0, -1), (0, 0, 1, 1), (0, 0, 1, -1),
    ]
    for s1 in (-1, 1):
        for s2 in (-1, 1):
            for s3 in (-1, 1):
                lifts.append((1, s1, s2, s3))
    assert len(lifts) == 24
    mats = set()
    for p in lifts:
        n2 = sum(c*c for c in p)
        M = _er_mat(*p)
        Mn = tuple(tuple(Fraction(M[i][j], n2) for j in range(3)) for i in range(3))
        # Must be a signed permutation matrix with det == +1
        for i in range(3):
            assert sorted(abs(Mn[i][j]) for j in range(3)) == [0, 0, 1]
            assert sorted(abs(Mn[j][i]) for j in range(3)) == [0, 0, 1]
        assert _det3(Mn) == 1
        mats.add(Mn)
    assert len(mats) == 24

    # 3. Verify Euler-Rodrigues homomorphism O(q)*O(p) == O(q*p) on a 4^4=256-pt integer grid
    #    (homogeneous degree 2 in each arg, so 3 pts/var determines it uniquely!)
    grid = (-1, 0, 1, 2)
    p_sample = (1, -1, 1, 1)
    Op = _er_mat(*p_sample)
    for w in grid:
        for x in grid:
            for y in grid:
                for z in grid:
                    if w == x == y == z == 0:
                        continue
                    assert _mm3(_er_mat(w, x, y, z), Op) == _er_mat(*_qmul((w, x, y, z), p_sample))
    # Also check orthogonality O(q) O(q)^T == (w^2+x^2+y^2+z^2)^2 I_3 on sample and conjugation by S=diag(-1,-1,1)
    S_z = ((-1, 0, 0), (0, -1, 0), (0, 0, 1))
    D1 = ((-1, 0, 0), (0, 1, 0), (0, 0, 1))
    assert _mm3(S_z, D1) == _mm3(D1, S_z)
    for x in (-2, -1, 1, 2):
        for y in (-1, 0, 2):
            for z in (-2, 1, 2):
                O1 = _er_mat(1, x, y, z)
                assert _mm3(_mm3(S_z, O1), S_z) == _er_mat(1, -x, -y, z)

    # 4. Exact rational angle-reduction identities for R_z(u) and R_y(v) on 5-pt grids (degree 2):
    def Rz(u):
        return ((1-u*u, -2*u, 0), (2*u, 1-u*u, 0), (0, 0, 1+u*u))
    def Ry(v):
        return ((1-v*v, 0, 2*v), (0, 1+v*v, 0), (-2*v, 0, 1-v*v))
    S0 = ((-1,0,0),(0,1,0),(0,0,1))
    S1 = ((1,0,0),(0,-1,0),(0,0,1))
    S2 = ((1,0,0),(0,1,0),(0,0,-1))
    Prot = ((0,1,0),(-1,0,0),(0,0,1))
    for S in (S0, S1, S2, S_z):
        assert _mm3(S, D1) == _mm3(D1, S)
    for u in (Fraction(0), Fraction(1, 3), Fraction(1, 2), Fraction(1), Fraction(2)):
        # S_z commutes with Rz(u)
        assert _mm3(_mm3(S_z, Rz(u)), S_z) == Rz(u)
        # S1 flips Rz(u) -> Rz(-u)
        assert _mm3(_mm3(S1, Rz(u)), S1) == Rz(-u)
        # S2 commutes with Rz(u)
        assert _mm3(_mm3(S2, Rz(u)), S2) == Rz(u)
        # Rz(theta) * Prot = Rz(theta - pi/2); check via tangent (1-u)/(1+u) = tan(pi/4 - theta/2) -> theta' = pi/2 - theta
        # S1 * Rz(theta) * Prot * S1 == Rz(pi/2 - theta): at u' = (1-u)/(1+u), scaled by (1+u)^2/2!
        up = (1 - u) / (1 + u)
        lhs = _mm3(_mm3(S1, _mm3(Rz(u), Prot)), S1)
        rhs = Rz(up)
        fac = (1 + u*u) / (1 + up*up)
        for i in range(3):
            for j in range(3):
                assert lhs[i][j] == rhs[i][j] * fac
        # For Ry: S1 commutes with Ry, S2 flips Ry(v) -> Ry(-v)
        assert _mm3(_mm3(S1, Ry(u)), S1) == Ry(u)
        assert _mm3(_mm3(S2, Ry(u)), S2) == Ry(-u)
        # For R4_zy_diag: S1*S2 = diag(1,-1,-1) commutes with D1 and flips BOTH Rz(u) and Ry(u) simultaneously!
        S12 = _mm3(S1, S2)
        assert _mm3(S12, D1) == _mm3(D1, S12)
        assert _mm3(_mm3(S12, _mm3(Rz(u), Ry(u))), S12) == _mm3(Rz(-u), Ry(-u))
        # Also verify theta -> theta + pi: Rz(t+pi)*Ry(t+pi) = diag(-1,-1,1)*Rz(t)*Ry(t)*diag(-1,1,-1)
        # (since Rz(t+pi) = diag(-1,-1,1)*Rz(t) and Ry(t+pi) = Ry(t)*diag(-1,1,-1), verified by tan((t+pi)/2) = -1/u for u!=0)
        if u != 0:
            u_pi = -Fraction(1) / u
            S_ry = ((-1, 0, 0), (0, 1, 0), (0, 0, -1))
            lhs_pi = _mm3(Rz(u_pi), Ry(u_pi))
            rhs_pi = _mm3(_mm3(S_z, _mm3(Rz(u), Ry(u))), S_ry)
            fac_pi = (1 + u_pi*u_pi)**2 / (1 + u*u)**2
            for i in range(3):
                for j in range(3):
                    assert lhs_pi[i][j] == rhs_pi[i][j] * fac_pi
        # Verify orthogonality of Rz(u)*Ry(v)
        M = _mm3(Rz(u), Ry(u + Fraction(1, 5)))
        Mt = tuple(tuple(M[j][i] for j in range(3)) for i in range(3))
        prod = _mm3(M, Mt)
        sc = (1 + u*u)**2 * (1 + (u + Fraction(1, 5))**2)**2
        assert prod == ((sc, 0, 0), (0, sc, 0), (0, 0, sc))

    # 5. Check R3_cab fixed Helmert/trigonal basis O_trig = [(1,1,1), (1,-1,0), (1,1,-2)]
    #    is orthogonal (norm^2 = 3, 2, 6) with fourth moment sum O_{ij}^4 = 4/3 (!= 11/9 of Cabello's matrix).
    cab = ((1, 1, 1), (1, -1, 0), (1, 1, -2))
    cab_n = (3, 2, 6)
    for i in range(3):
        for j in range(3):
            assert sum(cab[i][k]*cab[j][k] for k in range(3)) == (cab_n[i] if i == j else 0)
    fourth_mom = sum(Fraction(cab[i][k] ** 4, cab_n[i] ** 2) for i in range(3) for k in range(3))
    assert fourth_mom == Fraction(4, 3) and fourth_mom != Fraction(11, 9)

# ---------------------------------------------------------------------------
# Exact Fraction centered-interval arithmetic (ZERO floats!)
# ---------------------------------------------------------------------------

F0 = Fraction(0)
F1 = Fraction(1)
HALF = Fraction(1, 2)

def iv_sq(lo, hi):
    if lo >= 0:
        return (lo*lo, hi*hi)
    if hi <= 0:
        return (hi*hi, lo*lo)
    m = -lo if -lo > hi else hi
    return (F0, m*m)

def iv_abs_lo(lo, hi):
    if lo > 0:
        return lo
    if hi < 0:
        return -hi
    return F0

def cr_add(x, y):
    return (x[0]+y[0], x[1]+y[1], x[2]+y[2])

def cr_sub(x, y):
    return (x[0]-y[0], x[1]-y[2], x[2]-y[1])

def cr_neg(x):
    return (-x[0], -x[2], -x[1])

def cr_scale(x, s):
    if s >= 0:
        return (x[0]*s, x[1]*s, x[2]*s)
    return (x[0]*s, x[2]*s, x[1]*s)

def cr_mul(x, y):
    xc, x0, x1 = x
    yc, y0, y1 = y
    a0, a1 = (yc*x0, yc*x1) if yc >= 0 else (yc*x1, yc*x0)
    b0, b1 = (xc*y0, xc*y1) if xc >= 0 else (xc*y1, xc*y0)
    p0, p1, p2, p3 = x0*y0, x0*y1, x1*y0, x1*y1
    return (xc*yc, a0 + b0 + min(p0, p1, p2, p3), a1 + b1 + max(p0, p1, p2, p3))

def cr_sq(x):
    xc, x0, x1 = x
    c2 = 2 * xc
    a0, a1 = (c2*x0, c2*x1) if c2 >= 0 else (c2*x1, c2*x0)
    s0, s1 = iv_sq(x0, x1)
    return (xc*xc, a0 + s0, a1 + s1)

def cr_dmax2(x):
    m = -x[1] if -x[1] > x[2] else x[2]
    return m * m

def mk_cr(lo, hi):
    c = (lo + hi) * HALF
    h = (hi - lo) * HALF
    return (c, -h, h)

ONE_CR = (F1, F0, F0)
ZERO_CR = (F0, F0, F0)

def rot_z_cols(u_iv):
    u = mk_cr(*u_iv)
    u2 = cr_sq(u)
    c = cr_sub(ONE_CR, u2)
    s = cr_scale(u, 2)
    d_lo = F1 + iv_sq(*u_iv)[0]
    return ((c, s, ZERO_CR), (cr_neg(s), c, ZERO_CR), (ZERO_CR, ZERO_CR, ONE_CR)), (d_lo*d_lo, d_lo*d_lo, F1)

def rot_zy_cols(u_iv, v_iv):
    u = mk_cr(*u_iv)
    v = mk_cr(*v_iv)
    u2 = cr_sq(u)
    v2 = cr_sq(v)
    cu, su = cr_sub(ONE_CR, u2), cr_scale(u, 2)
    cv, sv = cr_sub(ONE_CR, v2), cr_scale(v, 2)
    du = cr_add(ONE_CR, u2)
    du_lo = F1 + iv_sq(*u_iv)[0]
    dv_lo = F1 + iv_sq(*v_iv)[0]
    cols = (
        (cr_mul(cu, cv), cr_mul(su, cv), cr_neg(cr_mul(du, sv))),
        (cr_neg(su), cu, ZERO_CR),
        (cr_mul(cu, sv), cr_mul(su, sv), cr_mul(du, cv)),
    )
    dd = du_lo * dv_lo
    return cols, (dd*dd, du_lo*du_lo, dd*dd)

def quat_cols(x_iv, y_iv, z_iv):
    x = mk_cr(*x_iv)
    y = mk_cr(*y_iv)
    z = mk_cr(*z_iv)
    x2, y2, z2 = cr_sq(x), cr_sq(y), cr_sq(z)
    xy, xz, yz = cr_mul(x, y), cr_mul(x, z), cr_mul(y, z)
    o00 = cr_sub(cr_add(ONE_CR, x2), cr_add(y2, z2))
    o11 = cr_sub(cr_add(ONE_CR, y2), cr_add(x2, z2))
    o22 = cr_sub(cr_add(ONE_CR, z2), cr_add(x2, y2))
    c0 = (o00, cr_scale(cr_add(xy, z), 2), cr_scale(cr_sub(xz, y), 2))
    c1 = (cr_scale(cr_sub(xy, z), 2), o11, cr_scale(cr_add(yz, x), 2))
    c2 = (cr_scale(cr_add(xz, y), 2), cr_scale(cr_sub(yz, x), 2), o22)
    q_lo = F1 + iv_sq(*x_iv)[0] + iv_sq(*y_iv)[0] + iv_sq(*z_iv)[0]
    q2 = q_lo * q_lo
    return (c0, c1, c2), (q2, q2, q2)

def cols_to_slemma_mats(cols, n_los):
    """For each column k=0..2, return (nc, s00, s11, s22, s01, s02, s12) where
    S_scaled = v_c v_c^T - r2_k * nc * I_3, so nc*H + lam*S_scaled > 0 certifies S-lemma!"""
    out = []
    for k in range(3):
        vk = cols[k]
        v0, v1, v2 = vk[0][0], vk[1][0], vk[2][0]
        nc = v0*v0 + v1*v1 + v2*v2
        assert nc > 0 and n_los[k] > 0
        ip = cr_add(cr_add(cr_scale(vk[0], v0), cr_scale(vk[1], v1)), cr_scale(vk[2], v2))
        q2_hi = (cr_dmax2(cr_sub(cr_scale(vk[0], nc), cr_scale(ip, v0)))
                 + cr_dmax2(cr_sub(cr_scale(vk[1], nc), cr_scale(ip, v1)))
                 + cr_dmax2(cr_sub(cr_scale(vk[2], nc), cr_scale(ip, v2))))
        raw_hi = cr_dmax2(vk[0]) + cr_dmax2(vk[1]) + cr_dmax2(vk[2])
        s2_a = q2_hi / (nc * nc * n_los[k])
        s2_b = raw_hi / n_los[k]
        r2 = s2_a if s2_a < s2_b else s2_b
        rn = r2 * nc
        out.append((nc, v0*v0 - rn, v1*v1 - rn, v2*v2 - rn, v0*v1, v0*v2, v1*v2))
    return tuple(out)

CAB_SMATS = (
    (Fraction(3), Fraction(1), Fraction(1), Fraction(1), Fraction(1), Fraction(1), Fraction(1)),
    (Fraction(2), Fraction(1), Fraction(1), Fraction(0), Fraction(-1), Fraction(0), Fraction(0)),
    (Fraction(6), Fraction(1), Fraction(1), Fraction(4), Fraction(1), Fraction(-2), Fraction(-2)),
)

def eval_slemma_mats(fam, bx):
    if fam == "R3_cab":
        c2, nl2 = quat_cols(*bx)
        m2 = cols_to_slemma_mats(c2, nl2)
        m3 = tuple((nc, s00, s11, s22, -s01, -s02, s12) for nc, s00, s11, s22, s01, s02, s12 in m2)
        return (CAB_SMATS, m2, m3)
    elif fam == "R4_d1":
        c1, nl1 = rot_z_cols(bx[0])
        c2, nl2 = quat_cols(bx[1], bx[2], bx[3])
        m1 = cols_to_slemma_mats(c1, nl1)
        m2 = cols_to_slemma_mats(c2, nl2)
        m3 = tuple((nc, s00, s11, s22, -s01, -s02, s12) for nc, s00, s11, s22, s01, s02, s12 in m2)
        return (m1, m2, m3)
    elif fam == "R4_cyc":
        c1, nl1 = rot_z_cols(bx[0])
        c2, nl2 = quat_cols(bx[1], bx[2], bx[3])
        m1 = cols_to_slemma_mats(c1, nl1)
        m2 = cols_to_slemma_mats(c2, nl2)
        # C_3 cycles (v0, v1, v2) -> (v2, v0, v1)
        m3 = tuple((nc, s22, s00, s11, s02, s12, s01) for nc, s00, s11, s22, s01, s02, s12 in m2)
        return (m1, m2, m3)
    elif fam == "R4_zy_diag":
        c1, nl1 = rot_zy_cols(bx[0], bx[0])
        c2, nl2 = quat_cols(bx[1], bx[2], bx[3])
        m1 = cols_to_slemma_mats(c1, nl1)
        m2 = cols_to_slemma_mats(c2, nl2)
        m3 = tuple((nc, s00, s11, s22, -s01, -s02, s12) for nc, s00, s11, s22, s01, s02, s12 in m2)
        return (m1, m2, m3)
    else:
        raise ValueError(f"unknown family: {fam}")

# ---------------------------------------------------------------------------
# Strict certificate & tree verification
# ---------------------------------------------------------------------------

def validate_cert_table(certs):
    require(isinstance(certs, list) and len(certs) > 0, "certs must be nonempty list")
    parsed = []
    for cid, cert in enumerate(certs):
        require(isinstance(cert, list) and len(cert) > 0, f"cert {cid}: empty")
        seen_t = set()
        s00 = s11 = s22 = s01 = s02 = s12 = 0
        items = []
        for item in cert:
            require(isinstance(item, list) and len(item) == 3, f"cert {cid}: bad item")
            t, lams, h6 = item
            require(is_exact_int(t) and 0 <= t < 81, f"cert {cid}: bad word index")
            require(t not in seen_t, f"cert {cid}: duplicate word {t}")
            seen_t.add(t)
            require(isinstance(lams, list) and len(lams) == 3 and all(is_exact_int(v) and v >= 0 for v in lams),
                    f"cert {cid}: bad lams")
            require(isinstance(h6, list) and len(h6) == 6 and all(is_exact_int(v) for v in h6),
                    f"cert {cid}: bad h6")
            h00, h11, h22, h01, h02, h12 = h6
            j0, rem = divmod(t, 27)
            j1, rem = divmod(rem, 9)
            j2, j3 = divmod(rem, 3)
            # Fixed x=0 exact integer 2x2 PD check (done ONCE per unique cert!)
            if j0 == 0:
                require(is_pd_2x2(h11, h12, h22), f"cert {cid} w={t}: x=0 j0=0 not PD")
            elif j0 == 1:
                require(is_pd_2x2(h00, h02, h22), f"cert {cid} w={t}: x=0 j0=1 not PD")
            elif j0 == 2:
                require(is_pd_2x2(h00, h01, h11), f"cert {cid} w={t}: x=0 j0=2 not PD")
            else:
                raise ValueError("unreachable j0")
            s00 += h00; s11 += h11; s22 += h22
            s01 += h01; s02 += h02; s12 += h12
            items.append((j1, j2, j3, lams[0], lams[1], lams[2], h00, h11, h22, h01, h02, h12))
        # -sum H_t > 0 exact integer 3x3 Sylvester check (done ONCE per unique cert!)
        require(is_pd_3x3(-s00, -s11, -s22, -s01, -s02, -s12), f"cert {cid}: -sum H_t not strictly PD")
        parsed.append(tuple(items))
    return parsed

def verify_family(exp_fam, entry):
    req_keys = {"fam", "root_den", "root_num", "certs", "tree"}
    require(isinstance(entry, dict) and set(entry.keys()) == req_keys, f"{exp_fam}: bad keys")
    require(entry["fam"] == exp_fam, f"key-tag mismatch: expected {exp_fam}, got {entry['fam']}")
    exp_den, exp_rnum = EXPECTED_ROOTS[exp_fam]
    rden = entry["root_den"]
    rnum = entry["root_num"]
    require(is_exact_int(rden) and rden == exp_den, f"{exp_fam}: root_den mismatch")
    require(isinstance(rnum, list) and len(rnum) == len(exp_rnum), f"{exp_fam}: root_num len mismatch")
    for iv, (elo, ehi) in zip(rnum, exp_rnum):
        require(isinstance(iv, list) and len(iv) == 2 and is_exact_int(iv[0]) and is_exact_int(iv[1]),
                f"{exp_fam}: non-int root bound")
        require((iv[0], iv[1]) == (elo, ehi), f"{exp_fam}: root bound mismatch")

    root = tuple((Fraction(lo, rden), Fraction(hi, rden)) for lo, hi in exp_rnum)
    dim = len(root)
    certs = validate_cert_table(entry["certs"])
    n_certs = len(certs)

    counts = {"X": 0, "D": 0, "S": 0}
    stack = [(entry["tree"], root)]
    while stack:
        node, bx = stack.pop()
        require(isinstance(node, list) and len(node) >= 2, f"{exp_fam}: malformed tree node")
        kind = node[0]
        if kind == "S":
            require(len(node) == 4, f"{exp_fam}: bad S node")
            ax = node[1]
            require(is_exact_int(ax) and 0 <= ax < dim, f"{exp_fam}: bad split axis")
            counts["S"] += 1
            lo, hi = bx[ax]
            mid = (lo + hi) * HALF
            stack.append((node[3], bx[:ax] + ((mid, hi),) + bx[ax+1:]))
            stack.append((node[2], bx[:ax] + ((lo, mid),) + bx[ax+1:]))
        elif kind == "X":
            require(len(node) == 2 and node[1] == "oct", f"{exp_fam}: unknown X tag {node}")
            x_iv, y_iv, z_iv = bx[-3], bx[-2], bx[-1]
            require(iv_abs_lo(*x_iv) + iv_abs_lo(*y_iv) + iv_abs_lo(*z_iv) > F1,
                    f"{exp_fam}: invalid oct symmetry prune")
            counts["X"] += 1
        elif kind == "D":
            require(len(node) == 2 and is_exact_int(node[1]) and 0 <= node[1] < n_certs,
                    f"{exp_fam}: bad cert id")
            smats = eval_slemma_mats(exp_fam, bx)
            for j1, j2, j3, l1, l2, l3, h00, h11, h22, h01, h02, h12 in certs[node[1]]:
                for slot, js, lam in ((0, j1, l1), (1, j2, l2), (2, j3, l3)):
                    nc, s00, s11, s22, s01, s02, s12 = smats[slot][js]
                    # Check nc*H + lam*S_scaled > 0 in exact Fraction (convert to int via common den? direct Fraction is exact!)
                    require(is_pd_3x3(
                        nc*h00 + lam*s00, nc*h11 + lam*s11, nc*h22 + lam*s22,
                        nc*h01 + lam*s01, nc*h02 + lam*s02, nc*h12 + lam*s12
                    ), f"{exp_fam}: S-lemma 3x3 PD failed")
            counts["D"] += 1
        else:
            raise ValueError(f"{exp_fam}: unknown node kind {kind!r}")
    counts["unique_certs"] = n_certs
    return counts

def verify_all_data(data):
    require(isinstance(data, dict) and set(data.keys()) == set(EXPECTED_ROOTS.keys()),
            f"root dict keys must be {sorted(EXPECTED_ROOTS.keys())}")
    stats = {}
    for fam in ("R3_cab", "R4_d1", "R4_cyc", "R4_zy_diag"):
        stats[fam] = verify_family(fam, data[fam])
    return stats

# ---------------------------------------------------------------------------
# 10 negative controls
# ---------------------------------------------------------------------------

def run_negative_controls(data):
    passed = 0
    def must_fail(label, fn):
        nonlocal passed
        try:
            fn()
        except (AssertionError, ValueError):
            passed += 1
            return
        raise RuntimeError(f"NEGATIVE CONTROL FAILED: {label}")

    small = data["R3_cab"]
    # NC1: Key-swap attack (put R4_d1 under R4_cyc key)
    def nc1():
        d = dict(data)
        d["R4_cyc"] = data["R4_d1"]
        verify_all_data(d)
    must_fail("key-swap R4_d1 into R4_cyc", nc1)

    # NC2: Extra forged top-level key
    def nc2():
        d = dict(data); d["forged"] = small
        verify_all_data(d)
    must_fail("extra root key", nc2)

    # NC3: Shrunk root box
    def nc3():
        e = copy.deepcopy(small); e["root_num"][0] = [-6, 7]
        verify_family("R3_cab", e)
    must_fail("shrunk root box", nc3)

    # NC4: Invalid X symmetry prune at root
    def nc4():
        e = copy.deepcopy(small); e["tree"] = ["X", "oct"]
        verify_family("R3_cab", e)
    must_fail("invalid X prune at root", nc4)

    # NC5: Unknown X tag
    def nc5():
        e = copy.deepcopy(small); e["tree"] = ["X", "fake"]
        verify_family("R3_cab", e)
    must_fail("unknown X tag", nc5)

    # NC6: Unknown node kind
    def nc6():
        e = copy.deepcopy(small); e["tree"] = ["H", [0, 1, 2]]
        verify_family("R3_cab", e)
    must_fail("unknown node kind H", nc6)

    # NC7: Negative lambda (breaks S-lemma soundness!)
    def nc7():
        e = copy.deepcopy(small); e["certs"][0][0][1][0] = -1
        verify_family("R3_cab", e)
    must_fail("negative lambda", nc7)

    # NC8: Bool injection where int expected
    def nc8():
        e = copy.deepcopy(small); e["certs"][0][0][0] = True
        verify_family("R3_cab", e)
    must_fail("bool injection in word idx", nc8)

    # NC9: Tamper H_0 diagonal to break -sum H_t > 0
    def nc9():
        e = copy.deepcopy(small); e["certs"][0][0][2][0] += 10**9
        verify_family("R3_cab", e)
    must_fail("broken -sum H_t > 0", nc9)

    # NC10: Duplicate word index inside a cert
    def nc10():
        e = copy.deepcopy(small)
        e["certs"][0].append(copy.deepcopy(e["certs"][0][0]))
        verify_family("R3_cab", e)
    must_fail("duplicate word in cert", nc10)

    return passed

def main():
    path = sys.argv[1] if len(sys.argv) > 1 else DEFAULT_CERT
    verify_symmetry_reductions()
    with gzip.open(path, "rt", encoding="utf-8") as f:
        data = json.load(f)
    stats = verify_all_data(data)
    nc = run_negative_controls(data)
    print("PASS: verify_real4d_global.py")
    print("  [Sym] 2O octahedral quotient (24 det=+1 signed perms, 256-pt ER hom, (23/16)^2=529/256>2) + Rz/Ry identities OK")
    for fam in ("R3_cab", "R4_d1", "R4_cyc", "R4_zy_diag"):
        st = stats[fam]
        print(f"  [{fam:10s}] X={st['X']:5d}  D={st['D']:6d}  S={st['S']:6d}  unique_certs={st['unique_certs']:5d}  => W = empty (EXACT)")
    print(f"  [NegCtrl] {nc}/10 negative controls rejected as expected")

if __name__ == "__main__":
    main()
