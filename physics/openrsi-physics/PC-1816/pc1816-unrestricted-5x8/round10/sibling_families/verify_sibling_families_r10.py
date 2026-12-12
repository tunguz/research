#!/usr/bin/env python3
"""Standalone stock-stdlib ZERO-FLOAT exact verifier for PC-1816 Round 10 Line 2:
`round10/sibling_families/` — Exact Classification, 1-Axis Global Continuum Uniqueness,
and All-State / Non-Maximal-Only Algebraic Certificates across All Sibling Diagonal Phase Families.

Requirements enforced:
- Stock /usr/bin/python3 -B (Python 3.9.6) stdlib ONLY (zero shared/repo imports).
- ZERO float literals and ZERO float() calls anywhere in this file (AST-verifiable).
- Rejects -O / -OO, PYTHONOPTIMIZE != ""/"0", and any unexpected CLI arguments.
- Strict JSON parser rejecting duplicate keys, floats in exact certs, and NaN/Infinity.
- Strict type(x) is int checks (rejecting bool, float, str, None).

Sections verified:
  [1/7] Theorem S1: Complete exact classification of all 29 diagonal subgroups H <= PU(3)
        of orders |H| in {3, 4, 5, 6} into 10 S_3-classes, conjugation-invariance, and exact
        Fourier F_3 stabilizer dichotomy (incl. exact ray-by-ray H_6_1(F_3) ~= H_6_0(F_3) = F7).
  [2/7] Theorem S2: Exact 14-variable integer multivariate polynomial proof of the Global
        1-Axis Continuum Uniqueness & All-State Inequality Theorem for ALL H_{n,0} (n >= 1,
        all U in U(3), all G in W_C) + exact Haagerup 3x3 complex Hadamard uniqueness.
  [3/7] Exact live positive controls (5 games, 0 uncovered words, exact POVM completeness):
        Hesse 4x12 (H_3_0(F_3)), Cabello 5x9 (H_4_1(F_3)), Real 5x11 (H_4_1(H_0)),
        Fourier F7 7x7 (H_6_0(F_3)), and H_6_1(F_3) 7x7 (mapped via row swap 1 <-> 2).
  [4/7] Exact Cert 1 (`certs/cert_w_empty_siblings_r10.json.gz`):
        5 zero-float Farkas dual W_C = empty proofs over Q(i, sqrt(3)):
        H_3_1(H_0), H_3_1(U_Qi_345), H_3_0(H_0), H_4_0(H_0), H_4_2(H_0).
  [5/7] Exact Cert 2 (`certs/cert_h40_f3_allstate_q12.json.gz`):
        Complete ALL-STATE solution of H_4_0(F_3) (m=5, C_4 1-axis):
        exact W_C = {I_3/3} (18 traceless cuts sum==0 rank==8 + 72 C_4-orbits -> 243/243 words)
        + exact ALL-STATE 17-clique (136/136 pairs) => min_POVM >= f_cov >= 17.
  [6/7] Exact Cert 3 (`certs/cert_h42_f3_allstate_q12.json.gz`) & Cert 4 (`certs/cert_nonmax_only_h60_q12.json.gz`):
        - H_4_2(F_3) (m=5, C_4 <diag(1,i,-1)>): exact 1D line segment theorem
          W_C = conv{I_3/3, diag(4/11, 3/11, 4/11)} (24 segment cuts sum==0 rank==7 + H_bot + H_top
          + 72 C_4-orbits at BOTH endpoints -> 243/243 words each) + exact ALL-STATE 11-clique
          (55/55 pairs separating BOTH endpoints simultaneously) => min_POVM >= f_cov >= 11.
        - H_6_0(U_Qi_2021) (m=7, C_6 1-axis at Gaussian-rational U in Q(i)):
          exact I_3/3 not in W_C (Tr = -183,767 < 0) + exact G_0 = diag(3/10, 3/10, 4/10) in W_C
          (390 C_6-orbits -> 2,187/2,187 words) + exact 10-clique at G_0 (45/45 pairs) => min >= 10.
  [7/7] Summary JSON reconciliation (`results/sibling_families_summary_r10.json`) &
        41 non-vacuous hostile negative controls routed through actual verifier functions.
"""
import copy
import gzip
import hashlib
import itertools
import json
import math
import os
import sys
import time
from fractions import Fraction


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
# Strict JSON loaders (reject dup keys, NaN/Inf, and floats on exact certs!)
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
# Exact arithmetic in Z[i, sqrt(3)] / Q(i, sqrt(3)) = Q(zeta_12)
# Element (a, b, c, d) = a + b*i + c*sqrt(3) + d*i*sqrt(3)
# ==============================================================================
Q12_0 = (0, 0, 0, 0)
Q12_1 = (1, 0, 0, 0)
Q12_2 = (2, 0, 0, 0)
Q12_2W = (-1, 0, 0, 1)
Q12_2W2 = (-1, 0, 0, -1)


def q12_add(x, y):
    return (x[0] + y[0], x[1] + y[1], x[2] + y[2], x[3] + y[3])


def q12_sub(x, y):
    return (x[0] - y[0], x[1] - y[1], x[2] - y[2], x[3] - y[3])


def q12_neg(x):
    return (-x[0], -x[1], -x[2], -x[3])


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


def q12_scale_int(k, x):
    return (k * x[0], k * x[1], k * x[2], k * x[3])


def q12_is_zero(x):
    return x[0] == 0 and x[1] == 0 and x[2] == 0 and x[3] == 0


def q12_is_real(x):
    return x[1] == 0 and x[3] == 0


def q12_real_sign(a, c):
    """Exact sign of a + c*sqrt(3) in {-1, 0, +1} for exact int/Fraction a, c."""
    if a == 0 and c == 0:
        return 0
    if a >= 0 and c >= 0:
        return 1
    if a <= 0 and c <= 0:
        return -1
    lhs = a * a
    rhs = 3 * c * c
    if a > 0:
        return 1 if lhs > rhs else (-1 if lhs < rhs else 0)
    return 1 if rhs > lhs else (-1 if rhs < lhs else 0)


def q12_vec_dot(u, v):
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


def q12_gcd_vec(v):
    g = 0
    for x in v:
        for t in x:
            g = math.gcd(g, abs(t))
    if g <= 1:
        return v
    return tuple(tuple(t // g for t in x) for x in v)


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
    m = len(A)
    n = len(A[0])
    return [[q12_conj(A[i][j]) for i in range(m)] for j in range(n)]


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
    if q12_real_sign(M[0][0][0], M[0][0][2]) <= 0:
        return False
    d = q12_det2(M)
    return q12_is_real(d) and q12_real_sign(d[0], d[2]) > 0


def q12_is_psd_2x2(M):
    if not (q12_is_real(M[0][0]) and q12_is_real(M[1][1]) and M[0][1] == q12_conj(M[1][0])):
        return False
    if q12_real_sign(M[0][0][0], M[0][0][2]) < 0 or q12_real_sign(M[1][1][0], M[1][1][2]) < 0:
        return False
    d = q12_det2(M)
    return q12_is_real(d) and q12_real_sign(d[0], d[2]) >= 0


def q12_is_pd_3x3(M):
    for i in range(3):
        if not q12_is_real(M[i][i]):
            return False
        for j in range(i + 1, 3):
            if M[i][j] != q12_conj(M[j][i]):
                return False
    if q12_real_sign(M[0][0][0], M[0][0][2]) <= 0:
        return False
    d2 = q12_det2([[M[0][0], M[0][1]], [M[1][0], M[1][1]]])
    if not (q12_is_real(d2) and q12_real_sign(d2[0], d2[2]) > 0):
        return False
    d3 = q12_det3(M)
    return q12_is_real(d3) and q12_real_sign(d3[0], d3[2]) > 0


def q12_quad_form(v, H):
    Hv = []
    for i in range(3):
        s = Q12_0
        for j in range(3):
            s = q12_add(s, q12_mul(H[i][j], v[j]))
        Hv.append(s)
    return q12_vec_dot(v, Hv)


def q12_tr_prod(H, G):
    s = Q12_0
    for i in range(3):
        for j in range(3):
            s = q12_add(s, q12_mul(H[i][j], G[j][i]))
    return s


def q12_perp_basis(B_rays, a_idx):
    cols = [B_rays[j] for j in range(3) if j != a_idx]
    return [[cols[0][r], cols[1][r]] for r in range(3)]


def q12_restrict_2x2(H, B_cols):
    return q12_mat_mul(q12_mat_dag(B_cols), q12_mat_mul(H, B_cols))


def unpack_herm_q12(p, label):
    req(type(p) is list and len(p) == 18, f"{label}: expected 18-int packed Hermitian")
    vals = [req_int(x, f"{label}[{i}]") for i, x in enumerate(p)]
    h00 = (vals[0], 0, vals[1], 0)
    h11 = (vals[2], 0, vals[3], 0)
    h22 = (vals[4], 0, vals[5], 0)
    h01 = (vals[6], vals[7], vals[8], vals[9])
    h02 = (vals[10], vals[11], vals[12], vals[13])
    h12 = (vals[14], vals[15], vals[16], vals[17])
    return [
        [h00, h01, h02],
        [q12_conj(h01), h11, h12],
        [q12_conj(h02), q12_conj(h12), h22],
    ]


def unpack_vec_q12(raw, label):
    req(type(raw) is list and len(raw) == 3, f"{label}: expected 3-vector")
    out = []
    for r, entry in enumerate(raw):
        req(type(entry) is list and len(entry) == 4, f"{label}[{r}]: expected 4-tuple")
        out.append(tuple(req_int(t, f"{label}[{r}][{j}]") for j, t in enumerate(entry)))
    return tuple(out)


def phase_q12(k, n):
    k = k % n
    if n == 3:
        return [Q12_2, Q12_2W, Q12_2W2][k]
    if n == 4:
        return [(2, 0, 0, 0), (0, 2, 0, 0), (-2, 0, 0, 0), (0, -2, 0, 0)][k]
    if n == 6:
        return [(2, 0, 0, 0), (1, 0, 0, 1), (-1, 0, 0, 1), (-2, 0, 0, 0), (-1, 0, 0, -1), (1, 0, 0, -1)][k]
    raise CertError(f"Unsupported phase order for Q(i,sqrt(3)): {n}")


def exact_U_F3():
    return [
        (Q12_2, Q12_2, Q12_2),
        (Q12_2, Q12_2W, Q12_2W2),
        (Q12_2, Q12_2W2, Q12_2W),
    ]


def exact_U_Qi_ckm(ca, sa, da, cb, sb, db, cc, sc, dc):
    Q12_I = (0, 1, 0, 0)
    M1 = [
        [(cb * ca, 0, 0, 0), (cb * sa, 0, 0, 0), (sb * da, 0, 0, 0)],
        [(-db * sa, 0, 0, 0), (db * ca, 0, 0, 0), Q12_0],
        [(-sb * ca, 0, 0, 0), (-sb * sa, 0, 0, 0), (cb * da, 0, 0, 0)],
    ]
    M2 = [M1[0], [q12_mul(Q12_I, x) for x in M1[1]], M1[2]]
    R23 = [
        [(dc, 0, 0, 0), Q12_0, Q12_0],
        [Q12_0, (cc, 0, 0, 0), (sc, 0, 0, 0)],
        [Q12_0, (-sc, 0, 0, 0), (cc, 0, 0, 0)],
    ]
    U_mat = q12_mat_mul(R23, M2)
    return [tuple(U_mat[r][c] for r in range(3)) for c in range(3)]


def exact_U_H0():
    return [
        ((1, 0, 0, 0), (2, 0, 0, 0), (2, 0, 0, 0)),
        ((2, 0, 0, 0), (1, 0, 0, 0), (-2, 0, 0, 0)),
        ((2, 0, 0, 0), (-2, 0, 0, 0), (1, 0, 0, 0)),
    ]


def build_and_check_bases_q12(H_order, H_elements, U_cols_raw, label):
    n = req_int(H_order, f"{label}.H_order")
    req(n in (3, 4, 6), f"{label}: invalid H_order {n}")
    req(type(H_elements) is list and len(H_elements) == n, f"{label}: H_elements len != {n}")
    elems = []
    for idx, el in enumerate(H_elements):
        req(type(el) is list and len(el) == 3, f"{label}.H_elements[{idx}]")
        t = tuple(req_int(x, f"{label}.H_elements[{idx}][{j}]") for j, x in enumerate(el))
        req(t[0] == 0 and 0 <= t[1] < n and 0 <= t[2] < n, f"{label}: unnormalized elem {t}")
        elems.append(t)
    # Check exact subgroup closure of H_elements in PT_n(3)
    eset = set(elems)
    req(len(eset) == n and (0, 0, 0) in eset, f"{label}: invalid subgroup elements")
    for x in elems:
        for y in elems:
            s = (0, (x[1] + y[1]) % n, (x[2] + y[2]) % n)
            req(s in eset, f"{label}: subgroup not closed under addition")

    req(type(U_cols_raw) is list and len(U_cols_raw) == 3, f"{label}: expected 3 columns in U_cols_q12")
    U_cols = [unpack_vec_q12(col, f"{label}.U[{c}]") for c, col in enumerate(U_cols_raw)]
    # Check exact orthogonality & uniform nonzero norm^2 of U_cols (so U is proportional to a unitary!)
    n0 = q12_vec_dot(U_cols[0], U_cols[0])
    req(q12_is_real(n0) and q12_real_sign(n0[0], n0[2]) > 0, f"{label}: zero/nonreal U col norm")
    for i in range(3):
        ni = q12_vec_dot(U_cols[i], U_cols[i])
        req(ni == n0, f"{label}: non-uniform U col norms ({ni} != {n0})")
        for j in range(i + 1, 3):
            req(q12_is_zero(q12_vec_dot(U_cols[i], U_cols[j])), f"{label}: U cols {i},{j} not orthogonal")

    bases = [[(Q12_1, Q12_0, Q12_0), (Q12_0, Q12_1, Q12_0), (Q12_0, Q12_0, Q12_1)]]
    for el in elems:
        ph = [phase_q12(e, n) for e in el]
        B = [q12_gcd_vec(tuple(q12_mul(ph[r], u[r]) for r in range(3))) for u in U_cols]
        bases.append(B)

    # Check exact orthogonality of every basis and pairwise distinctness of all bases
    m = len(bases)
    for bi, B in enumerate(bases):
        for i in range(3):
            ni = q12_vec_dot(B[i], B[i])
            req(q12_is_real(ni) and q12_real_sign(ni[0], ni[2]) > 0, f"{label}: zero ray in B[{bi}]")
            for j in range(i + 1, 3):
                req(q12_is_zero(q12_vec_dot(B[i], B[j])), f"{label}: B[{bi}] not orthogonal")
    # Pairwise distinctness of bases (not identical as sets of 3 rays)
    for b1 in range(m):
        for b2 in range(b1 + 1, m):
            same = all(any(q12_parallel(u, v) for v in bases[b2]) for u in bases[b1])
            req(not same, f"{label}: duplicate bases {b1} and {b2}")
    return bases, elems


def exact_rref_rank_qsqrt3_herm(H_list):
    """Exact rank over Q(sqrt(3)) (hence over R!) of a list of 3x3 Hermitian matrices in Z[i,sqrt(3)]."""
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


# ==============================================================================
# [1/7] Theorem S1: Complete Classification of Diagonal Subgroups & F_3 Dichotomy
# ==============================================================================
def verify_theorem_s1_classification():
    def norm_pt3(t, n):
        return (0, (t[1] - t[0]) % n, (t[2] - t[0]) % n)

    def add_pt3(x, y, n):
        return (0, (x[1] + y[1]) % n, (x[2] + y[2]) % n)

    def perm_pt3(x, p, n):
        return norm_pt3((x[p[0]], x[p[1]], x[p[2]]), n)

    s3 = list(itertools.permutations((0, 1, 2)))
    expected_sg = {3: 4, 4: 7, 5: 6, 6: 12}
    expected_cl = {3: 2, 4: 3, 5: 2, 6: 3}
    classes_by_id = {}
    total_sg = 0
    total_cl = 0

    for n in (3, 4, 5, 6):
        elems = [(0, a, b) for a in range(n) for b in range(n)]
        subgroups = set()
        # Cyclic subgroups
        for g in elems[1:]:
            cur = (0, 0, 0)
            sg = set()
            for _ in range(n):
                sg.add(cur)
                cur = add_pt3(cur, g, n)
            if len(sg) == n:
                subgroups.add(frozenset(sg))
        # Non-cyclic abelian subgroups (fixed-point closure)
        for g1, g2 in itertools.combinations(elems[1:], 2):
            sg = {(0, 0, 0), g1, g2}
            while len(sg) <= n:
                nxt = {add_pt3(x, y, n) for x in sg for y in sg}
                if nxt == sg:
                    break
                sg = nxt
            if len(sg) == n:
                subgroups.add(frozenset(sg))
        req(len(subgroups) == expected_sg[n], f"Order {n}: got {len(subgroups)} subgroups != {expected_sg[n]}")
        total_sg += len(subgroups)

        # Verify group axioms + conjugation closure (-H == H) + S_3 orbit partition
        orbs = {}
        for sg in sorted(subgroups, key=lambda s: sorted(s)):
            req((0, 0, 0) in sg, "missing identity")
            for x in sg:
                inv_x = (0, (-x[1]) % n, (-x[2]) % n)
                req(inv_x in sg, "missing inverse / conjugation closure failed")
                for y in sg:
                    req(add_pt3(x, y, n) in sg, "not closed")
            imgs = [frozenset(perm_pt3(x, p, n) for x in sg) for p in s3]
            canon = min(tuple(sorted(im)) for im in imgs)
            orbs.setdefault(canon, set()).add(sg)

        req(len(orbs) == expected_cl[n], f"Order {n}: got {len(orbs)} S_3-classes != {expected_cl[n]}")
        total_cl += len(orbs)
        for idx, (canon, members) in enumerate(sorted(orbs.items())):
            stab_sz = sum(1 for p in s3 if frozenset(perm_pt3(x, p, n) for x in canon) == frozenset(canon))
            req(stab_sz * len(members) == 6, f"Orbit-Stabilizer failed for H_{n}_{idx}")
            # Canonical representative matching scan naming
            best_rep = None
            for im in {frozenset(perm_pt3(x, p, n) for x in canon) for p in s3}:
                if (0, 0, 1) in im:
                    best_rep = tuple(sorted(im))
                    break
            if best_rep is None:
                for im in {frozenset(perm_pt3(x, p, n) for x in canon) for p in s3}:
                    if (0, 1, 2) in im:
                        best_rep = tuple(sorted(im))
                        break
            if best_rep is None:
                best_rep = canon
            classes_by_id[f"H_{n}_{idx}"] = {
                "order": n,
                "orbit_size": len(members),
                "stab_size": stab_sz,
                "elems": best_rep,
            }

    req(total_sg == 29 and total_cl == 10, "Total subgroup/class counts mismatch")

    # Exact Fourier F_3 stabilizer dichotomy over Z[i, sqrt(3)]!
    U_F3 = exact_U_F3()
    # Check Stab_{PT_6(3)}(F_3) == H_3_1 = {(0,0,0), (0,2,4), (0,4,2)} mod 6!
    stab_f3 = set()
    for a in range(6):
        for b in range(6):
            ph = [phase_q12(0, 6), phase_q12(a, 6), phase_q12(b, 6)]
            img = [q12_gcd_vec(tuple(q12_mul(ph[r], u[r]) for r in range(3))) for u in U_F3]
            if all(any(q12_parallel(v, u) for u in U_F3) for v in img):
                stab_f3.add((0, a, b))
    req(stab_f3 == {(0, 0, 0), (0, 2, 4), (0, 4, 2)}, f"Unexpected Stab_PT6(F_3): {stab_f3}")

    # Verify exact nb at F_3 for all Q(i,sqrt(3)) orders (3, 4, 6) + exact H_6_1(F_3) ~= H_6_0(F_3) = F7!
    def count_distinct_bases_at_F3(n, elems):
        b_list = [[(Q12_1, Q12_0, Q12_0), (Q12_0, Q12_1, Q12_0), (Q12_0, Q12_0, Q12_1)]]
        for el in elems:
            ph = [phase_q12(e, n) for e in el]
            B = [q12_gcd_vec(tuple(q12_mul(ph[r], u[r]) for r in range(3))) for u in U_F3]
            if not any(all(any(q12_parallel(v, u) for u in B0) for v in B) for B0 in b_list):
                b_list.append(B)
        return len(b_list), b_list

    nb_30, _ = count_distinct_bases_at_F3(3, classes_by_id["H_3_0"]["elems"])
    nb_31, _ = count_distinct_bases_at_F3(3, classes_by_id["H_3_1"]["elems"])
    nb_40, _ = count_distinct_bases_at_F3(4, classes_by_id["H_4_0"]["elems"])
    nb_41, _ = count_distinct_bases_at_F3(4, classes_by_id["H_4_1"]["elems"])
    nb_42, _ = count_distinct_bases_at_F3(4, classes_by_id["H_4_2"]["elems"])
    nb_60, B_60 = count_distinct_bases_at_F3(6, classes_by_id["H_6_0"]["elems"])
    nb_61, B_61 = count_distinct_bases_at_F3(6, classes_by_id["H_6_1"]["elems"])
    nb_62, _ = count_distinct_bases_at_F3(6, classes_by_id["H_6_2"]["elems"])
    req((nb_30, nb_31, nb_40, nb_41, nb_42, nb_60, nb_61, nb_62) == (4, 2, 5, 5, 5, 7, 7, 3),
        "F_3 basis-count dichotomy mismatch")

    # Group-theoretic coset identity: H_6_1 * H_3_1 == P12(H_6_0) * H_3_1 (order 18 in PT_6(3))!
    H61_set = set(classes_by_id["H_6_1"]["elems"])
    H60_swap12 = {perm_pt3(x, (0, 2, 1), 6) for x in classes_by_id["H_6_0"]["elems"]}
    coset_61 = {add_pt3(x, y, 6) for x in H61_set for y in stab_f3}
    coset_60_sw = {add_pt3(x, y, 6) for x in H60_swap12 for y in stab_f3}
    req(len(coset_61) == 18 and coset_61 == coset_60_sw, "Coset identity H_6_1*H_3_1 == P12(H_6_0)*H_3_1 failed")

    # Explicit ray-by-ray & basis-by-basis bijection P12(B_60) == B_61!
    B_60_sw = [[(v[0], v[2], v[1]) for v in B] for B in B_60]
    matched_b = set()
    for B_a in B_60_sw:
        found = -1
        for bi, B_b in enumerate(B_61):
            if all(any(q12_parallel(va, vb) for vb in B_b) for va in B_a):
                found = bi
                break
        req(found >= 0 and found not in matched_b, "Ray-by-ray bijection P12(H_6_0(F_3)) -> H_6_1(F_3) failed")
        matched_b.add(found)
    req(len(matched_b) == 7, "Incomplete bijection for H_6_1(F_3) ~= F7")
    # Also verify order-5 subgroups H_5_0, H_5_1 trivially intersect Stab_PT(3)(F_3) = H_3_1 in PT_15(3):
    # Embed H_3_1 in PT_15(3) as multiples of 5, and H_5_* as multiples of 3!
    stab_f3_15 = {(0, (5 * a) % 15, (5 * b) % 15) for _, a, b in classes_by_id["H_3_1"]["elems"]}
    for hid5 in ("H_5_0", "H_5_1"):
        h5_15 = {(0, (3 * a) % 15, (3 * b) % 15) for _, a, b in classes_by_id[hid5]["elems"]}
        req(h5_15 & stab_f3_15 == {(0, 0, 0)}, f"{hid5} unexpectedly intersects Stab(F_3)")
    return classes_by_id


# ==============================================================================
# [2/7] Theorem S2: Exact Multivariate Integer Polynomial Proof of 1-Axis Theorem
# ==============================================================================
def _poly_add(p, q):
    out = dict(p)
    for m, c in q.items():
        nc = out.get(m, 0) + c
        if nc == 0:
            out.pop(m, None)
        else:
            out[m] = nc
    return out


def _poly_sub(p, q):
    out = dict(p)
    for m, c in q.items():
        nc = out.get(m, 0) - c
        if nc == 0:
            out.pop(m, None)
        else:
            out[m] = nc
    return out


def _poly_mul(p, q):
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


def _poly_var(idx, nvars):
    e = [0] * nvars
    e[idx] = 1
    return {tuple(e): 1}


def _poly_const(c, nvars):
    if c == 0:
        return {}
    return {(0,) * nvars: c}


def _cmul(x, y):
    return (_poly_sub(_poly_mul(x[0], y[0]), _poly_mul(x[1], y[1])),
            _poly_add(_poly_mul(x[0], y[1]), _poly_mul(x[1], y[0])))


def _cadd(x, y):
    return (_poly_add(x[0], y[0]), _poly_add(x[1], y[1]))


def _csub(x, y):
    return (_poly_sub(x[0], y[0]), _poly_sub(x[1], y[1]))


def _cconj(x):
    return (x[0], _poly_sub({}, x[1]))


def _cnorm2(x):
    return _poly_add(_poly_mul(x[0], x[0]), _poly_mul(x[1], x[1]))


def verify_theorem_s2_one_axis_polynomial():
    """Exact 14-variable integer polynomial verification of the Global 1-Axis Theorem:
    Variables (0..13): ar, ai, br, bi, cr, ci, z0r, z0i, z1r, z1i, z2r, z2i, ct, st.
    Verifies for ALL unitaries U (column u = (a, b, c)), ALL phases e^{i*theta} = ct + i*st (ct^2+st^2=1),
    and ALL vectors v = (z0, z1, z2):
      1) H^{(0,k)} on e_0^perp (z0=0): v^dag H^{(0,k)} v == |c|^2 |z2|^2 >= 0 identically.
      2) H^{(0,k)} on (D_theta u)^perp:
         v^dag H^{(0,k)} v - |b|^2 |z1|^2 == Re(B-A)*R + Im(B-A)*I - |c|^2 |z2|^2 * (ct^2 + st^2 - 1),
         where A = a* z0 + b* z1, B = e^{-i*theta} c* z2, R + i*I = A + B = (D_theta u)^dag v!
      3) H^{(1,k)} on e_1^perp (z1=0): v^dag H^{(1,k)} v == |c|^2 |z2|^2 >= 0 identically.
      4) H^{(1,k)} on (D_theta u)^perp:
         v^dag H^{(1,k)} v - |a|^2 |z0|^2 == Re(B-A)*R + Im(B-A)*I - |c|^2 |z2|^2 * (ct^2 + st^2 - 1).
      5) Exact Haagerup 3x3 complex Hadamard uniqueness over Z[x1, y1, x2, y2].
    """
    NV = 14
    ar, ai, br, bi, cr, ci = [_poly_var(k, NV) for k in range(6)]
    z0r, z0i, z1r, z1i, z2r, z2i = [_poly_var(k, NV) for k in range(6, 12)]
    ct, st = _poly_var(12, NV), _poly_var(13, NV)
    P0 = {}
    P1 = _poly_const(1, NV)

    a = (ar, ai)
    b = (br, bi)
    c = (cr, ci)
    z0 = (z0r, z0i)
    z1 = (z1r, z1i)
    z2 = (z2r, z2i)
    em = (ct, _poly_sub(P0, st))  # e^{-i*theta} = ct - i*st
    circle = _poly_sub(_poly_add(_poly_mul(ct, ct), _poly_mul(st, st)), P1)  # ct^2 + st^2 - 1

    aa = _cnorm2(a)
    bb = _cnorm2(b)
    cc = _cnorm2(c)
    ab_star = _cmul(a, _cconj(b))  # a * b^*
    # Cross term 2 * Re(a b^* z0^* z1)
    cross_term = _cmul(ab_star, _cmul(_cconj(z0), z1))
    two_re_cross = _poly_add(cross_term[0], cross_term[0])

    # Quadratic forms:
    # Q0 = v^dag H^{(0)} v = -|a|^2|z0|^2 - 2 Re(a b^* z0^* z1) + |c|^2|z2|^2
    Q0 = _poly_sub(_poly_sub(_poly_mul(cc, _cnorm2(z2)), _poly_mul(aa, _cnorm2(z0))), two_re_cross)
    # Q1 = v^dag H^{(1)} v = -|b|^2|z1|^2 - 2 Re(a b^* z0^* z1) + |c|^2|z2|^2
    Q1 = _poly_sub(_poly_sub(_poly_mul(cc, _cnorm2(z2)), _poly_mul(bb, _cnorm2(z1))), two_re_cross)

    # Check (1) Q0|_{z0=0} == |c|^2 |z2|^2 and (3) Q1|_{z1=0} == |c|^2 |z2|^2
    Q0_at_z0_0 = {m: coeff for m, coeff in Q0.items() if m[6] == 0 and m[7] == 0}
    Q1_at_z1_0 = {m: coeff for m, coeff in Q1.items() if m[8] == 0 and m[9] == 0}
    cc_z2 = _poly_mul(cc, _cnorm2(z2))
    req(Q0_at_z0_0 == cc_z2, "Theorem S2 failed: Q0|_{e_0^perp} != |c|^2 |z2|^2")
    req(Q1_at_z1_0 == cc_z2, "Theorem S2 failed: Q1|_{e_1^perp} != |c|^2 |z2|^2")

    # Check (2) & (4) exact polynomial ideal identities on (D_theta u)^perp!
    A = _cadd(_cmul(_cconj(a), z0), _cmul(_cconj(b), z1))
    B = _cmul(em, _cmul(_cconj(c), z2))
    R, I = _cadd(A, B)         # Re/Im of (D_theta u)^dag v
    BmA = _csub(B, A)
    # Re((B-A)(A+B)^*) = BmA[0]*R + BmA[1]*I
    ideal_term = _poly_add(_poly_mul(BmA[0], R), _poly_mul(BmA[1], I))
    rhs = _poly_sub(ideal_term, _poly_mul(cc_z2, circle))

    lhs0 = _poly_sub(Q0, _poly_mul(bb, _cnorm2(z1)))
    lhs1 = _poly_sub(Q1, _poly_mul(aa, _cnorm2(z0)))
    req(_poly_sub(lhs0, rhs) == P0, "Theorem S2 failed: Q0 ideal identity residual nonzero")
    req(_poly_sub(lhs1, rhs) == P0, "Theorem S2 failed: Q1 ideal identity residual nonzero")

    # Check (5) Haagerup 3x3 complex Hadamard uniqueness in Z[x1, y1, x2, y2]:
    # Given g1 = 1 + x1 + x2 = 0, g2 = y1 + y2 = 0, g3 = x1^2 + y1^2 - 1 = 0, g4 = x2^2 + y2^2 - 1 = 0:
    # Verify exact polynomial identities:
    #   (i)  2*x1 + 1 == (1 + x1 - x2)*g1 - (y2 - y1)*g2 - g3 + g4
    #   (ii) 4*y1^2 - 3 == 4*g3 - (2*x1 - 1)*(2*x1 + 1) (so g1=g2=g3=g4=0 => x1 = -1/2, y1 = +-sqrt(3)/2!)
    NH = 4
    x1, y1, x2, y2 = [_poly_var(k, NH) for k in range(4)]
    H1 = _poly_const(1, NH)
    g1 = _poly_add(H1, _poly_add(x1, x2))
    g2 = _poly_add(y1, y2)
    g3 = _poly_sub(_poly_add(_poly_mul(x1, x1), _poly_mul(y1, y1)), H1)
    g4 = _poly_sub(_poly_add(_poly_mul(x2, x2), _poly_mul(y2, y2)), H1)
    two_x1_p1 = _poly_add(_poly_add(x1, x1), H1)
    two_x1_m1 = _poly_sub(_poly_add(x1, x1), H1)
    id1 = _poly_add(
        _poly_sub(_poly_mul(_poly_add(H1, _poly_sub(x1, x2)), g1), _poly_mul(_poly_sub(y2, y1), g2)),
        _poly_sub(g4, g3),
    )
    req(_poly_sub(two_x1_p1, id1) == {}, "Haagerup identity 1 failed")
    four_y1_sq_m3 = _poly_sub(_poly_mul(_poly_const(4, NH), _poly_mul(y1, y1)), _poly_const(3, NH))
    id2 = _poly_sub(_poly_mul(_poly_const(4, NH), g3), _poly_mul(two_x1_m1, two_x1_p1))
    req(_poly_sub(four_y1_sq_m3, id2) == {}, "Haagerup identity 2 failed")


# ==============================================================================
# [3/7] Exact Positive Controls (5 Live Games Verified Zero-Float at I_3/3)
# ==============================================================================
def verify_game_at_I3_q12(alice_bases, bob_povms, label):
    """Exact zero-float verification of a finite-POVM game at G = I_3/3 over Q(i, sqrt(3)):
    - Every Bob POVM is a list of (wt_num, wt_den, vec_q12) with wt_num > 0, wt_den > 0.
    - Exact completeness: sum_b (wt_num / wt_den) |v_b><v_b| / ||v_b||^2 == I_3.
    - Exact 0/3^m uncovered words: for every w in {0,1,2}^m, some Bob POVM y has EVERY outcome
      orthogonal to some ray a_{x, w_x} in word w!
    """
    m = len(alice_bases)
    # 1) Completeness check over exact Fraction in Q(i, sqrt(3))
    for yi, povm in enumerate(bob_povms):
        req(len(povm) >= 2, f"{label}: Bob POVM {yi} has < 2 outcomes")
        acc = [[[Fraction(0)] * 4 for _ in range(3)] for _ in range(3)]
        for oi, (wn, wd, v) in enumerate(povm):
            req(wn > 0 and wd > 0, f"{label}: non-positive weight at y={yi}, o={oi}")
            n2 = q12_vec_dot(v, v)
            req(q12_is_real(n2) and n2[2] == 0 and n2[0] > 0, f"{label}: non-integer norm^2 at y={yi}, o={oi}")
            f = Fraction(wn, wd * n2[0])
            for r in range(3):
                for c in range(3):
                    pr = q12_mul(v[r], q12_conj(v[c]))
                    for t in range(4):
                        acc[r][c][t] += f * pr[t]
        for r in range(3):
            for c in range(3):
                exp0 = Fraction(1) if r == c else Fraction(0)
                req(acc[r][c] == [exp0, Fraction(0), Fraction(0), Fraction(0)],
                    f"{label}: POVM {yi} failed exact completeness at ({r},{c}): {acc[r][c]}")

    # 2) Precompute orthogonality bitmasks for each Bob outcome: bit (3*x + a) = 1 iff <alice[x][a] | v_b> == 0
    bob_masks = []
    for povm in bob_povms:
        omasks = []
        for _, _, v in povm:
            bm = 0
            for x in range(m):
                for a in range(3):
                    if q12_is_zero(q12_vec_dot(alice_bases[x][a], v)):
                        bm |= 1 << (3 * x + a)
            omasks.append(bm)
        bob_masks.append(omasks)

    # 3) Check ALL 3^m Alice words!
    uncovered = 0
    for w in itertools.product(range(3), repeat=m):
        wmask = 0
        for x, a in enumerate(w):
            wmask |= 1 << (3 * x + a)
        cov = False
        for omasks in bob_masks:
            if all((om & wmask) != 0 for om in omasks):
                cov = True
                break
        if not cov:
            uncovered += 1
    req(uncovered == 0, f"{label}: {uncovered}/{3 ** m} Alice words uncovered!")
    return 3 ** m


def build_positive_controls(classes_by_id):
    U_F3 = exact_U_F3()
    U_H0 = exact_U_H0()
    # 1. Hesse 4x12 (H_3_0(F_3))
    B_hesse, _ = build_and_check_bases_q12(
        3, [list(e) for e in classes_by_id["H_3_0"]["elems"]], [[list(x) for x in c] for c in U_F3], "ctrl_Hesse"
    )
    # 9 SIC vectors (2, -2*w^k, 0) on 3 coord pairs
    w_roots = (Q12_2, Q12_2W, Q12_2W2)
    sic_vecs = []
    for i in range(3):
        for j in range(i + 1, 3):
            for k in range(3):
                vv = [Q12_0, Q12_0, Q12_0]
                vv[i] = Q12_2
                vv[j] = q12_neg(w_roots[k])
                sic_vecs.append(tuple(vv))
    hesse_rays = [r for B in B_hesse for r in B]
    hesse_bob = []
    for hr in hesse_rays:
        ps = [sv for sv in sic_vecs if q12_is_zero(q12_vec_dot(hr, sv))]
        req(len(ps) == 3, "Hesse ray != 3 orth SIC")
        hesse_bob.append([(1, 1, hr), (2, 3, ps[0]), (2, 3, ps[1]), (2, 3, ps[2])])

    # 2. Cabello 5x9 (H_4_1(F_3)): 9 ONBs {e_k, (pair: 2, +-2*w^j)}
    # H_4_1 = {(0,0,0), (0,0,2), (0,2,0), (0,2,2)} mod 4
    B_cab, _ = build_and_check_bases_q12(
        4, [list(e) for e in classes_by_id["H_4_1"]["elems"]], [[list(x) for x in c] for c in U_F3], "ctrl_Cabello"
    )
    e_vecs = [(Q12_1, Q12_0, Q12_0), (Q12_0, Q12_1, Q12_0), (Q12_0, Q12_0, Q12_1)]
    cab_bob = []
    for k in range(3):
        i, j = [t for t in range(3) if t != k]
        for r_idx in range(3):
            vp = [Q12_0, Q12_0, Q12_0]
            vm = [Q12_0, Q12_0, Q12_0]
            vp[i] = Q12_2
            vp[j] = w_roots[r_idx]
            vm[i] = Q12_2
            vm[j] = q12_neg(w_roots[r_idx])
            cab_bob.append([(1, 1, e_vecs[k]), (1, 1, tuple(vp)), (1, 1, tuple(vm))])

    # 3. Real 5x11 (H_4_1(H_0)): 9 rational ONBs + 2 8-outcome rational POVMs
    B_real, _ = build_and_check_bases_q12(
        4, [list(e) for e in classes_by_id["H_4_1"]["elems"]], [[list(x) for x in c] for c in U_H0], "ctrl_Real5x11"
    )
    def zv(a, b, c):
        return ((a, 0, 0, 0), (b, 0, 0, 0), (c, 0, 0, 0))
    real_bob = [
        [(1, 1, zv(0, 0, 1)), (1, 1, zv(1, 1, 0)), (1, 1, zv(1, -1, 0))],
        [(1, 1, zv(0, 0, 1)), (1, 1, zv(1, 2, 0)), (1, 1, zv(2, -1, 0))],
        [(1, 1, zv(0, 0, 1)), (1, 1, zv(2, 1, 0)), (1, 1, zv(1, -2, 0))],
        [(1, 1, zv(0, 1, 0)), (1, 1, zv(1, 0, 1)), (1, 1, zv(1, 0, -1))],
        [(1, 1, zv(0, 1, 0)), (1, 1, zv(1, 0, 2)), (1, 1, zv(2, 0, -1))],
        [(1, 1, zv(0, 1, 0)), (1, 1, zv(2, 0, 1)), (1, 1, zv(1, 0, -2))],
        [(1, 1, zv(1, 0, 0)), (1, 1, zv(0, 1, 1)), (1, 1, zv(0, 1, -1))],
        [(1, 1, zv(1, 0, 0)), (1, 1, zv(0, 1, 2)), (1, 1, zv(0, 2, -1))],
        [(1, 1, zv(1, 0, 0)), (1, 1, zv(0, 2, 1)), (1, 1, zv(0, 1, -2))],
        [
            (45, 128, zv(1, -2, -2)), (45, 128, zv(1, -2, 2)), (45, 128, zv(1, 2, -2)), (45, 128, zv(1, 2, 2)),
            (51, 128, zv(3, -2, -2)), (51, 128, zv(3, -2, 2)), (51, 128, zv(3, 2, -2)), (51, 128, zv(3, 2, 2)),
        ],
        [
            (45, 128, zv(-2, 1, -2)), (45, 128, zv(-2, 1, 2)), (45, 128, zv(2, 1, -2)), (45, 128, zv(2, 1, 2)),
            (51, 128, zv(-2, 3, -2)), (51, 128, zv(-2, 3, 2)), (51, 128, zv(2, 3, -2)), (51, 128, zv(2, 3, 2)),
        ],
    ]

    # 4. Fourier F7 7x7 (H_6_0(F_3))
    B_f7, _ = build_and_check_bases_q12(
        6, [list(e) for e in classes_by_id["H_6_0"]["elems"]], [[list(x) for x in c] for c in U_F3], "ctrl_F7"
    )
    z6_roots = [phase_q12(c, 6) for c in range(3)]  # 2 * zeta_6^c for c=0,1,2
    f7_bob = [
        [(1, 1, e_vecs[2]), (2, 3, (Q12_2, q12_neg(w_roots[0]), Q12_0)),
         (2, 3, (Q12_2, q12_neg(w_roots[1]), Q12_0)), (2, 3, (Q12_2, q12_neg(w_roots[2]), Q12_0))],
    ]
    for c in range(3):
        f7_bob.append([(1, 1, e_vecs[0]), (1, 1, (Q12_0, Q12_2, z6_roots[c])), (1, 1, (Q12_0, Q12_2, q12_neg(z6_roots[c])))])
    for c in range(3):
        f7_bob.append([(1, 1, e_vecs[1]), (1, 1, (Q12_2, Q12_0, z6_roots[c])), (1, 1, (Q12_2, Q12_0, q12_neg(z6_roots[c])))])

    # 5. H_6_1(F_3) 7x7 (mapped from F7 via row swap 1 <-> 2!)
    B_h61, _ = build_and_check_bases_q12(
        6, [list(e) for e in classes_by_id["H_6_1"]["elems"]], [[list(x) for x in c] for c in U_F3], "ctrl_H61_F3"
    )
    h61_bob = [[(wn, wd, (v[0], v[2], v[1])) for wn, wd, v in povm] for povm in f7_bob]

    return [
        ("Hesse_4x12", B_hesse, hesse_bob),
        ("Cabello_5x9", B_cab, cab_bob),
        ("Real_5x11", B_real, real_bob),
        ("Fourier_F7_7x7", B_f7, f7_bob),
        ("H61_F3_iso_F7_7x7", B_h61, h61_bob),
    ]


# ==============================================================================
# Shared exact verifiers for Certs 1..4 (used by both main & hostile controls!)
# ==============================================================================
def verify_single_w_empty_entry(entry, classes_by_id):
    req_keys(entry, {"name", "H_id", "H_order", "H_elements", "U_label", "U_cols_q12", "scale", "cuts"}, "w_empty_entry")
    name = entry["name"]
    req(type(name) is str and len(name) > 0, "w_empty.name")
    req(entry["H_id"] in classes_by_id, f"{name}: unknown H_id {entry['H_id']!r}")
    cls = classes_by_id[entry["H_id"]]
    req(req_int(entry["H_order"], f"{name}.H_order") == cls["order"], f"{name}: H_order mismatch")
    req_int(entry["scale"], f"{name}.scale")
    bases, elems = build_and_check_bases_q12(entry["H_order"], entry["H_elements"], entry["U_cols_q12"], name)
    req(set(elems) == set(cls["elems"]), f"{name}: H_elements do not match canonical class {entry['H_id']}!")
    # Bind U_cols_q12 to the exact named unitary (H0_rational or U_Qi_345_complex)!
    u_cols = [unpack_vec_q12(col, f"{name}.U[{c}]") for c, col in enumerate(entry["U_cols_q12"])]
    if entry["U_label"] == "H0_rational":
        req(u_cols == exact_U_H0(), f"{name}: U_cols_q12 != exact_U_H0")
    elif entry["U_label"] == "U_Qi_345_complex":
        req(u_cols == exact_U_Qi_ckm(4, 3, 5, 4, 3, 5, 4, 3, 5), f"{name}: U_cols_q12 != exact_U_Qi_345")
    else:
        raise CertError(f"{name}: unrecognized U_label {entry['U_label']!r}")
    m = len(bases)
    cuts = entry["cuts"]
    req(type(cuts) is list and len(cuts) >= 1, f"{name}: empty cuts")
    sumH = [[Q12_0 for _ in range(3)] for _ in range(3)]
    for ci, item in enumerate(cuts):
        req_keys(item, {"word", "H"}, f"{name}.cuts[{ci}]")
        w = item["word"]
        req(type(w) is list and len(w) == m, f"{name}.cuts[{ci}].word len")
        w_t = tuple(req_int(a, f"{name}.cuts[{ci}].word[{bi}]") for bi, a in enumerate(w))
        req(all(0 <= a < 3 for a in w_t), f"{name}.cuts[{ci}].word out of range")
        H = unpack_herm_q12(item["H"], f"{name}.cuts[{ci}].H")
        for bi, ai in enumerate(w_t):
            M2 = q12_restrict_2x2(H, q12_perp_basis(bases[bi], ai))
            req(q12_is_pd_2x2(M2), f"{name}.cuts[{ci}] failed strict 2x2 PD at basis {bi}")
        for r in range(3):
            for c in range(3):
                sumH[r][c] = q12_add(sumH[r][c], H[r][c])
    negSum = [[q12_neg(sumH[r][c]) for c in range(3)] for r in range(3)]
    req(q12_is_pd_3x3(negSum), f"{name}: -sum(H_w) failed strict 3x3 PD")
    return len(cuts)


def verify_cert1_w_empty(cert, classes_by_id):
    req_keys(cert, {"kind", "field", "certs"}, "cert1")
    req(cert["kind"] == "w_empty_farkas_siblings_r10", "cert1: wrong kind")
    req(cert["field"] == "Q(i,sqrt(3))", "cert1: wrong field")
    entries = cert["certs"]
    req(type(entries) is list and len(entries) == 5, "cert1: expected 5 W=empty entries")
    names = []
    cut_counts = {}
    for ent in entries:
        nc = verify_single_w_empty_entry(ent, classes_by_id)
        names.append(ent["name"])
        cut_counts[ent["name"]] = nc
    req(len(set(names)) == 5, "cert1: duplicate entry names")
    req(set(names) == {"H_3_1_at_H0", "H_3_1_at_U_Qi_345", "H_3_0_at_H0", "H_4_0_at_H0", "H_4_2_at_H0"},
        "cert1: unexpected set of W=empty certificate names")
    return cut_counts


def verify_w_membership_orbits(bases, elems, n, G_diag_num, wmem, label):
    """Verify exact cyclic-orbit PSD/rank-1 W-membership covering ALL 3^m Alice words!"""
    req_keys(wmem, {"n_orbits", "n_psd2", "n_rank1", "perm", "decomps"}, label)
    m = len(bases)
    req(m == n + 1, f"{label}: m != n+1")
    perm = wmem["perm"]
    req(type(perm) is list and len(perm) == n, f"{label}: bad perm len")
    perm_i = [req_int(x, f"{label}.perm[{i}]") for i, x in enumerate(perm)]
    req(sorted(perm_i) == list(range(n)), f"{label}: perm is not a permutation")

    # Verify perm really is left-multiplication by a group element g in elems!
    # Check: elems[perm[j]] - elems[j] (mod n, normalized) is CONSTANT across all j in 0..n-1!
    diffs = set()
    for j in range(n):
        e0 = elems[j]
        e1 = elems[perm_i[j]]
        d = (0, (e1[1] - e0[1]) % n, (e1[2] - e0[2]) % n)
        diffs.add(d)
    req(len(diffs) == 1, f"{label}: perm is not a uniform diagonal group translation!")
    g_shift = next(iter(diffs))
    req(g_shift in set(elems), f"{label}: translation {g_shift} not in H!")
    # Note: G is diagonal, so any diagonal unitary D = diag(1, ph1, ph2) fixes G = D G D^dag
    # and maps basis 1+j -> basis 1+perm[j], hence maps K(w) -> K(w') identically!
    inv_perm = [0] * n
    for j, pj in enumerate(perm_i):
        inv_perm[pj] = j

    G_q12 = [
        [(G_diag_num[0], 0, 0, 0), Q12_0, Q12_0],
        [Q12_0, (G_diag_num[1], 0, 0, 0), Q12_0],
        [Q12_0, Q12_0, (G_diag_num[2], 0, 0, 0)],
    ]
    decomps = wmem["decomps"]
    req(type(decomps) is list and len(decomps) == req_int(wmem["n_orbits"], f"{label}.n_orbits"),
        f"{label}: decomps length mismatch")

    perp_cache = {(bi, ai): q12_perp_basis(bases[bi], ai) for bi in range(m) for ai in range(3)}
    covered = set()
    c_psd2 = 0
    c_rank1 = 0
    for di, dec in enumerate(decomps):
        req(type(dec) is dict and "kind" in dec, f"{label}.decomps[{di}]")
        kind = dec["kind"]
        w_raw = dec.get("word")
        req(type(w_raw) is list and len(w_raw) == m, f"{label}.decomps[{di}].word")
        w = tuple(req_int(a, f"{label}.decomps[{di}].word[{bi}]") for bi, a in enumerate(w_raw))
        req(all(0 <= a < 3 for a in w), f"{label}.decomps[{di}].word range")
        scale = req_int(dec.get("scale"), f"{label}.decomps[{di}].scale")
        req(scale > 0, f"{label}.decomps[{di}]: scale <= 0")

        acc = [[Q12_0 for _ in range(3)] for _ in range(3)]
        if kind == "psd2":
            req_keys(dec, {"word", "kind", "scale", "M"}, f"{label}.decomps[{di}]")
            M_list = dec["M"]
            req(type(M_list) is list and len(M_list) == m, f"{label}.decomps[{di}].M len")
            for bi, ai in enumerate(w):
                mp = M_list[bi]
                req(type(mp) is list and len(mp) == 8, f"{label}.decomps[{di}].M[{bi}]")
                mv = [req_int(x, f"{label}.decomps[{di}].M[{bi}][{k}]") for k, x in enumerate(mp)]
                Mb = [
                    [(mv[0], 0, mv[1], 0), (mv[4], mv[5], mv[6], mv[7])],
                    [(mv[4], -mv[5], mv[6], -mv[7]), (mv[2], 0, mv[3], 0)],
                ]
                req(q12_is_psd_2x2(Mb), f"{label}.decomps[{di}] M[{bi}] not 2x2 PSD")
                Bq = perp_cache[(bi, ai)]
                Tb = q12_mat_mul(q12_mat_mul(Bq, Mb), q12_mat_dag(Bq))
                for r in range(3):
                    for c in range(3):
                        acc[r][c] = q12_add(acc[r][c], Tb[r][c])
            c_psd2 += 1
        elif kind == "rank1":
            req_keys(dec, {"word", "kind", "scale", "terms"}, f"{label}.decomps[{di}]")
            terms = dec["terms"]
            req(type(terms) is list and len(terms) >= 1, f"{label}.decomps[{di}].terms")
            for ti, term in enumerate(terms):
                req(type(term) is list and len(term) == 3, f"{label}.decomps[{di}].terms[{ti}]")
                wt_pair, bi_raw, v_raw = term
                req(type(wt_pair) is list and len(wt_pair) == 2, f"{label}.decomps[{di}].terms[{ti}].wt")
                wa = req_int(wt_pair[0], f"{label}.wt_a")
                wc = req_int(wt_pair[1], f"{label}.wt_c")
                req(q12_real_sign(wa, wc) > 0, f"{label}.decomps[{di}].terms[{ti}]: non-positive Z[sqrt(3)] weight")
                bi = req_int(bi_raw, f"{label}.terms[{ti}].bi")
                req(0 <= bi < m, f"{label}.terms[{ti}].bi range")
                v = unpack_vec_q12(v_raw, f"{label}.terms[{ti}].v")
                req(q12_is_zero(q12_vec_dot(bases[bi][w[bi]], v)),
                    f"{label}.decomps[{di}].terms[{ti}]: vector not orthogonal to word ray!")
                wt_q12 = (wa, 0, wc, 0)
                for r in range(3):
                    for c in range(3):
                        outer_rc = q12_mul(v[r], q12_conj(v[c]))
                        acc[r][c] = q12_add(acc[r][c], q12_mul(wt_q12, outer_rc))
            c_rank1 += 1
        else:
            raise CertError(f"{label}: unknown decomp kind {kind!r}")

        # Check exact matrix equality acc == scale * G_q12!
        for r in range(3):
            for c in range(3):
                exp_rc = q12_scale_int(scale, G_q12[r][c])
                req(acc[r][c] == exp_rc, f"{label}.decomps[{di}]: matrix sum != scale*G at ({r},{c})")

        # Expand cyclic orbit of w under inv_perm!
        cur = w
        for _ in range(n):
            covered.add(cur)
            cur = (cur[0],) + tuple(cur[1 + inv_perm[k]] for k in range(n))

    req(c_psd2 == req_int(wmem["n_psd2"], f"{label}.n_psd2"), f"{label}: n_psd2 count mismatch")
    req(c_rank1 == req_int(wmem["n_rank1"], f"{label}.n_rank1"), f"{label}: n_rank1 count mismatch")
    req(len(covered) == 3 ** m, f"{label}: cyclic orbits covered only {len(covered)}/{3 ** m} words!")
    return len(covered)


def verify_exact_clique(bases, words_raw, seps_raw, G_list_q12, expected_k, label):
    """Verify an exact clique of size expected_k where every unordered pair (i < j) has an exact
    Z[i,sqrt(3)] Hermitian dual separator H strictly separating K_joint(w_i, w_j) from EVERY G in G_list_q12!"""
    m = len(bases)
    req(type(words_raw) is list and len(words_raw) == expected_k, f"{label}: expected {expected_k} clique words")
    words = []
    for wi, wr in enumerate(words_raw):
        req(type(wr) is list and len(wr) == m, f"{label}.words[{wi}]")
        wt = tuple(req_int(a, f"{label}.words[{wi}][{bi}]") for bi, a in enumerate(wr))
        req(all(0 <= a < 3 for a in wt), f"{label}.words[{wi}] range")
        words.append(wt)
    req(len(set(words)) == expected_k, f"{label}: duplicate words in clique!")

    expected_pairs = expected_k * (expected_k - 1) // 2
    req(type(seps_raw) is list and len(seps_raw) == expected_pairs,
        f"{label}: expected {expected_pairs} pair separators, got {len(seps_raw) if type(seps_raw) is list else -1}")
    perp_cache = {(bi, ai): q12_perp_basis(bases[bi], ai) for bi in range(m) for ai in range(3)}

    seen_pairs = set()
    for si, item in enumerate(seps_raw):
        req(type(item) is list and len(item) == 3, f"{label}.seps[{si}]")
        i = req_int(item[0], f"{label}.seps[{si}].i")
        j = req_int(item[1], f"{label}.seps[{si}].j")
        req(0 <= i < j < expected_k, f"{label}.seps[{si}]: invalid pair ({i},{j})")
        req((i, j) not in seen_pairs, f"{label}.seps[{si}]: duplicate pair ({i},{j})")
        seen_pairs.add((i, j))
        H = unpack_herm_q12(item[2], f"{label}.seps[{si}].H")

        w1, w2 = words[i], words[j]
        # Check EVERY generator of K_joint(w1, w2): shared ray planes AND non-parallel cross lines!
        for b1 in range(m):
            v1 = bases[b1][w1[b1]]
            for b2 in range(m):
                v2 = bases[b2][w2[b2]]
                cr = q12_cross(v1, v2)
                if q12_is_zero(cr[0]) and q12_is_zero(cr[1]) and q12_is_zero(cr[2]):
                    M2 = q12_restrict_2x2(H, perp_cache[(b1, w1[b1])])
                    req(q12_is_pd_2x2(M2), f"{label} pair ({i},{j}): shared plane ({b1},{w1[b1]}) not 2x2 PD")
                else:
                    qf = q12_quad_form(cr, H)
                    req(q12_is_real(qf) and q12_real_sign(qf[0], qf[2]) > 0,
                        f"{label} pair ({i},{j}): line ({b1},{b2}) not strictly positive")

        # Check Tr(H G) < 0 strictly for EVERY G in G_list_q12!
        for gi, G_q in enumerate(G_list_q12):
            tr = q12_tr_prod(H, G_q)
            req(q12_is_real(tr) and q12_real_sign(tr[0], tr[2]) < 0,
                f"{label} pair ({i},{j}): Tr(H G[{gi}]) not strictly negative!")

    req(len(seen_pairs) == expected_pairs, f"{label}: missing pairs in clique")
    return expected_pairs


def verify_cert2_h40_allstate(cert, classes_by_id):
    req_keys(cert, {
        "kind", "H_id", "H_order", "H_elements", "U_label", "U_cols_q12",
        "W_singleton_cuts", "W_membership_I3", "clique_words", "clique_pair_seps",
    }, "cert2")
    req(cert["kind"] == "h40_f3_allstate_q12_r10", "cert2: wrong kind")
    req(cert["H_id"] == "H_4_0" and cert["H_order"] == 4 and cert["U_label"] == "F3", "cert2: wrong H/U label")
    bases, elems = build_and_check_bases_q12(cert["H_order"], cert["H_elements"], cert["U_cols_q12"], "cert2")
    req(set(elems) == set(classes_by_id["H_4_0"]["elems"]), "cert2: H_elements != H_4_0")
    req([unpack_vec_q12(c, "cert2.U") for c in cert["U_cols_q12"]] == exact_U_F3(), "cert2: U_cols != F3")

    # 1) Verify W_C(H_4_0(F_3)) subset {I_3/3} via 18 exact traceless cuts: sum(wt*H)==0 & rank==8!
    cuts = cert["W_singleton_cuts"]
    req(type(cuts) is list and len(cuts) == 18, "cert2: expected 18 singleton cuts")
    sumH = [[Q12_0 for _ in range(3)] for _ in range(3)]
    H_list = []
    for ci, item in enumerate(cuts):
        req_keys(item, {"word", "wt", "H"}, f"cert2.wcut[{ci}]")
        w = item["word"]
        req(type(w) is list and len(w) == 5, f"cert2.wcut[{ci}].word")
        wt_i = req_int(item["wt"], f"cert2.wcut[{ci}].wt")
        req(wt_i > 0, f"cert2.wcut[{ci}]: wt must be > 0")
        w_t = tuple(req_int(a, f"cert2.wcut[{ci}].w[{bi}]") for bi, a in enumerate(w))
        req(all(0 <= a < 3 for a in w_t), f"cert2.wcut[{ci}].word range")
        H = unpack_herm_q12(item["H"], f"cert2.wcut[{ci}].H")
        tr = q12_add(q12_add(H[0][0], H[1][1]), H[2][2])
        req(q12_is_zero(tr), f"cert2.wcut[{ci}]: cut is not traceless!")
        for bi, ai in enumerate(w_t):
            req(q12_is_psd_2x2(q12_restrict_2x2(H, q12_perp_basis(bases[bi], ai))),
                f"cert2.wcut[{ci}] not 2x2 PSD at b={bi}")
        H_list.append(H)
        for r in range(3):
            for c in range(3):
                sumH[r][c] = q12_add(sumH[r][c], q12_scale_int(wt_i, H[r][c]))
    req(all(q12_is_zero(sumH[r][c]) for r in range(3) for c in range(3)), "cert2: sum(wt*H) != 0!")
    rk = exact_rref_rank_qsqrt3_herm(H_list)
    req(rk == 8, f"cert2: singleton cuts rank {rk} != 8!")

    # 2) Verify I_3/3 in W_C(H_4_0(F_3)) across all 243 words!
    nw = verify_w_membership_orbits(bases, elems, 4, (1, 1, 1), cert["W_membership_I3"], "cert2.W_I3")

    # 3) Verify exact all-state 17-clique at I_3/3!
    I3_q12 = [[Q12_1 if i == j else Q12_0 for j in range(3)] for i in range(3)]
    npairs = verify_exact_clique(bases, cert["clique_words"], cert["clique_pair_seps"], [I3_q12], 17, "cert2.clq17")
    return {"cuts": len(cuts), "rank": rk, "words_I3": nw, "clique": 17, "pairs": npairs}


def verify_cert3_h42_allstate(cert, classes_by_id):
    req_keys(cert, {
        "kind", "H_id", "H_order", "H_elements", "U_label", "U_cols_q12",
        "W_segment_plane_cuts", "W_lower_cut", "W_upper_cut",
        "W_membership_G0", "W_membership_G1", "G1_diag_num", "G1_den",
        "allstate_clique_words", "allstate_clique_pair_seps",
    }, "cert3")
    req(cert["kind"] == "h42_f3_allstate_q12_r10", "cert3: wrong kind")
    req(cert["H_id"] == "H_4_2" and cert["H_order"] == 4 and cert["U_label"] == "F3", "cert3: wrong H/U label")
    req(cert["G1_diag_num"] == [4, 3, 4] and req_int(cert["G1_den"], "cert3.G1_den") == 11, "cert3: wrong G1")
    bases, elems = build_and_check_bases_q12(cert["H_order"], cert["H_elements"], cert["U_cols_q12"], "cert3")
    req(set(elems) == set(classes_by_id["H_4_2"]["elems"]), "cert3: H_elements != H_4_2")
    req([unpack_vec_q12(c, "cert3.U") for c in cert["U_cols_q12"]] == exact_U_F3(), "cert3: U_cols != F3")

    # 1) Verify 24 segment-plane cuts: H_11 == 0, H_00 + H_22 == 0, 2x2 PSD on all 5 rays, sum == 0, rank == 7!
    #    Forces EVERY G in W_C to have G_01 = G_02 = G_12 = 0 and G_00 = G_22, i.e. G = diag(t, 1 - 2t, t)!
    scuts = cert["W_segment_plane_cuts"]
    req(type(scuts) is list and len(scuts) == 24, "cert3: expected 24 segment cuts")
    sumH = [[Q12_0 for _ in range(3)] for _ in range(3)]
    H_list = []
    for ci, item in enumerate(scuts):
        req_keys(item, {"word", "H"}, f"cert3.seg[{ci}]")
        w = item["word"]
        req(type(w) is list and len(w) == 5, f"cert3.seg[{ci}].word")
        w_t = tuple(req_int(a, f"cert3.seg[{ci}].w[{bi}]") for bi, a in enumerate(w))
        req(all(0 <= a < 3 for a in w_t), f"cert3.seg[{ci}].word range")
        H = unpack_herm_q12(item["H"], f"cert3.seg[{ci}].H")
        req(q12_is_zero(H[1][1]), f"cert3.seg[{ci}]: H_11 != 0")
        req(q12_is_zero(q12_add(H[0][0], H[2][2])), f"cert3.seg[{ci}]: H_00 + H_22 != 0")
        for bi, ai in enumerate(w_t):
            req(q12_is_psd_2x2(q12_restrict_2x2(H, q12_perp_basis(bases[bi], ai))),
                f"cert3.seg[{ci}] not 2x2 PSD at b={bi}")
        H_list.append(H)
        for r in range(3):
            for c in range(3):
                sumH[r][c] = q12_add(sumH[r][c], H[r][c])
    req(all(q12_is_zero(sumH[r][c]) for r in range(3) for c in range(3)), "cert3: sum(H_seg) != 0!")
    rk = exact_rref_rank_qsqrt3_herm(H_list)
    req(rk == 7, f"cert3: segment cuts rank {rk} != 7!")

    # 2) Verify lower endpoint facet (t >= 1/3) and upper endpoint facet (t <= 4/11) on G = diag(t, 1-2t, t)!
    def check_endpoint_cut(cut_obj, label):
        req_keys(cut_obj, {"word", "H"}, label)
        w = cut_obj["word"]
        req(type(w) is list and len(w) == 5, f"{label}.word")
        w_t = tuple(req_int(a, f"{label}.w[{bi}]") for bi, a in enumerate(w))
        req(all(0 <= a < 3 for a in w_t), f"{label}.word range")
        H = unpack_herm_q12(cut_obj["H"], f"{label}.H")
        for bi, ai in enumerate(w_t):
            req(q12_is_psd_2x2(q12_restrict_2x2(H, q12_perp_basis(bases[bi], ai))),
                f"{label}: not 2x2 PSD at b={bi}")
        # On G = diag(t, 1 - 2t, t): Tr(H G) = (H00 + H22 - 2*H11)*t + H11 >= 0!
        coef_t = q12_sub(q12_add(H[0][0], H[2][2]), q12_scale_int(2, H[1][1]))
        const_c = H[1][1]
        req(q12_is_real(coef_t) and coef_t[2] == 0 and q12_is_real(const_c) and const_c[2] == 0,
            f"{label}: non-integer diagonal coeffs")
        return coef_t[0], const_c[0]

    ct_lo, c0_lo = check_endpoint_cut(cert["W_lower_cut"], "cert3.W_lower_cut")
    # Need ct_lo > 0 and -c0_lo / ct_lo == 1/3 (i.e. ct_lo + 3*c0_lo == 0)
    req(ct_lo > 0 and ct_lo + 3 * c0_lo == 0, f"cert3.W_lower_cut does not give t >= 1/3: {ct_lo}*t + {c0_lo}")

    ct_hi, c0_hi = check_endpoint_cut(cert["W_upper_cut"], "cert3.W_upper_cut")
    # Need ct_hi < 0 and -c0_hi / ct_hi == 4/11 (i.e. 4*ct_hi + 11*c0_hi == 0)
    req(ct_hi < 0 and 4 * ct_hi + 11 * c0_hi == 0, f"cert3.W_upper_cut does not give t <= 4/11: {ct_hi}*t + {c0_hi}")

    # 3) Verify BOTH endpoints G_0 = I_3/3 AND G_1 = diag(4/11, 3/11, 4/11) lie in W_C!
    nw0 = verify_w_membership_orbits(bases, elems, 4, (1, 1, 1), cert["W_membership_G0"], "cert3.W_G0")
    nw1 = verify_w_membership_orbits(bases, elems, 4, (4, 3, 4), cert["W_membership_G1"], "cert3.W_G1")

    # 4) Verify exact ALL-STATE 11-clique simultaneously separating BOTH G_0 and G_1!
    I3_q12 = [[Q12_1 if i == j else Q12_0 for j in range(3)] for i in range(3)]
    G1_q12 = [[(4, 0, 0, 0), Q12_0, Q12_0], [Q12_0, (3, 0, 0, 0), Q12_0], [Q12_0, Q12_0, (4, 0, 0, 0)]]
    npairs = verify_exact_clique(
        bases, cert["allstate_clique_words"], cert["allstate_clique_pair_seps"],
        [I3_q12, G1_q12], 11, "cert3.allstate_clq11",
    )
    return {"seg_cuts": len(scuts), "rank": rk, "words_G0": nw0, "words_G1": nw1, "clique": 11, "pairs": npairs}


def verify_cert4_nonmax_only_h60(cert, classes_by_id):
    req_keys(cert, {
        "kind", "H_id", "H_order", "H_elements", "U_label", "U_cols_q12",
        "no_I3_witness", "G0_diag_num", "G0_den", "W_membership_G0",
        "clique_words_at_G0", "clique_pair_seps_at_G0",
    }, "cert4")
    req(cert["kind"] == "nonmax_only_h60_q12_r10", "cert4: wrong kind")
    req(cert["H_id"] == "H_6_0" and cert["H_order"] == 6 and cert["U_label"] == "U_Qi_2021_345_d90", "cert4: wrong H/U")
    req(cert["G0_diag_num"] == [3, 3, 4] and req_int(cert["G0_den"], "cert4.G0_den") == 10, "cert4: wrong G0")
    bases, elems = build_and_check_bases_q12(cert["H_order"], cert["H_elements"], cert["U_cols_q12"], "cert4")
    req(set(elems) == set(classes_by_id["H_6_0"]["elems"]), "cert4: H_elements != H_6_0")
    req([unpack_vec_q12(c, "cert4.U") for c in cert["U_cols_q12"]] == exact_U_Qi_ckm(21, 20, 29, 4, 3, 5, 21, 20, 29),
        "cert4: U_cols != exact_U_Qi_2021_345_d90")

    # 1) Verify exact proof I_3/3 NOT in W_C(H_6_0(U_Qi_2021))!
    nwit = cert["no_I3_witness"]
    req_keys(nwit, {"word", "H"}, "cert4.no_I3_witness")
    w_raw = nwit["word"]
    req(type(w_raw) is list and len(w_raw) == 7, "cert4.no_I3_witness.word")
    w_t = tuple(req_int(a, f"cert4.no_I3_witness.w[{bi}]") for bi, a in enumerate(w_raw))
    req(all(0 <= a < 3 for a in w_t), "cert4.no_I3_witness.word range")
    H_noI = unpack_herm_q12(nwit["H"], "cert4.no_I3_witness.H")
    for bi, ai in enumerate(w_t):
        req(q12_is_psd_2x2(q12_restrict_2x2(H_noI, q12_perp_basis(bases[bi], ai))),
            f"cert4.no_I3_witness not 2x2 PSD at b={bi}")
    tr_noI = q12_add(q12_add(H_noI[0][0], H_noI[1][1]), H_noI[2][2])
    req(q12_is_real(tr_noI) and q12_real_sign(tr_noI[0], tr_noI[2]) < 0,
        "cert4.no_I3_witness: Tr(H) not strictly negative!")

    # 2) Verify G_0 = diag(3/10, 3/10, 4/10) IN W_C across all 2,187 words!
    nw = verify_w_membership_orbits(bases, elems, 6, (3, 3, 4), cert["W_membership_G0"], "cert4.W_G0")

    # 3) Verify exact 10-clique at G_0!
    G0_q12 = [[(3, 0, 0, 0), Q12_0, Q12_0], [Q12_0, (3, 0, 0, 0), Q12_0], [Q12_0, Q12_0, (4, 0, 0, 0)]]
    npairs = verify_exact_clique(
        bases, cert["clique_words_at_G0"], cert["clique_pair_seps_at_G0"], [G0_q12], 10, "cert4.clq10"
    )
    return {"no_I3_tr": tr_noI[0], "words_G0": nw, "clique": 10, "pairs": npairs}


# ==============================================================================
# [7/7] Summary Reconciliation & 41 Non-Vacuous Hostile Negative Controls
# ==============================================================================
def verify_summary_reconciliation(here, c1_counts, c2_res, c3_res, c4_res):
    sum_path = os.path.join(here, "results", "sibling_families_summary_r10.json")
    s = strict_load_summary_file(sum_path)
    req(s["track"] == "round10/sibling_families", "summary: wrong track")
    gs = s["global_status"]
    req(gs["alarms_below_45"] == 0 and gs["alarms_real_below_49"] == 0 and gs["non_hesse_m4_viable_found"] == 0,
        "summary: nonzero alarm count")
    ec = s["exact_classification"]
    req(ec["total_subgroups"] == 29 and ec["total_S3_classes"] == 10, "summary: classification counts mismatch")

    ef = s["exact_certificates"]["files"]
    req(len(ef) == 4, "summary: expected 4 exact cert files")
    tot_b = 0
    for fn, meta in ef.items():
        p = os.path.join(here, "certs", fn)
        req(os.path.isfile(p), f"summary: missing cert {fn}")
        req(os.path.getsize(p) == meta["bytes"], f"summary: byte size mismatch for {fn}")
        req(sha256_file(p) == meta["sha256"], f"summary: SHA-256 mismatch for {fn}")
        tot_b += meta["bytes"]
    req(tot_b == s["exact_certificates"]["total_compressed_bytes"], "summary: total cert bytes mismatch")
    req(len(c1_counts) == s["exact_certificates"]["w_empty_farkas_count"], "summary: cert1 count mismatch")
    req(c2_res["clique"] == s["exact_certificates"]["h40_f3_allstate"]["allstate_clique_size"], "summary: cert2 mismatch")
    req(c3_res["clique"] == s["exact_certificates"]["h42_f3_allstate"]["allstate_clique_size"], "summary: cert3 mismatch")
    req(c4_res["clique"] == s["exact_certificates"]["nonmax_only_h60"]["clique_size_at_G0"], "summary: cert4 mismatch")
    return tot_b


def run_hostile_negative_controls(c1, c2, c3, c4, pos_ctrls, classes_by_id):
    """Run 41 non-vacuous hostile negative controls directly through the real verifier functions!"""
    passed = 0

    def expect_reject(name, fn):
        nonlocal passed
        try:
            fn()
        except CertError:
            passed += 1
            return
        raise CertError(f"HOSTILE CONTROL FAILED TO REJECT: {name}")

    # --- Group A: Strict JSON & primitive type traps (8) ---
    expect_reject("NC01_dup_json_key", lambda: strict_loads_exact('{"a": 1, "a": 2}'))
    expect_reject("NC02_float_in_exact_json", lambda: strict_loads_exact('{"x": 1.5}'))
    expect_reject("NC03_nan_in_json", lambda: strict_loads_exact('{"x": NaN}'))
    expect_reject("NC04_inf_in_json", lambda: strict_loads_exact('{"x": Infinity}'))
    expect_reject("NC05_bool_as_int", lambda: req_int(True, "nc"))
    expect_reject("NC06_none_as_int", lambda: req_int(None, "nc"))
    expect_reject("NC07_str_as_int", lambda: req_int("5", "nc"))
    expect_reject("NC08_qsqrt3_sign_trap", lambda: req(q12_real_sign(1, -1) > 0, "1 - sqrt(3) < 0"))

    # --- Group B: Exact PD / PSD linear algebra traps (5) ---
    # 2x2 singular (det=0) must fail strict PD
    m2_sing = [[(1, 0, 0, 0), (1, 0, 0, 0)], [(1, 0, 0, 0), (1, 0, 0, 0)]]
    expect_reject("NC09_pd2_singular", lambda: req(q12_is_pd_2x2(m2_sing), "not PD"))
    # 2x2 indefinite (det < 0) must fail PSD
    m2_indef = [[(1, 0, 0, 0), (2, 0, 0, 0)], [(2, 0, 0, 0), (1, 0, 0, 0)]]
    expect_reject("NC10_psd2_indef", lambda: req(q12_is_psd_2x2(m2_indef), "not PSD"))
    # 2x2 non-Hermitian must fail PSD
    m2_nonh = [[(2, 0, 0, 0), (0, 1, 0, 0)], [(0, 1, 0, 0), (2, 0, 0, 0)]]
    expect_reject("NC11_psd2_non_herm", lambda: req(q12_is_psd_2x2(m2_nonh), "non-Herm"))
    # 3x3 with h00=2>0, d2=3>0, det=-5<0 (genuinely non-PD!) must fail 3x3 PD
    m3_bad = [
        [(2, 0, 0, 0), (1, 0, 0, 0), (1, 0, 0, 0)],
        [(1, 0, 0, 0), (2, 0, 0, 0), (1, 0, 0, 0)],
        [(1, 0, 0, 0), (1, 0, 0, 0), (-1, 0, 0, 0)],
    ]
    expect_reject("NC12_pd3_neg_det", lambda: req(q12_is_pd_3x3(m3_bad), "det < 0"))
    # 3x3 with sqrt(3) off-diag breaking PD: [[2, sqrt(3), 0], [sqrt(3), 1, 0], [0, 0, 1]] has d2 = 2 - 3 = -1 < 0!
    m3_s3_bad = [
        [(2, 0, 0, 0), (0, 0, 1, 0), Q12_0],
        [(0, 0, 1, 0), (1, 0, 0, 0), Q12_0],
        [Q12_0, Q12_0, (1, 0, 0, 0)],
    ]
    expect_reject("NC13_pd3_sqrt3_d2_neg", lambda: req(q12_is_pd_3x3(m3_s3_bad), "d2 < 0"))

    # --- Group C: Cert 1 (W = empty Farkas) hostile tampers (6) ---
    def t_c1(mut):
        cp = copy.deepcopy(c1)
        mut(cp)
        verify_cert1_w_empty(cp, classes_by_id)

    expect_reject("NC14_c1_wrong_kind", lambda: t_c1(lambda d: d.__setitem__("kind", "bogus")))
    expect_reject("NC15_c1_flip_H_sign", lambda: t_c1(
        lambda d: d["certs"][0]["cuts"][0].__setitem__("H", [-x for x in d["certs"][0]["cuts"][0]["H"]])
    ))
    expect_reject("NC16_c1_drop_half_cuts", lambda: t_c1(
        lambda d: d["certs"][1].__setitem__("cuts", d["certs"][1]["cuts"][:2])
    ))
    expect_reject("NC17_c1_non_orth_U", lambda: t_c1(
        lambda d: d["certs"][0]["U_cols_q12"][0][0].__setitem__(0, 99)
    ))
    expect_reject("NC18_c1_duplicate_name", lambda: t_c1(
        lambda d: d["certs"][1].__setitem__("name", d["certs"][0]["name"])
    ))
    expect_reject("NC19_c1_bad_word_len", lambda: t_c1(
        lambda d: d["certs"][0]["cuts"][0]["word"].append(0)
    ))

    # --- Group D: Cert 2 (H_4_0(F_3) All-State) hostile tampers (12) ---
    def t_c2(mut):
        cp = copy.deepcopy(c2)
        mut(cp)
        verify_cert2_h40_allstate(cp, classes_by_id)

    expect_reject("NC20_c2_nonzero_trace_cut", lambda: t_c2(
        lambda d: d["W_singleton_cuts"][0]["H"].__setitem__(0, d["W_singleton_cuts"][0]["H"][0] + 1)
    ))
    expect_reject("NC21_c2_zero_cut_wt", lambda: t_c2(
        lambda d: d["W_singleton_cuts"][0].__setitem__("wt", 0)
    ))
    expect_reject("NC22_c2_break_sum_zero", lambda: t_c2(
        lambda d: d["W_singleton_cuts"][0].__setitem__("wt", 5)
    ))
    expect_reject("NC23_c2_drop_orbit_I3", lambda: t_c2(
        lambda d: (d["W_membership_I3"]["decomps"].pop(),
                   d["W_membership_I3"].__setitem__("n_orbits", 71),
                   d["W_membership_I3"].__setitem__("n_psd2", d["W_membership_I3"]["n_psd2"] - 1))
    ))
    expect_reject("NC24_c2_tamper_psd2_neg_diag", lambda: t_c2(
        lambda d: next(x for x in d["W_membership_I3"]["decomps"] if x["kind"] == "psd2")["M"][0].__setitem__(0, -100)
    ))
    expect_reject("NC25_c2_tamper_rank1_neg_wt", lambda: t_c2(
        lambda d: next(x for x in d["W_membership_I3"]["decomps"] if x["kind"] == "rank1")["terms"][0][0].__setitem__(0, -999999)
    ))
    expect_reject("NC26_c2_dup_clique_word", lambda: t_c2(
        lambda d: d["clique_words"].__setitem__(1, list(d["clique_words"][0]))
    ))
    expect_reject("NC27_c2_drop_clique_pair", lambda: t_c2(
        lambda d: d["clique_pair_seps"].pop()
    ))
    expect_reject("NC28_c2_flip_clique_sep_tr", lambda: t_c2(
        lambda d: d["clique_pair_seps"][0][2].__setitem__(0, d["clique_pair_seps"][0][2][0] + 1000000)
    ))
    # Forged subgroup substitution (H_4_1 in place of H_4_0), forged U substitution, forged non-group perm!
    expect_reject("NC28b_c2_forged_H_elements", lambda: t_c2(
        lambda d: d.__setitem__("H_elements", [list(e) for e in classes_by_id["H_4_1"]["elems"]])
    ))
    expect_reject("NC28c_c2_forged_U_cols", lambda: t_c2(
        lambda d: d.__setitem__("U_cols_q12", [[list(x) for x in col] for col in exact_U_H0()])
    ))
    expect_reject("NC28d_c2_forged_non_group_perm", lambda: t_c2(
        lambda d: d["W_membership_I3"].__setitem__("perm", [1, 0, 2, 3])
    ))

    # --- Group E: Cert 3 (H_4_2(F_3) 1D Segment + All-State 11-Clique) hostile tampers (5) ---
    def t_c3(mut):
        cp = copy.deepcopy(c3)
        mut(cp)
        verify_cert3_h42_allstate(cp, classes_by_id)

    expect_reject("NC29_c3_nonzero_H11_seg", lambda: t_c3(
        lambda d: d["W_segment_plane_cuts"][0]["H"].__setitem__(2, 1)
    ))
    expect_reject("NC30_c3_tamper_W_lower", lambda: t_c3(
        lambda d: d["W_lower_cut"]["H"].__setitem__(2, -3)
    ))
    expect_reject("NC31_c3_tamper_W_upper", lambda: t_c3(
        lambda d: d["W_upper_cut"]["H"].__setitem__(4, -4)
    ))
    # Critical all-state test: add c*diag(1, -2, 1) to separator H so Tr(H G_0) is UNCHANGED (< 0),
    # while Tr(H G_1) = Tr(H G_0) + 2c/11 becomes > 0! Verifier MUST reject because G_1 is no longer separated!
    def _break_only_G1(d):
        hp = d["allstate_clique_pair_seps"][0][2]
        hp[0] += 1000000
        hp[2] -= 2000000
        hp[4] += 1000000
    expect_reject("NC32_c3_break_G1_keep_G0_tr", lambda: t_c3(_break_only_G1))
    expect_reject("NC33_c3_drop_G1_orbit", lambda: t_c3(
        lambda d: (d["W_membership_G1"]["decomps"].pop(),
                   d["W_membership_G1"].__setitem__("n_orbits", 71),
                   d["W_membership_G1"].__setitem__("n_psd2", d["W_membership_G1"]["n_psd2"] - 1))
    ))

    # --- Group F: Cert 4 (H_6_0 Nonmax-Only) & Positive Control tampers (5) ---
    def t_c4(mut):
        cp = copy.deepcopy(c4)
        mut(cp)
        verify_cert4_nonmax_only_h60(cp, classes_by_id)

    expect_reject("NC34_c4_flip_no_I3_tr", lambda: t_c4(
        lambda d: d["no_I3_witness"]["H"].__setitem__(4, d["no_I3_witness"]["H"][4] + 10000000)
    ))
    expect_reject("NC35_c4_drop_G0_orbit", lambda: t_c4(
        lambda d: (d["W_membership_G0"]["decomps"].pop(),
                   d["W_membership_G0"].__setitem__("n_orbits", 389),
                   d["W_membership_G0"].__setitem__("n_psd2", 389))
    ))
    expect_reject("NC36_c4_tamper_clq10_tr", lambda: t_c4(
        lambda d: d["clique_pair_seps_at_G0"][0][2].__setitem__(4, d["clique_pair_seps_at_G0"][0][2][4] + 1000000)
    ))
    # Drop 1 Bob POVM from Cabello 5x9 (only 8 settings -> must fail!)
    cab_name, cab_A, cab_B = pos_ctrls[1]
    expect_reject("NC37_ctrl_cabello_drop_1", lambda: verify_game_at_I3_q12(cab_A, cab_B[:-1], cab_name + "_drop1"))
    # Drop 1 Bob POVM from Fourier F7 7x7 (only 6 settings -> must fail!)
    f7_name, f7_A, f7_B = pos_ctrls[3]
    expect_reject("NC38_ctrl_f7_drop_1", lambda: verify_game_at_I3_q12(f7_A, f7_B[:-1], f7_name + "_drop1"))

    return passed


def main():
    # Strict startup guards: refuse -O, PYTHONOPTIMIZE=1, and any CLI arguments!
    if sys.flags.optimize != 0:
        sys.stderr.write("ERROR: refusing to run under Python -O / -OO optimization.\n")
        sys.exit(2)
    if os.environ.get("PYTHONOPTIMIZE", "") not in ("", "0"):
        sys.stderr.write("ERROR: refusing to run with PYTHONOPTIMIZE set.\n")
        sys.exit(2)
    if len(sys.argv) != 1:
        sys.stderr.write(f"ERROR: unexpected CLI arguments: {sys.argv[1:]!r}\n")
        sys.exit(2)

    t0_ns = time.monotonic_ns()
    here = os.path.dirname(os.path.abspath(__file__))

    # [1/7] Theorem S1: Complete Classification & F_3 Stabilizer Dichotomy
    classes_by_id = verify_theorem_s1_classification()
    print("[1/7] PASS Theorem S1: 29 diagonal subgroups (orders 3,4,5,6) -> 10 S_3-classes, all -H=H, "
          "Stab(F_3)=H_3_1, exact ray-by-ray H_6_1(F_3) ~= F7.")

    # [2/7] Theorem S2: Exact 14-Var Integer Polynomial Proof of Global 1-Axis Uniqueness
    verify_theorem_s2_one_axis_polynomial()
    print("[2/7] PASS Theorem S2: Exact 14-var Z-polynomial proof for all H_{n,0} (n>=1, all U in U(3)): "
          "G_22 >= max(G_00, G_11) & (I_3/3 in W_C => U ~ F_3) + Haagerup uniqueness.")

    # [3/7] Exact Positive Controls (5 live games, 0 uncovered words)
    pos_ctrls = build_positive_controls(classes_by_id)
    ctrl_strs = []
    for cname, A_bases, B_povms in pos_ctrls:
        nw = verify_game_at_I3_q12(A_bases, B_povms, cname)
        ctrl_strs.append(f"{cname}({len(A_bases)}x{len(B_povms)},0/{nw})")
    print("[3/7] PASS Positive Controls (5/5): " + ", ".join(ctrl_strs))

    # [4/7] Exact Cert 1: 5 W_C = empty Farkas dual proofs
    c1 = strict_load_exact_file(os.path.join(here, "certs", "cert_w_empty_siblings_r10.json.gz"))
    c1_counts = verify_cert1_w_empty(c1, classes_by_id)
    print("[4/7] PASS Cert 1 (5 exact W_C=empty Farkas duals): "
          + ", ".join(f"{k}(|S|={v})" for k, v in c1_counts.items()))

    # [5/7] Exact Cert 2: H_4_0(F_3) Complete All-State Certificate
    c2 = strict_load_exact_file(os.path.join(here, "certs", "cert_h40_f3_allstate_q12.json.gz"))
    c2_res = verify_cert2_h40_allstate(c2, classes_by_id)
    print(f"[5/7] PASS Cert 2 H_4_0(F_3) ALL-STATE: W_C={{I_3/3}} ({c2_res['cuts']} cuts rk={c2_res['rank']}, "
          f"{c2_res['words_I3']}/243 words) + {c2_res['clique']}-clique ({c2_res['pairs']}/136 pairs) => min_POVM >= 17.")

    # [6/7] Exact Cert 3 (H_4_2(F_3) 1D Segment + All-State 11-Clique) & Cert 4 (H_6_0 Nonmax-Only)
    c3 = strict_load_exact_file(os.path.join(here, "certs", "cert_h42_f3_allstate_q12.json.gz"))
    c3_res = verify_cert3_h42_allstate(c3, classes_by_id)
    c4 = strict_load_exact_file(os.path.join(here, "certs", "cert_nonmax_only_h60_q12.json.gz"))
    c4_res = verify_cert4_nonmax_only_h60(c4, classes_by_id)
    print(f"[6/7] PASS Cert 3 H_4_2(F_3) ALL-STATE: W_C=conv{{I/3,diag(4,3,4)/11}} ({c3_res['seg_cuts']} cuts rk={c3_res['rank']}, "
          f"243+243 words) + all-state {c3_res['clique']}-clique ({c3_res['pairs']}/55 pairs) => min_POVM >= 11.")
    print(f"      PASS Cert 4 H_6_0(U_Qi_2021) NONMAX-ONLY: I/3 excluded (Tr={c4_res['no_I3_tr']}<0) + "
          f"diag(3,3,4)/10 in W_C ({c4_res['words_G0']}/2187 words) + {c4_res['clique']}-clique ({c4_res['pairs']}/45 pairs) => min >= 10.")

    # [7/7] Summary Reconciliation & 41 Hostile Negative Controls
    tot_bytes = verify_summary_reconciliation(here, c1_counts, c2_res, c3_res, c4_res)
    n_nc = run_hostile_negative_controls(c1, c2, c3, c4, pos_ctrls, classes_by_id)
    elapsed_ms = (time.monotonic_ns() - t0_ns) // 1000000
    print(f"[7/7] PASS Summary JSON reconciled (4 certs = {tot_bytes} B) + {n_nc}/41 hostile negative controls rejected.")
    print(f"ALL 7/7 EXACT VERIFICATION CHECKS PASSED in {elapsed_ms} ms (stock stdlib, zero floats).")


if __name__ == "__main__":
    main()
