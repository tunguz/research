#!/usr/bin/env python3
"""Standalone zero-float exact verifier for Round 10 Line 5 (round10/val_tails/).

Run strictly with stock system Python (3.9+, stdlib only, assertions enabled, no CLI args):
  /usr/bin/python3 -B round10/val_tails/verify_val_tails_r10.py

Verifies end-to-end with zero shared imports and zero floating-point AST nodes:
  0. Self-AST check (no float literals, no float() calls, no unused top-level defs) +
     cross-check against frozen Round 9 structure cert & valentiner_screen_r9.jsonl.
  1. Task 1 (certs/cert_val_33tails_exact_r10.json.gz):
     - Exact Z[omega, phi] W_C(Hesse copy 0) = {I_3/3} (9 traceless duals, sum = 0, Q(phi)-rank = 8)
     - Exact S_6 generator words mapping Hesse copy 0 -> Hesse copy c for all c = 0..9
     - ALL 33/33 Round 9 UNRESOLVED_TIGHT Valentiner tails: exact Z[omega] separators verified
       over Z[omega, phi] + full K=4 refutation tree replay (proving min_POVM >= 5 at I_3/3).
  2. Task 2 (certs/cert_val_mixed_standout_exact_r10.json.gz + results/*.json(l.gz)):
     - Exact Z[omega, phi] verification of all 142 standout orbits (128 empty_W all-state and 14 cliques at I_3/3,
       including KS13 m=5,6,7 and seven sampled-live Val_70 m=5 orbits)
     - Full reconciliation of all 24,321 Task 2 mixed Valentiner orbits (0 unresolved, 0 alarms)
       and 9/9 passed live positive/negative controls.
  3. Task 3 (certs/cert_val70_proj_excl_r10.json.gz + results/val70_proj_search_r10.json):
     - Exact Z[omega, phi] Val_70 orthogonality (Conv1 570 edges, Conv2 245 edges)
     - Exact Conv2 single 70-trit word proving 0 projective m x n games (1 <= m, n <= 70)
     - Exact 720-element S_6 group, 1,574 pairwise-distinct orb4 with Orbit-Stabilizer sum = C(70,4) = 916,895
     - Exact Two-Extension Non-Covering proof eliminating ALL C(70,6) = 131,115,985 and C(70,5) = 12,103,014
       subsets under Conv1, plus exact 9x70 and 4x12 Hesse-Titov positive controls!
  4. Built-in hostile negative controls (>= 40 targeted mutation tests rejecting every forged witness).
"""
import ast
import copy
import gzip
import json
import math
import os
import sys
import time
from fractions import Fraction
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent
R9_STRUCT = ROOT / "round9" / "exceptional" / "certs" / "cert_klein_val_structure_r9.json.gz"
R9_SCREEN = ROOT / "round9" / "exceptional" / "results" / "valentiner_screen_r9.jsonl"

Z0 = (0, 0, 0, 0)


# ---- Strict JSON loaders & type/key guards ----
def _reject_float(s):
    raise ValueError("Float forbidden in exact certificate: " + repr(s))


def _reject_const(s):
    raise ValueError("Non-finite JSON constant forbidden: " + repr(s))


def _no_dup_pairs(pairs):
    out = {}
    for k, v in pairs:
        if k in out:
            raise ValueError("Duplicate JSON key: " + repr(k))
        out[k] = v
    return out


def load_exact_gz(path):
    with gzip.open(path, "rt", encoding="utf-8") as f:
        return json.loads(
            f.read(),
            parse_float=_reject_float,
            parse_constant=_reject_const,
            object_pairs_hook=_no_dup_pairs,
        )


def load_receipt_json(path):
    return json.loads(
        path.read_text(encoding="utf-8"),
        parse_float=str,
        parse_constant=_reject_const,
        object_pairs_hook=_no_dup_pairs,
    )


def req_type(val, typ, msg):
    if type(val) is not typ:
        raise AssertionError(msg + ": expected " + typ.__name__ + ", got " + type(val).__name__)


def req_keys(obj, expected, msg):
    req_type(obj, dict, msg)
    if set(obj.keys()) != expected:
        raise AssertionError(msg + ": key mismatch " + str(sorted(obj.keys())))


def req_int_list(lst, n_exact, msg):
    req_type(lst, list, msg)
    if n_exact is not None and len(lst) != n_exact:
        raise AssertionError(msg + ": expected len " + str(n_exact))
    for x in lst:
        req_type(x, int, msg + " elem")


def req_zwp_vec(v, msg):
    req_type(v, list, msg)
    if len(v) != 3:
        raise AssertionError(msg + ": len != 3")
    out = []
    for c in v:
        req_int_list(c, 4, msg + " coord")
        out.append((c[0], c[1], c[2], c[3]))
    return (out[0], out[1], out[2])


# ---- Exact Z[omega, phi] & Q(phi) arithmetic ----
def zwp_add(x, y):
    return (x[0] + y[0], x[1] + y[1], x[2] + y[2], x[3] + y[3])


def zwp_sub(x, y):
    return (x[0] - y[0], x[1] - y[1], x[2] - y[2], x[3] - y[3])


def zwp_conj(x):
    return (x[0] - x[2], x[1] - x[3], -x[2], -x[3])


def zwp_mul(x, y):
    u0, u1, v0, v1 = x
    w0, w1, z0, z1 = y
    uw0 = u0 * w0 + u1 * w1
    uw1 = u0 * w1 + u1 * w0 + u1 * w1
    vz0 = v0 * z0 + v1 * z1
    vz1 = v0 * z1 + v1 * z0 + v1 * z1
    uz0 = u0 * z0 + u1 * z1
    uz1 = u0 * z1 + u1 * z0 + u1 * z1
    vw0 = v0 * w0 + v1 * w1
    vw1 = v0 * w1 + v1 * w0 + v1 * w1
    return (uw0 - vz0, uw1 - vz1, uz0 + vw0 - vz0, uz1 + vw1 - vz1)


def zwp_norm2(x):
    u0, u1, v0, v1 = x
    return (
        u0 * u0 + u1 * u1 - (u0 * v0 + u1 * v1) + v0 * v0 + v1 * v1,
        2 * u0 * u1 + u1 * u1 - (u0 * v1 + u1 * v0 + u1 * v1) + 2 * v0 * v1 + v1 * v1,
    )


def zp_mul(a, b):
    return (a[0] * b[0] + a[1] * b[1], a[0] * b[1] + a[1] * b[0] + a[1] * b[1])


def zp_sign(a0, a1):
    p = 2 * a0 + a1
    q = a1
    if p == 0 and q == 0:
        return 0
    if p >= 0 and q >= 0:
        return 1
    if p <= 0 and q <= 0:
        return -1
    lhs = p * p
    rhs = 5 * q * q
    if p > 0:
        return 1 if lhs > rhs else -1
    return -1 if lhs > rhs else 1


def zwp_dot(u, v):
    s = Z0
    for ui, vi in zip(u, v):
        s = zwp_add(s, zwp_mul(zwp_conj(ui), vi))
    return s


def zwp_bilin(u, v):
    s = Z0
    for ui, vi in zip(u, v):
        s = zwp_add(s, zwp_mul(ui, vi))
    return s


def zwp_cross_conj(u, v):
    w0 = zwp_sub(zwp_mul(u[1], v[2]), zwp_mul(u[2], v[1]))
    w1 = zwp_sub(zwp_mul(u[2], v[0]), zwp_mul(u[0], v[2]))
    w2 = zwp_sub(zwp_mul(u[0], v[1]), zwp_mul(u[1], v[0]))
    return (zwp_conj(w0), zwp_conj(w1), zwp_conj(w2))


def same_ray_zwp(u, v):
    w = zwp_cross_conj(u, v)
    return w[0] == Z0 and w[1] == Z0 and w[2] == Z0


def zwp_perp_basis(v):
    p = next(i for i in range(3) if v[i] != Z0)
    out = []
    for j in range(3):
        if j == p:
            continue
        b = [Z0, Z0, Z0]
        b[j] = zwp_conj(v[p])
        b[p] = zwp_sub(Z0, zwp_conj(v[j]))
        out.append((b[0], b[1], b[2]))
    return out[0], out[1]


def zwp_form(H_zwp, u, v):
    s = Z0
    for i in range(3):
        for j in range(3):
            s = zwp_add(s, zwp_mul(zwp_conj(u[i]), zwp_mul(H_zwp[i][j], v[j])))
    return s


def check_pos_plane_mat_zwp(H_zwp, ray):
    b1, b2 = zwp_perp_basis(ray)
    a = zwp_form(H_zwp, b1, b1)
    d = zwp_form(H_zwp, b2, b2)
    b = zwp_form(H_zwp, b1, b2)
    if a[2] != 0 or a[3] != 0 or d[2] != 0 or d[3] != 0:
        return False
    if zp_sign(a[0], a[1]) < 0 or zp_sign(d[0], d[1]) < 0:
        return False
    det = zwp_sub(zwp_mul(a, d), zwp_mul(b, zwp_conj(b)))
    return det[2] == 0 and det[3] == 0 and zp_sign(det[0], det[1]) >= 0


# Fast exact precomputed Z[phi] quadratic form (18 ints per vector) for hw9 in Z^9!
def precomp_quad18(u):
    n0 = zwp_norm2(u[0])
    n1 = zwp_norm2(u[1])
    n2 = zwp_norm2(u[2])
    p01 = zwp_mul(zwp_conj(u[0]), u[1])
    p02 = zwp_mul(zwp_conj(u[0]), u[2])
    p12 = zwp_mul(zwp_conj(u[1]), u[2])
    return (
        n0[0], n0[1], n1[0], n1[1], n2[0], n2[1],
        2 * p01[0] - p01[2], 2 * p01[1] - p01[3], -p01[0] - p01[2], -p01[1] - p01[3],
        2 * p02[0] - p02[2], 2 * p02[1] - p02[3], -p02[0] - p02[2], -p02[1] - p02[3],
        2 * p12[0] - p12[2], 2 * p12[1] - p12[3], -p12[0] - p12[2], -p12[1] - p12[3],
    )


def eval_quad18(q, h):
    s0 = (q[0] * h[0] + q[2] * h[1] + q[4] * h[2]
          + q[6] * h[3] + q[8] * h[4] + q[10] * h[5]
          + q[12] * h[6] + q[14] * h[7] + q[16] * h[8])
    s1 = (q[1] * h[0] + q[3] * h[1] + q[5] * h[2]
          + q[7] * h[3] + q[9] * h[4] + q[11] * h[5]
          + q[13] * h[6] + q[15] * h[7] + q[17] * h[8])
    return s0, s1


def precomp_bilin36(u, v):
    """Precompute exact Z[omega,phi] linear coefficients for <u|H|v> as 9 4-tuples -> 36 ints."""
    d0 = zwp_mul(zwp_conj(u[0]), v[0])
    d1 = zwp_mul(zwp_conj(u[1]), v[1])
    d2 = zwp_mul(zwp_conj(u[2]), v[2])
    a01 = zwp_mul(zwp_conj(u[0]), v[1])
    b01 = zwp_mul(zwp_conj(u[1]), v[0])
    a02 = zwp_mul(zwp_conj(u[0]), v[2])
    b02 = zwp_mul(zwp_conj(u[2]), v[0])
    a12 = zwp_mul(zwp_conj(u[1]), v[2])
    b12 = zwp_mul(zwp_conj(u[2]), v[1])
    w = (0, 0, 1, 0)
    wc = (-1, 0, -1, 0)
    # H_ij = a_ij + b_ij*w, H_ji = a_ij + b_ij*wc
    c01_a = zwp_add(a01, b01)
    c01_b = zwp_add(zwp_mul(w, a01), zwp_mul(wc, b01))
    c02_a = zwp_add(a02, b02)
    c02_b = zwp_add(zwp_mul(w, a02), zwp_mul(wc, b02))
    c12_a = zwp_add(a12, b12)
    c12_b = zwp_add(zwp_mul(w, a12), zwp_mul(wc, b12))
    return (d0, d1, d2, c01_a, c01_b, c02_a, c02_b, c12_a, c12_b)


def eval_bilin(cb, h):
    r0 = r1 = r2 = r3 = 0
    for c, hk in zip(cb, h):
        r0 += c[0] * hk
        r1 += c[1] * hk
        r2 += c[2] * hk
        r3 += c[3] * hk
    return (r0, r1, r2, r3)


def precomp_plane_info(ray):
    b1, b2 = zwp_perp_basis(ray)
    return (precomp_quad18(b1), precomp_quad18(b2), precomp_bilin36(b1, b2))


def check_hw9_plane(pinfo, h):
    q1, q2, cb = pinfo
    a0, a1 = eval_quad18(q1, h)
    if zp_sign(a0, a1) < 0:
        return False
    d0, d1 = eval_quad18(q2, h)
    if zp_sign(d0, d1) < 0:
        return False
    bv = eval_bilin(cb, h)
    nb = zwp_norm2(bv)
    ad = zp_mul((a0, a1), (d0, d1))
    return zp_sign(ad[0] - nb[0], ad[1] - nb[1]) >= 0


def check_hw9_pd_zw(h):
    """Exact 3x3 Hermitian PD check over Z[omega] (forward Sylvester minors)."""
    h00, h11, h22, a01, b01, a02, b02, a12, b12 = h
    if h00 <= 0:
        return False
    n01 = a01 * a01 - a01 * b01 + b01 * b01
    if h00 * h11 - n01 <= 0:
        return False
    n02 = a02 * a02 - a02 * b02 + b02 * b02
    n12 = a12 * a12 - a12 * b12 + b12 * b12
    pa = a01 * a12 - b01 * b12
    pb = a01 * b12 + b01 * a12 - b01 * b12
    qa = a02 - b02
    qb = -b02
    ra = pa * qa - pb * qb
    rb = pa * qb + pb * qa - pb * qb
    det = h00 * h11 * h22 + (2 * ra - rb) - h00 * n12 - h11 * n02 - h22 * n01
    return det > 0


# ---- Exact S_6 reflection & U_val action on Z[omega, phi] rays ----
def build_s6_ray_generators(rays, gens_zwp, U_num_zwp):
    def v_refl(v):
        n0 = sum(zwp_norm2(x)[0] for x in v)
        assert sum(zwp_norm2(x)[1] for x in v) == 0 and n0 > 0
        M = [[zwp_add((n0, 0, 0, 0) if i == j else Z0,
                      zwp_mul((-2, 0, 0, 0), zwp_mul(v[i], zwp_conj(v[j]))))
              for j in range(3)] for i in range(3)]
        g = n0
        for row in M:
            for q in row:
                for t in q:
                    g = math.gcd(g, abs(t))
        return [[(q[0] // g, q[1] // g, q[2] // g, q[3] // g) for q in row] for row in M]

    def v_apply(M, v, conj_v):
        vv = (zwp_conj(v[0]), zwp_conj(v[1]), zwp_conj(v[2])) if conj_v else v
        return (
            zwp_add(zwp_add(zwp_mul(M[0][0], vv[0]), zwp_mul(M[0][1], vv[1])), zwp_mul(M[0][2], vv[2])),
            zwp_add(zwp_add(zwp_mul(M[1][0], vv[0]), zwp_mul(M[1][1], vv[1])), zwp_mul(M[1][2], vv[2])),
            zwp_add(zwp_add(zwp_mul(M[2][0], vv[0]), zwp_mul(M[2][1], vv[1])), zwp_mul(M[2][2], vv[2])),
        )

    def find_ray(v):
        for idx, u in enumerate(rays):
            if same_ray_zwp(u, v):
                return idx
        raise AssertionError("S_6 generator image outside ray library")

    gens_M = [v_refl(req_zwp_vec(v, "s6_gen")) for v in gens_zwp]
    req_type(U_num_zwp, list, "U_val")
    assert len(U_num_zwp) == 3
    U_v = [list(req_zwp_vec(row, "U_val row")) for row in U_num_zwp]
    ray_perms = []
    for M, cj in [(M, False) for M in gens_M] + [(U_v, True)]:
        rp = [find_ray(v_apply(M, v, cj)) for v in rays]
        assert sorted(rp) == list(range(len(rays)))
        ray_perms.append(tuple(rp))
    return ray_perms


def build_local_lines_exact(local_rays):
    """Exact deduplicated cross-product lines (r_i x r_j)^* and exact ray->line masks."""
    nr = len(local_rays)
    lines = []
    line_orth = []
    for i in range(nr):
        ri = local_rays[i]
        for j in range(i + 1, nr):
            u = zwp_cross_conj(ri, local_rays[j])
            if u == (Z0, Z0, Z0):
                continue
            if any(same_ray_zwp(u, prev) for prev in lines):
                continue
            # Reduce integer gcd for compact arithmetic
            g = 0
            for q in u:
                for t in q:
                    g = math.gcd(g, abs(t))
            if g > 1:
                u = tuple((q[0] // g, q[1] // g, q[2] // g, q[3] // g) for q in u)
            lines.append(u)
            om = 0
            for k in range(nr):
                if zwp_dot(local_rays[k], u) == Z0:
                    om |= 1 << k
            line_orth.append(om)
    ray_lmasks = [0] * nr
    for li, om in enumerate(line_orth):
        for r in range(nr):
            if (om >> r) & 1:
                ray_lmasks[r] |= 1 << li
    return lines, ray_lmasks


def verify_hesse0_rigidity_exact(hesse0_rig, rays201, sets92):
    """Verify exact Z[omega, phi] W_C(Hesse copy 0) = {I_3/3}: 9 traceless Hermitian duals,
    sum == 0, PSD on all 4 planes of each word, exact Q(phi)-rank == 8!"""
    req_keys(hesse0_rig, {"hc0_onbs_in_val70", "duals_9"}, "hesse0_rigidity_zwp")
    hc0 = hesse0_rig["hc0_onbs_in_val70"]
    req_int_list(hc0, 4, "hc0_onbs")
    duals = hesse0_rig["duals_9"]
    req_type(duals, list, "duals_9")
    assert len(duals) == 9
    sum_mat = [[Z0, Z0, Z0] for _ in range(3)]
    rows_qp = []

    def qp_sub(x, y):
        return (x[0] - y[0], x[1] - y[1])

    def qp_mul(x, y):
        return (x[0] * y[0] + x[1] * y[1], x[0] * y[1] + x[1] * y[0] + x[1] * y[1])

    def qp_inv(x):
        a, b = x
        den = a * a + a * b - b * b
        assert den != 0
        return ((a + b) / den, -b / den)

    for ent in duals:
        req_keys(ent, {"word", "H_zwp"}, "dual_9 ent")
        w = ent["word"]
        req_int_list(w, 4, "dual_9 word")
        assert all(0 <= o < 3 for o in w)
        H_raw = ent["H_zwp"]
        req_type(H_raw, list, "H_zwp")
        assert len(H_raw) == 3
        H = [list(req_zwp_vec(row, "H_zwp row")) for row in H_raw]
        for r in range(3):
            for c in range(3):
                assert H[r][c] == zwp_conj(H[c][r]), "Not Hermitian"
                sum_mat[r][c] = zwp_add(sum_mat[r][c], H[r][c])
        assert zwp_add(zwp_add(H[0][0], H[1][1]), H[2][2]) == Z0, "Not traceless"
        assert H[0][0][2] == 0 and H[0][0][3] == 0 and H[1][1][2] == 0 and H[1][1][3] == 0
        for si in range(4):
            ray = rays201[sets92[hc0[si]][w[si]]]
            assert check_pos_plane_mat_zwp(H, ray), "Dual not PSD on plane"
        rows_qp.append([
            (Fraction(H[0][0][0]), Fraction(H[0][0][1])),
            (Fraction(H[1][1][0]), Fraction(H[1][1][1])),
            (Fraction(2 * H[0][1][0] - H[0][1][2]), Fraction(2 * H[0][1][1] - H[0][1][3])),
            (Fraction(H[0][1][2]), Fraction(H[0][1][3])),
            (Fraction(2 * H[0][2][0] - H[0][2][2]), Fraction(2 * H[0][2][1] - H[0][2][3])),
            (Fraction(H[0][2][2]), Fraction(H[0][2][3])),
            (Fraction(2 * H[1][2][0] - H[1][2][2]), Fraction(2 * H[1][2][1] - H[1][2][3])),
            (Fraction(H[1][2][2]), Fraction(H[1][2][3])),
        ])
    for r in range(3):
        for c in range(3):
            assert sum_mat[r][c] == Z0, "Sum of 9 Hesse duals != 0"
    # Exact Gaussian elimination over Q(phi) -> rank must be 8!
    basis = {}
    for row in rows_qp:
        r = list(row)
        for pi in sorted(basis):
            fac = r[pi]
            if fac[0] != 0 or fac[1] != 0:
                r = [qp_sub(r[k], qp_mul(fac, basis[pi][k])) for k in range(8)]
        piv = next((k for k in range(8) if r[k][0] != 0 or r[k][1] != 0), None)
        if piv is not None:
            invp = qp_inv(r[piv])
            basis[piv] = [qp_mul(x, invp) for x in r]
    assert len(basis) == 8, "Hesse-0 duals Q(phi)-rank != 8"


def verify_sep_table_and_tree(K_bins, words, seps_raw, tree, set_local_rays, nr, nl, plane_infos, line_q18s, ray_lmasks):
    """Verify exact Z[omega] separator table over Z[omega, phi] AND full K-partition refutation tree!"""
    req_type(words, list, "words")
    m = len(set_local_rays)
    assert len(words) >= K_bins + 1
    w_pm = []
    w_lm = []
    for w in words:
        req_int_list(w, m, "word")
        pm = 0
        lm = 0
        for s, o in enumerate(w):
            assert 0 <= o < len(set_local_rays[s])
            r = set_local_rays[s][o]
            pm |= 1 << r
            lm |= ray_lmasks[r]
        w_pm.append(pm)
        w_lm.append(lm)

    # Verify EVERY separator in seps_raw over Z[omega, phi]!
    req_type(seps_raw, list, "seps")
    seps_checked = []
    for sp in seps_raw:
        req_keys(sp, {"hw9", "p_mask", "l_mask_hex"}, "sep")
        hw9 = sp["hw9"]
        req_int_list(hw9, 9, "hw9")
        assert hw9[0] + hw9[1] + hw9[2] < 0, "Separator trace >= 0"
        pm = sp["p_mask"]
        req_type(pm, int, "p_mask")
        assert 0 <= pm < (1 << nr)
        lhex = sp["l_mask_hex"]
        req_type(lhex, str, "l_mask_hex")
        assert lhex.startswith("0x")
        lm = int(lhex, 16)
        assert 0 <= lm < (1 << nl)
        t = pm
        ri = 0
        while t:
            if t & 1:
                assert check_hw9_plane(plane_infos[ri], hw9), "Sep failed plane PSD"
            t >>= 1
            ri += 1
        t = lm
        li = 0
        while t:
            if t & 1:
                v0, v1 = eval_quad18(line_q18s[li], hw9)
                assert zp_sign(v0, v1) >= 0, "Sep failed line >= 0"
            t >>= 1
            li += 1
        seps_checked.append((pm, lm))

    # Replay full K-partition tree!
    full_p = (1 << nr) - 1
    full_l = (1 << nl) - 1
    n_seps = len(seps_checked)

    def check_fail(np_m, nl_m, sid):
        req_type(sid, int, "sid")
        if sid == -1:
            assert np_m == 0 and bin(nl_m).count("1") <= 2, "Invalid trivial rank<=2 leaf"
        else:
            assert 0 <= sid < n_seps
            sp_p, sp_l = seps_checked[sid]
            assert (np_m & ~sp_p) == 0 and (nl_m & ~sp_l) == 0, "Mask not covered by separator"

    def replay(node, bin_p, bin_l, used_bins, placed):
        req_type(node, list, "tree node")
        assert len(node) >= 3
        tag = node[0]
        wi = node[1]
        req_type(tag, str, "node tag")
        req_type(wi, int, "node word idx")
        assert 0 <= wi < len(words) and wi not in placed
        if tag == "L":
            assert len(node) == 3 and used_bins == K_bins
            sids = node[2]
            req_int_list(sids, K_bins, "leaf sids")
            for b in range(K_bins):
                check_fail(bin_p[b] & w_pm[wi], bin_l[b] & w_lm[wi], sids[b])
            return 1
        assert tag == "B" and len(node) == 4
        fails = node[2]
        ch = node[3]
        req_type(fails, list, "branch fails")
        req_type(ch, list, "branch children")
        max_b = used_bins + 1 if used_bins < K_bins else K_bins
        seen_b = set()
        for pair in fails:
            req_int_list(pair, 2, "fail pair")
            b, sid = pair
            assert 0 <= b < used_bins and b not in seen_b
            seen_b.add(b)
            check_fail(bin_p[b] & w_pm[wi], bin_l[b] & w_lm[wi], sid)
        cnt = 1
        placed.add(wi)
        for item in ch:
            req_type(item, list, "child item")
            assert len(item) == 2
            b, sub = item
            req_type(b, int, "child bin")
            assert 0 <= b < max_b and b not in seen_b
            seen_b.add(b)
            op, ol = bin_p[b], bin_l[b]
            if b == used_bins:
                bin_p[b], bin_l[b] = w_pm[wi], w_lm[wi]
                cnt += replay(sub, bin_p, bin_l, used_bins + 1, placed)
            else:
                bin_p[b], bin_l[b] = op & w_pm[wi], ol & w_lm[wi]
                cnt += replay(sub, bin_p, bin_l, used_bins, placed)
            bin_p[b], bin_l[b] = op, ol
        placed.remove(wi)
        assert seen_b == set(range(max_b)), "Incomplete branch coverage"
        return cnt

    return replay(tree, [full_p] * K_bins, [full_l] * K_bins, 0, set())


def generate_s6_group(gen_perms, n_elems):
    """Generate the full 720-element S_6 permutation group from verified exact generators."""
    idp = tuple(range(n_elems))
    perms = [idp]
    seen = {idp}
    q = [idp]
    while q:
        cur = q.pop()
        for gp in gen_perms:
            nxt = tuple(gp[x] for x in cur)
            if nxt not in seen:
                seen.add(nxt)
                perms.append(nxt)
                q.append(nxt)
    assert len(perms) == 720, "S_6 group order != 720"
    return perms


def s6_orbit_canon_and_size(subset, perms):
    """Return (canonical_min_tuple, exact_orbit_size) of subset under group perms."""
    s_set = frozenset(subset)
    canon = None
    stab = 0
    for p in perms:
        img = tuple(sorted(p[x] for x in subset))
        if canon is None or img < canon:
            canon = img
        if frozenset(img) == s_set:
            stab += 1
    assert len(perms) % stab == 0
    return canon, len(perms) // stab


def verify_t1_alarm_metadata_and_orbits(alarms, r9_alarms, hc10, perms92):
    """Verify 1-to-1 R9 alarm bijection, 33 pairwise distinct S_6-orbits, exact orbit_size,
    exact setting-type multiplicities, and exact family Hesse-copy constraints!"""
    assert len(alarms) == 33 and len(r9_alarms) == 33
    seen_orbits = set()
    for ai, (al, (r9_idx, r9_row)) in enumerate(zip(alarms, r9_alarms)):
        req_keys(al, {
            "alarm_idx", "r9_row_idx", "family", "m", "target_T", "orbit_size",
            "scr_rep", "cert_rep", "hesse_copy_idx", "all_hesse_copies",
            "nr", "nl", "words", "n_nodes", "n_unique_infeas_masks", "n_seps", "seps", "tree",
        }, "alarm " + str(ai))
        assert al["alarm_idx"] == ai and al["r9_row_idx"] == r9_idx
        assert al["family"] == r9_row["family"] and al["m"] == r9_row["m"]
        assert al["target_T"] == 4 and r9_row["target_T"] == 4
        assert al["orbit_size"] == r9_row["orbit_size"] and al["scr_rep"] == r9_row["rep"]
        assert al["nr"] == r9_row["nr"] and al["nl"] == r9_row["nl"]

        m = al["m"]
        cert_rep = al["cert_rep"]
        scr_rep = al["scr_rep"]
        req_int_list(cert_rep, m, "cert_rep")
        req_int_list(scr_rep, m, "scr_rep")
        assert len(set(cert_rep)) == m and all(0 <= s < 92 for s in cert_rep)
        assert len(set(scr_rep)) == m and all(0 <= s < 92 for s in scr_rep)

        # Verify setting-type multiplicity matches scr_rep (V45: 0..29, V120: 30..69, V36: 70..81, SIC: 82..91)
        def type_counts(rep):
            return (
                sum(1 for x in rep if x < 30),
                sum(1 for x in rep if 30 <= x < 70),
                sum(1 for x in rep if 70 <= x < 82),
                sum(1 for x in rep if 82 <= x < 92),
            )
        tc = type_counts(cert_rep)
        assert tc == type_counts(scr_rep), "Setting-type multiplicity mismatch scr_rep vs cert_rep"

        # Verify pairwise distinct S_6-orbits AND exact |S_6 . cert_rep| == orbit_size!
        canon, osz = s6_orbit_canon_and_size(cert_rep, perms92)
        assert canon not in seen_orbits, "Duplicate S_6-orbit across Task 1 alarms"
        seen_orbits.add(canon)
        assert osz == al["orbit_size"], "S_6 orbit_size mismatch on alarm " + str(ai)

        # Verify exact contained Hesse copies and family-specific constraints!
        cset = set(cert_rep)
        actual_hcs = [ci for ci, hc in enumerate(hc10) if set(hc).issubset(cset)]
        assert actual_hcs == al["all_hesse_copies"], "all_hesse_copies mismatch"
        hc_i = al["hesse_copy_idx"]
        req_type(hc_i, int, "hesse_copy_idx")
        assert hc_i in actual_hcs
        fam = al["family"]
        if fam == "hesse8_plus_c2":
            assert len(actual_hcs) >= 2 and tc == (0, m, 0, 0)
        elif fam == "hesse8_plus_v36":
            assert len(actual_hcs) >= 2 and tc == (0, 8, m - 8, 0)
        elif fam == "hesse8_plus_v45hit":
            assert len(actual_hcs) >= 2 and tc == (m - 8, 8, 0, 0)
        elif fam == "hesse4_plus_v45ks":
            assert len(actual_hcs) >= 1 and tc == (m - 4, 4, 0, 0)
        else:
            raise AssertionError("Unexpected Task 1 alarm family: " + str(fam))


# ---- Task 1 Verifier ----
def verify_task1_33tails(cert, r9_struct, r9_screen_rows):
    req_keys(cert, {
        "schema", "source_structure_cert", "source_screen_jsonl", "rays201_zwp", "sets92",
        "s6_generators_zwp", "U_val_num_zwp", "hesse_copies10", "hesse_copy_s6_words",
        "hesse0_rigidity_zwp", "n_alarms_resolved", "n_alarms_unresolved", "alarms",
    }, "cert_33tails")
    assert cert["schema"] == "val_33tails_exact_r10_v1"
    assert cert["n_alarms_resolved"] == 33 and cert["n_alarms_unresolved"] == 0
    assert len(r9_screen_rows) == 1091, "Expected 1091 frozen R9 screen rows"

    # Cross-check exact geometry against frozen Round 9 structure certificate!
    vd = r9_struct["valentiner"]
    exp_rays = vd["rays45_zwp"] + vd["rays120_zwp"] + vd["rays36_zwp"]
    assert cert["rays201_zwp"] == exp_rays, "rays201_zwp mismatch vs frozen R9 structure cert"
    exp_sets92 = (
        vd["onbs45"]
        + [[45 + x for x in o] for o in vd["onbs120"]]
        + [[165 + x for x in e] for e in vd["etfs6_12"]]
        + vd["sics10"]
    )
    assert cert["sets92"] == exp_sets92, "sets92 mismatch vs frozen R9 structure cert"
    assert cert["s6_generators_zwp"] == vd["generators_zwp"]
    assert cert["U_val_num_zwp"] == vd["U_val_num_zwp"]

    rays201 = [req_zwp_vec(v, "ray201") for v in cert["rays201_zwp"]]
    sets92 = [tuple(s) for s in cert["sets92"]]
    assert len(rays201) == 201 and len(sets92) == 92

    # 1. Exact W_C(Hesse copy 0) = {I_3/3}!
    verify_hesse0_rigidity_exact(cert["hesse0_rigidity_zwp"], rays201, sets92)

    # 2. Exact S_6 generators, full 720-element S_6 on sets92, and words mapping Hesse 0 -> c (0..9)!
    ray_gens = build_s6_ray_generators(rays201, cert["s6_generators_zwp"], cert["U_val_num_zwp"])
    orth201 = [[1 if zwp_dot(rays201[i], rays201[j]) == Z0 else 0 for j in range(201)] for i in range(201)]
    set_map = {tuple(sorted(s)): i for i, s in enumerate(sets92)}
    gen_set_perms = []
    for rp in ray_gens:
        for i in range(201):
            for j in range(i + 1, 201):
                assert orth201[rp[i]][rp[j]] == orth201[i][j]
        sp = tuple(set_map[tuple(sorted(rp[x] for x in s))] for s in sets92)
        assert sorted(sp) == list(range(92))
        gen_set_perms.append(sp)
    perms92 = generate_s6_group(gen_set_perms, 92)

    hc10 = cert["hesse_copies10"]
    hc_words = cert["hesse_copy_s6_words"]
    assert len(hc10) == 10 and len(hc_words) == 10
    assert hc10[0] == cert["hesse0_rigidity_zwp"]["hc0_onbs_in_val70"]
    for ci in range(10):
        req_int_list(hc10[ci], 4, "hc10")
        req_int_list(hc_words[ci], None, "hc_word")
        cur = list(hc10[0])
        for gi in hc_words[ci]:
            assert 0 <= gi < 5
            cur = [gen_set_perms[gi][x] for x in cur]
        assert sorted(cur) == sorted(hc10[ci]), "S_6 word failed for Hesse copy " + str(ci)

    # 3. Verify 33 distinct S_6-orbits + exact orbit_size + family constraints + EVERY exact 4-partition tree!
    r9_alarms = [(idx, r) for idx, r in enumerate(r9_screen_rows) if r["alarm"] is True]
    alarms = cert["alarms"]
    verify_t1_alarm_metadata_and_orbits(alarms, r9_alarms, hc10, perms92)

    plane_cache = [precomp_plane_info(v) for v in rays201]
    tot_nodes = 0
    tot_seps = 0
    for al in alarms:
        cert_rep = al["cert_rep"]
        r_ids = []
        rmap = {}
        set_local_rays = []
        for s in cert_rep:
            cur = []
            for gr in sets92[s]:
                if gr not in rmap:
                    rmap[gr] = len(r_ids)
                    r_ids.append(gr)
                cur.append(rmap[gr])
            set_local_rays.append(cur)
        assert len(r_ids) == al["nr"]
        local_rays = [rays201[g] for g in r_ids]
        lines, ray_lmasks = build_local_lines_exact(local_rays)
        assert len(lines) == al["nl"]
        local_pinfo = [plane_cache[g] for g in r_ids]
        local_lq18 = [precomp_quad18(u) for u in lines]

        assert len(al["seps"]) == al["n_seps"]
        vnodes = verify_sep_table_and_tree(
            4, al["words"], al["seps"], al["tree"],
            set_local_rays, al["nr"], al["nl"], local_pinfo, local_lq18, ray_lmasks,
        )
        assert vnodes == al["n_nodes"]
        tot_nodes += vnodes
        tot_seps += al["n_seps"]
    return tot_nodes, tot_seps, perms92


# ---- Task 3 Verifier ----
def verify_task3_val70_proj(cert, r9_struct):
    req_keys(cert, {
        "schema", "source_structure_cert", "rays165_zwp", "onbs70",
        "s6_generators_zwp", "U_val_num_zwp", "conv2_single_word70",
        "conv1_orb4_count", "conv1_tot_M", "conv1_tot_p5_fixes",
        "conv1_tot_orth_U", "conv1_tot_orth_U_killed", "conv1_orb4", "positive_controls",
    }, "cert_val70_proj")
    assert cert["schema"] == "val70_proj_excl_r10_v1"
    vd = r9_struct["valentiner"]
    assert cert["rays165_zwp"] == vd["rays45_zwp"] + vd["rays120_zwp"]
    assert cert["onbs70"] == vd["onbs45"] + [[45 + x for x in o] for o in vd["onbs120"]]

    rays165 = [req_zwp_vec(v, "ray165") for v in cert["rays165_zwp"]]
    onbs70 = [tuple(o) for o in cert["onbs70"]]
    for o in onbs70:
        assert len(o) == 3 and len(set(o)) == 3
        assert zwp_dot(rays165[o[0]], rays165[o[1]]) == Z0
        assert zwp_dot(rays165[o[0]], rays165[o[2]]) == Z0
        assert zwp_dot(rays165[o[1]], rays165[o[2]]) == Z0

    orth1 = [[0] * 165 for _ in range(165)]
    orth2 = [[0] * 165 for _ in range(165)]
    c1 = c2 = 0
    for i in range(165):
        for j in range(165):
            if zwp_dot(rays165[i], rays165[j]) == Z0:
                orth1[i][j] = 1
                if i < j:
                    c1 += 1
            if zwp_bilin(rays165[i], rays165[j]) == Z0:
                orth2[i][j] = 1
                if i < j:
                    c2 += 1
    assert c1 == 570 and c2 == 245

    # Conv2 single 70-trit word!
    w2 = cert["conv2_single_word70"]
    req_int_list(w2, 70, "conv2_word70")
    assert all(0 <= x < 3 for x in w2)
    for b in range(70):
        assert not all(any(orth2[onbs70[a][w2[a]]][br] for a in range(70)) for br in onbs70[b])

    # S_6 (720) group on Val_70 preserving orth1!
    ray_gens = build_s6_ray_generators(rays165, cert["s6_generators_zwp"], cert["U_val_num_zwp"])
    onb_map = {tuple(sorted(o)): i for i, o in enumerate(onbs70)}
    gen_p70 = []
    for rp in ray_gens:
        for i in range(165):
            for j in range(i + 1, 165):
                assert orth1[rp[i]][rp[j]] == orth1[i][j]
        op = tuple(onb_map[tuple(sorted(rp[x] for x in o))] for o in onbs70)
        assert sorted(op) == list(range(70))
        gen_p70.append(op)
    idp = tuple(range(70))
    perms70 = [idp]
    seen_p = {idp}
    q = [idp]
    while q:
        cur = q.pop()
        for gp in gen_p70:
            nxt = tuple(gp[x] for x in cur)
            if nxt not in seen_p:
                seen_p.add(nxt)
                perms70.append(nxt)
                q.append(nxt)
    assert len(perms70) == 720

    # Orbit-Stabilizer exhaustiveness of ALL 1,574 orb4 == C(70, 4) = 916,895!
    entries = cert["conv1_orb4"]
    assert len(entries) == 1574 and cert["conv1_orb4_count"] == 1574
    seen_canon = set()
    os_sum = 0
    for ent in entries:
        req_keys(ent, {"P", "w4", "bo", "uo", "M_certs", "orth_fixes"}, "orb4 ent")
        P = tuple(ent["P"])
        req_int_list(ent["P"], 4, "orb4 P")
        assert len(set(P)) == 4 and list(P) == sorted(P) and all(0 <= x < 70 for x in P)
        canon = min(tuple(sorted(p[x] for x in P)) for p in perms70)
        assert canon not in seen_canon
        seen_canon.add(canon)
        Ps = frozenset(P)
        stab = sum(1 for p in perms70 if frozenset(p[x] for x in P) == Ps)
        assert 720 % stab == 0
        os_sum += 720 // stab
    assert os_sum == 916895

    HIT_BB = [[0] * 3 for _ in range(70)]
    for a in range(70):
        for o in range(3):
            ar = onbs70[a][o]
            m = 0
            for b in range(70):
                for bo in range(3):
                    if orth1[ar][onbs70[b][bo]]:
                        m |= 1 << (3 * b + bo)
            HIT_BB[a][o] = m
    MASK_B0 = sum(1 << (3 * b) for b in range(70))

    def is_killed(cov):
        return (cov & (cov >> 1) & (cov >> 2) & MASK_B0) != 0

    def decode_word(code, m):
        req_type(code, int, "word code")
        assert code >= 0
        out = []
        for _ in range(m):
            out.append(code % 3)
            code //= 3
        assert code == 0
        return out

    tot_M = 0
    tot_p5_fixes = 0
    tot_orth_killed = 0
    for ent in entries:
        P = ent["P"]
        P_set = set(P)
        w4 = decode_word(ent["w4"], 4)
        cov4 = HIT_BB[P[0]][w4[0]] | HIT_BB[P[1]][w4[1]] | HIT_BB[P[2]][w4[2]] | HIT_BB[P[3]][w4[3]]
        assert not is_killed(cov4)
        bo_str = ent["bo"]
        u_str = ent["uo"]
        req_type(bo_str, str, "bo")
        req_type(u_str, str, "uo")
        assert len(bo_str) == 70 and len(u_str) == 70
        mask_active = 0
        for b in range(70):
            hm = (cov4 >> (3 * b)) & 7
            ch = bo_str[b]
            if hm == 0:
                assert ch == "."
            else:
                assert ch in ("0", "1", "2")
                bo = int(ch)
                assert ((hm >> bo) & 1) == 0
                mask_active |= 1 << (3 * b + bo)
        U = []
        M_exp = []
        for a in range(70):
            ch = u_str[a]
            if a in P_set:
                assert ch == "P"
            elif ch == "M":
                M_exp.append(a)
            else:
                assert ch in ("0", "1", "2")
                o = int(ch)
                assert (HIT_BB[a][o] & mask_active) == 0
                U.append((a, o))

        m_certs = ent["M_certs"]
        assert [mc[0] for mc in m_certs] == M_exp
        tot_M += len(M_exp)
        for mc in m_certs:
            assert len(mc) == 3
            x, w5_code, fixes = mc
            P5 = P + [x]
            w5 = decode_word(w5_code, 5)
            cov5 = (HIT_BB[P5[0]][w5[0]] | HIT_BB[P5[1]][w5[1]] | HIT_BB[P5[2]][w5[2]]
                    | HIT_BB[P5[3]][w5[3]] | HIT_BB[P5[4]][w5[4]])
            assert not is_killed(cov5)
            fix_map = {}
            for pair in fixes:
                req_int_list(pair, 2, "p5 fix")
                fix_map[pair[0]] = pair[1]
            tot_p5_fixes += len(fix_map)
            P5_set = set(P5)
            for z in range(70):
                if z in P5_set:
                    continue
                if is_killed(cov5 | HIT_BB[z][0]) and is_killed(cov5 | HIT_BB[z][1]) and is_killed(cov5 | HIT_BB[z][2]):
                    assert z in fix_map
                    w6 = decode_word(fix_map[z], 6)
                    P6 = P5 + [z]
                    cov6 = 0
                    for a_i, o_i in zip(P6, w6):
                        cov6 |= HIT_BB[a_i][o_i]
                    assert not is_killed(cov6)

        orth_map = {}
        for trip in ent["orth_fixes"]:
            req_int_list(trip, 3, "orth fix")
            orth_map[(trip[0], trip[1])] = trip[2]
        for i in range(len(U)):
            ai, oi = U[i]
            ri = onbs70[ai][oi]
            for j in range(i + 1, len(U)):
                aj, oj = U[j]
                rj = onbs70[aj][oj]
                if orth1[ri][rj] and is_killed(cov4 | HIT_BB[ai][oi] | HIT_BB[aj][oj]):
                    tot_orth_killed += 1
                    assert (ai, aj) in orth_map
                    w6 = decode_word(orth_map[(ai, aj)], 6)
                    P6 = P + [ai, aj]
                    cov6 = 0
                    for a_i, o_i in zip(P6, w6):
                        cov6 |= HIT_BB[a_i][o_i]
                    assert not is_killed(cov6)
    assert tot_M == cert["conv1_tot_M"] and tot_p5_fixes == cert["conv1_tot_p5_fixes"]
    assert tot_orth_killed == cert["conv1_tot_orth_U_killed"]

    # Positive controls: 9x70 inside Val_70 + 4x12 Hesse-Titov inside Val_165 (exact POVM completeness!)
    pc = cert["positive_controls"]
    req_keys(pc, {"ks9_v45_A", "ks9_val70_B", "hesse4_A", "titov12_povms_ray_ids", "titov12_sic0_ray_ids"}, "pos_ctrl")
    ks9_A = pc["ks9_v45_A"]
    ks9_B = pc["ks9_val70_B"]
    req_int_list(ks9_A, 9, "ks9_A")
    req_int_list(ks9_B, None, "ks9_B")
    assert len(set(ks9_A)) == 9 and all(0 <= a < 30 for a in ks9_A)
    assert len(set(ks9_B)) == len(ks9_B) and all(0 <= b < 70 for b in ks9_B)
    b_hit9 = [[[sum((1 << o) for o in range(3) if orth1[onbs70[a][o]][br]) for a in ks9_A] for br in onbs70[b]] for b in ks9_B]
    for code in range(19683):
        w = decode_word(code, 9)
        assert any(all(any((hs[s] >> w[s]) & 1 for s in range(9)) for hs in cur) for cur in b_hit9)

    h4_A = pc["hesse4_A"]
    t12 = pc["titov12_povms_ray_ids"]
    req_int_list(h4_A, 4, "hesse4_A")
    assert len(t12) == 12
    for povm in t12:
        req_int_list(povm, 4, "titov povm")
        hr = povm[0]
        for sr in povm[1:]:
            assert orth1[hr][sr] == 1
        wts = (3, 2, 2, 2)
        n2s = [(sum(zwp_norm2(x)[0] for x in rays165[r]), sum(zwp_norm2(x)[1] for x in rays165[r])) for r in povm]
        tot_den = (3, 0)
        for n2 in n2s:
            tot_den = zp_mul(tot_den, n2)
        for r_i in range(3):
            for c_i in range(3):
                s_entry = Z0
                for k in range(4):
                    fac = (wts[k], 0)
                    for j in range(4):
                        if j != k:
                            fac = zp_mul(fac, n2s[j])
                    vk = rays165[povm[k]]
                    s_entry = zwp_add(s_entry, zwp_mul((fac[0], fac[1], 0, 0), zwp_mul(vk[r_i], zwp_conj(vk[c_i]))))
                exp = (tot_den[0], tot_den[1], 0, 0) if r_i == c_i else Z0
                assert s_entry == exp
    for code in range(81):
        w = decode_word(code, 4)
        w_rays = [onbs70[h4_A[s]][w[s]] for s in range(4)]
        assert any(all(any(orth1[wr][br] for wr in w_rays) for br in povm) for povm in t12)
    return tot_M, tot_orth_killed


# ---- Task 2 Standout Exact Certifier & Full Results Reconciliation ----
def verify_task2_single_entry(ent, rays201, sets92, hc10, plane_cache, perms92, ks13_set, stab_ks13):
    """Verify a single Task 2 standout exact certificate entry (exact Z[omega,phi] proof +
    exact Hesse-copy containment + exact S_6 / Stab(KS13) orbit invariants)!"""
    req_type(ent, dict, "t2 ent")
    pt = ent["proof_type"]
    m = ent["m"]
    req_type(m, int, "t2 m")
    rep = ent["rep"]
    req_int_list(rep, m, "t2 rep")
    assert len(set(rep)) == m and all(0 <= s < 92 for s in rep)
    req_type(ent["contains_hesse4"], bool, "contains_hesse4")
    cset = set(rep)
    actual_hcs = [ci for ci, hc in enumerate(hc10) if set(hc).issubset(cset)]
    if ent["contains_hesse4"] is True:
        hci = ent["hesse_copy_idx"]
        req_type(hci, int, "hesse_copy_idx")
        assert 0 <= hci < 10 and hci in actual_hcs
    else:
        assert ent["hesse_copy_idx"] == -1 and len(actual_hcs) == 0

    s6_canon, _ = s6_orbit_canon_and_size(rep, perms92)
    tags = ent["tags"]
    req_type(tags, list, "t2 tags")
    has_ks13_tag = any(t.startswith("ks13_") for t in tags)
    ks13_canon = None
    ks13_osz = 0
    if has_ks13_tag:
        krep = ent["ks13_rep"]
        req_int_list(krep, m, "ks13_rep")
        assert len(set(krep)) == m and set(krep).issubset(ks13_set)
        k_s6_canon, _ = s6_orbit_canon_and_size(krep, perms92)
        assert k_s6_canon == s6_canon, "rep and ks13_rep not S_6-equivalent"
        ks13_canon, ks13_osz = s6_orbit_canon_and_size(krep, stab_ks13)
        req_type(ent["ks13_orb_sz"], int, "ks13_orb_sz")
        assert ks13_osz == ent["ks13_orb_sz"], "Forged ks13_orb_sz mismatch"
    if "val70_m5_live" in tags:
        assert m == 5 and all(0 <= s < 70 for s in rep)

    r_ids = []
    rmap = {}
    set_local_rays = []
    for s in rep:
        cur = []
        for gr in sets92[s]:
            if gr not in rmap:
                rmap[gr] = len(r_ids)
                r_ids.append(gr)
            cur.append(rmap[gr])
        set_local_rays.append(cur)
    local_pinfo = [plane_cache[g] for g in r_ids]

    if pt == "empty_W":
        cuts = ent["cuts"]
        req_type(cuts, list, "cuts")
        assert len(cuts) >= 1
        tot = [0] * 9
        for cut in cuts:
            req_keys(cut, {"word", "hw9"}, "empty_W cut")
            w = cut["word"]
            hw9 = cut["hw9"]
            req_int_list(w, m, "empty_W word")
            req_int_list(hw9, 9, "empty_W hw9")
            for s, o in enumerate(w):
                assert 0 <= o < len(set_local_rays[s])
                assert check_hw9_plane(local_pinfo[set_local_rays[s][o]], hw9)
            for q in range(9):
                tot[q] += hw9[q]
        assert check_hw9_pd_zw([-x for x in tot]), "-(sum hw9) not PD over Z[omega]"
    elif pt == "clique_at_I":
        T = ent["K_refuted"]
        req_type(T, int, "K_refuted")
        assert T == ent["target_T"] and ent["clique_size"] >= T + 1
        local_rays = [rays201[g] for g in r_ids]
        lines, ray_lmasks = build_local_lines_exact(local_rays)
        assert len(r_ids) == ent["nr"] and len(lines) == ent["nl"]
        local_lq18 = [precomp_quad18(u) for u in lines]
        words = ent["words"]
        assert len(words) == ent["clique_size"]
        w_pm = []
        w_lm = []
        for w in words:
            req_int_list(w, m, "clq word")
            pm = 0
            lm = 0
            for s, o in enumerate(w):
                r = set_local_rays[s][o]
                pm |= 1 << r
                lm |= ray_lmasks[r]
            w_pm.append(pm)
            w_lm.append(lm)
        seps_chk = []
        for sp in ent["seps"]:
            req_keys(sp, {"hw9", "p_mask", "l_mask_hex"}, "clq sep")
            hw9 = sp["hw9"]
            req_int_list(hw9, 9, "clq hw9")
            assert hw9[0] + hw9[1] + hw9[2] < 0
            pm = sp["p_mask"]
            lm = int(sp["l_mask_hex"], 16)
            t = pm
            ri = 0
            while t:
                if t & 1:
                    assert check_hw9_plane(local_pinfo[ri], hw9)
                t >>= 1
                ri += 1
            t = lm
            li = 0
            while t:
                if t & 1:
                    v0, v1 = eval_quad18(local_lq18[li], hw9)
                    assert zp_sign(v0, v1) >= 0
                t >>= 1
                li += 1
            seps_chk.append((pm, lm))
        seen_pairs = set()
        for trip in ent["pairs"]:
            req_int_list(trip, 3, "clq pair")
            a, b, sid = trip
            assert 0 <= a < b < len(words) and (a, b) not in seen_pairs
            seen_pairs.add((a, b))
            npm = w_pm[a] & w_pm[b]
            nlm = w_lm[a] & w_lm[b]
            if sid == -1:
                assert npm == 0 and bin(nlm).count("1") <= 2
            else:
                sp_p, sp_l = seps_chk[sid]
                assert (npm & ~sp_p) == 0 and (nlm & ~sp_l) == 0
        assert len(seen_pairs) == len(words) * (len(words) - 1) // 2
    else:
        assert pt == "kpart_tree_at_I"
        T = ent["K_refuted"]
        req_type(T, int, "K_refuted")
        assert T == ent["target_T"]
        local_rays = [rays201[g] for g in r_ids]
        lines, ray_lmasks = build_local_lines_exact(local_rays)
        assert len(r_ids) == ent["nr"] and len(lines) == ent["nl"]
        local_lq18 = [precomp_quad18(u) for u in lines]
        vn = verify_sep_table_and_tree(
            T, ent["words"], ent["seps"], ent["tree"],
            set_local_rays, ent["nr"], ent["nl"], local_pinfo, local_lq18, ray_lmasks,
        )
        assert vn == ent["n_nodes"]
    return s6_canon, ks13_canon, ks13_osz


def verify_task2_standout_and_results(cert_t2, cert_t1, r9_struct, perms92):
    vd = r9_struct["valentiner"]
    rays201 = [req_zwp_vec(v, "ray201") for v in (vd["rays45_zwp"] + vd["rays120_zwp"] + vd["rays36_zwp"])]
    sets92 = (
        [tuple(o) for o in vd["onbs45"]]
        + [tuple(45 + x for x in o) for o in vd["onbs120"]]
        + [tuple(165 + x for x in e) for e in vd["etfs6_12"]]
        + [tuple(s) for s in vd["sics10"]]
    )
    hc10 = cert_t1["hesse_copies10"]
    plane_cache = [precomp_plane_info(v) for v in rays201]

    req_keys(cert_t2, {
        "schema", "source_structure_cert", "ks13_indices_in_val70",
        "n_entries", "n_empty_W", "n_clique_at_I", "n_kpart_tree_at_I", "entries",
    }, "cert_t2_standout")
    assert cert_t2["schema"] == "val_mixed_standout_exact_r10_v1"

    # Recompute exact ks13_indices_in_val70 from frozen R9 structure cert & verify Stab(KS13) == 36!
    set_map = {tuple(sorted(s)): i for i, s in enumerate(sets92)}
    exp_ks13 = [set_map[tuple(sorted(o))] for o in vd["ks_unsat_val165_onbs"]]
    assert cert_t2["ks13_indices_in_val70"] == exp_ks13
    assert len(exp_ks13) == 13 and sum(1 for x in exp_ks13 if x < 30) == 9
    assert any(set(hc).issubset(set(exp_ks13)) for hc in hc10)
    ks13_set = frozenset(exp_ks13)
    stab_ks13 = [p for p in perms92 if frozenset(p[x] for x in exp_ks13) == ks13_set]
    assert len(stab_ks13) == 36

    entries = cert_t2["entries"]
    assert len(entries) == cert_t2["n_entries"]

    c_emp = c_clq = c_kp = 0
    seen_s6_all = set()
    seen_ks13 = {5: set(), 6: set(), 7: set()}
    seen_val70_m5_live = set()
    ks13_m5_orb_sum = 0
    ks13_m5_allstate = 0
    ks13_m6_allstate_sum = 0
    ks13_m6_total_sum = 0
    ks13_m7_h4_sum = 0

    for ent in entries:
        s6_canon, ks13_canon, ks13_osz = verify_task2_single_entry(
            ent, rays201, sets92, hc10, plane_cache, perms92, ks13_set, stab_ks13,
        )
        assert s6_canon not in seen_s6_all, "Duplicate S_6-orbit in cert_t2 entries"
        seen_s6_all.add(s6_canon)
        pt = ent["proof_type"]
        if pt == "empty_W":
            c_emp += 1
        elif pt == "clique_at_I":
            c_clq += 1
        else:
            c_kp += 1

        tags = ent["tags"]
        # Adding settings enlarges the viable marginal set. Containing Hesse
        # proves viability at I_3/3 but does not restrict all viable marginals to it.
        is_allstate = (pt == "empty_W")
        if "ks13_m5" in tags:
            assert ent["m"] == 5 and ks13_canon not in seen_ks13[5]
            seen_ks13[5].add(ks13_canon)
            if is_allstate:
                ks13_m5_allstate += 1
            ks13_m5_orb_sum += ks13_osz
        if "ks13_m6" in tags:
            assert ent["m"] == 6 and ks13_canon not in seen_ks13[6]
            seen_ks13[6].add(ks13_canon)
            ks13_m6_total_sum += ks13_osz
            if is_allstate:
                ks13_m6_allstate_sum += ks13_osz
        if "ks13_m7_hesse4" in tags:
            assert ent["m"] == 7 and ent["contains_hesse4"] is True and ks13_canon not in seen_ks13[7]
            seen_ks13[7].add(ks13_canon)
            ks13_m7_h4_sum += ks13_osz
        if "val70_m5_live" in tags:
            assert s6_canon not in seen_val70_m5_live
            seen_val70_m5_live.add(s6_canon)

    assert c_emp == cert_t2["n_empty_W"] and c_clq == cert_t2["n_clique_at_I"] and c_kp == cert_t2["n_kpart_tree_at_I"]
    assert len(seen_ks13[5]) == 59 and ks13_m5_allstate == 58 and ks13_m5_orb_sum == 1287
    assert len(seen_ks13[6]) == 73 and ks13_m6_allstate_sum == 1665 and ks13_m6_total_sum == 1707
    assert len(seen_ks13[7]) == 4 and ks13_m7_h4_sum == 84
    assert len(seen_val70_m5_live) == 7

    # Reconcile ALL 5 results/*.json(l.gz) files!
    res_dir = HERE / "results"
    r_ctrl = load_receipt_json(res_dir / "positive_controls_r10.json")
    assert r_ctrl["all_passed"] is True and len(r_ctrl["controls"]) == 9
    for cinfo in r_ctrl["controls"].values():
        assert cinfo["passed"] is True and cinfo["excluded"] == cinfo["expected_excluded"]

    r_33 = load_receipt_json(res_dir / "val_33tails_summary_r10.json")
    assert r_33["r9_unresolved_tight_alarms"] == 33 and r_33["r10_resolved_exact"] == 33 and r_33["r10_remaining_unresolved"] == 0
    assert r_33["state_scope"] == "I_3/3" and len(r_33["alarms"]) == 33
    for receipt, proof in zip(r_33["alarms"], cert_t1["alarms"]):
        assert receipt["status"] == "EXACT_EXCLUDED_AT_I3" and receipt["proved_min_povm_lb"] == 5
        assert receipt["alarm_idx"] == proof["alarm_idx"] and receipt["cert_rep"] == proof["cert_rep"]

    r_p70 = load_receipt_json(res_dir / "val70_proj_search_r10.json")
    assert len(r_p70["exhaustive_c_searches"]) == 10
    for sc_row in r_p70["exhaustive_c_searches"]:
        assert sc_row["full_hits"] == 0

    r_mix = load_receipt_json(res_dir / "val_mixed_m567_r10.json")
    assert r_mix["total_unique_s6_orbits"] == 24321 and r_mix["total_alarms"] == 0 and r_mix["total_unresolved"] == 0
    assert r_mix["val70_complete_m5_census"]["n_s6_orbits"] == 17964
    assert r_mix["val70_complete_m5_census"]["orbit_stabilizer_sum"] == 12103014
    with gzip.open(res_dir / "val_mixed_m567_r10.jsonl.gz", "rt", encoding="utf-8") as f:
        n_jl = 0
        for line in f:
            row = json.loads(line, parse_float=str, parse_constant=_reject_const, object_pairs_hook=_no_dup_pairs)
            assert row["excluded_all"] is True and row["nonmax_alarms"] == 0 and row["w_status"] != "w_indet"
            n_jl += 1
    assert n_jl == 24321
    return len(entries), n_jl, ks13_set, stab_ks13


# ---- Self-AST zero-float & zero-unused-def audit ----
def verify_self_ast():
    src = Path(__file__).read_text(encoding="utf-8")
    tree = ast.parse(src)
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and type(node.value).__name__ == "float":
            raise AssertionError("Float literal found in verifier AST")
        if isinstance(node, ast.Name) and node.id == "float":
            raise AssertionError("float reference found in verifier AST")
    top_defs = set()
    used_names = set()
    for node in tree.body:
        if isinstance(node, ast.FunctionDef):
            top_defs.add(node.name)
    for node in ast.walk(tree):
        if isinstance(node, ast.Name):
            used_names.add(node.id)
    unused = top_defs - used_names - {"main"}
    assert not unused, "Unused top-level defs: " + str(sorted(unused))


# ---- >= 50 Built-in Non-Vacuous Hostile Negative Controls ----
def run_negative_controls(cert_t1, cert_t2, cert_t3, r9_struct, r9_screen_rows, perms92, ks13_set, stab_ks13):
    n_pass = 0

    def expect_fail(name, fn):
        nonlocal n_pass
        try:
            fn()
        except Exception:
            n_pass += 1
            return
        raise AssertionError("Negative control FAILED to reject: " + name)

    # 1-6: JSON parser & type guards
    expect_fail("json_float", lambda: json.loads('{"a":1.5}', parse_float=_reject_float))
    expect_fail("json_nan", lambda: json.loads('{"a":NaN}', parse_constant=_reject_const))
    expect_fail("json_inf", lambda: json.loads('{"a":Infinity}', parse_constant=_reject_const))
    expect_fail("json_dup_key", lambda: json.loads('{"a":1,"a":2}', object_pairs_hook=_no_dup_pairs))
    expect_fail("req_type_bool_as_int", lambda: req_type(True, int, "b"))
    expect_fail("req_keys_extra", lambda: req_keys({"a": 1, "b": 2}, {"a"}, "k"))

    # 7-12: Exact Z[omega,phi] & Z[omega] algebra checks (ALL genuinely non-PD / negative!)
    expect_fail("pd_zero_h00", lambda: assert_true(check_hw9_pd_zw([0, 1, 1, 0, 0, 0, 0, 0, 0])))
    expect_fail("pd_neg_minor2", lambda: assert_true(check_hw9_pd_zw([1, 1, 5, 2, 0, 0, 0, 0, 0])))
    expect_fail("pd_neg_det", lambda: assert_true(check_hw9_pd_zw([2, 2, 1, 1, 0, 1, 0, -1, 0])))
    expect_fail("pd_singular_det0", lambda: assert_true(check_hw9_pd_zw([1, 1, 1, 1, 0, 1, 0, 1, 0])))
    expect_fail("zp_sign_neg", lambda: assert_true(zp_sign(-2, 1) >= 0))
    expect_fail("zp_sign_zero_strict", lambda: assert_true(zp_sign(0, 0) > 0))

    # 13-20: Hesse-0 rigidity mutations
    vd = r9_struct["valentiner"]
    rays201 = [req_zwp_vec(v, "r") for v in (vd["rays45_zwp"] + vd["rays120_zwp"] + vd["rays36_zwp"])]
    sets92 = (
        [tuple(o) for o in vd["onbs45"]]
        + [tuple(45 + x for x in o) for o in vd["onbs120"]]
        + [tuple(165 + x for x in e) for e in vd["etfs6_12"]]
        + [tuple(s) for s in vd["sics10"]]
    )
    hc10 = cert_t1["hesse_copies10"]
    plane_cache = [precomp_plane_info(v) for v in rays201]
    h0_base = cert_t1["hesse0_rigidity_zwp"]

    def mut_h0(fn):
        m = copy.deepcopy(h0_base)
        fn(m)
        verify_hesse0_rigidity_exact(m, rays201, sets92)

    expect_fail("h0_break_trace", lambda: mut_h0(lambda m: m["duals_9"][0]["H_zwp"][0][0].__setitem__(0, m["duals_9"][0]["H_zwp"][0][0][0] + 1)))
    expect_fail("h0_break_hermitian", lambda: mut_h0(lambda m: m["duals_9"][0]["H_zwp"][0][1].__setitem__(0, m["duals_9"][0]["H_zwp"][0][1][0] + 1)))
    expect_fail("h0_break_sum0", lambda: mut_h0(lambda m: m["duals_9"][0].__setitem__("H_zwp", [[list(Z0)] * 3 for _ in range(3)])))
    expect_fail("h0_wrong_word", lambda: mut_h0(lambda m: m["duals_9"][0]["word"].__setitem__(0, (m["duals_9"][0]["word"][0] + 1) % 3)))
    expect_fail("h0_rank_drop", lambda: mut_h0(lambda m: [d.__setitem__("H_zwp", [[list(Z0)] * 3 for _ in range(3)]) for d in m["duals_9"]]))
    expect_fail("h0_extra_key", lambda: mut_h0(lambda m: m.__setitem__("bogus", 1)))
    expect_fail("h0_drop_dual", lambda: mut_h0(lambda m: m["duals_9"].pop()))
    expect_fail("h0_wrong_onb", lambda: mut_h0(lambda m: m["hc0_onbs_in_val70"].__setitem__(0, 0)))

    # 21-33: Task 1 (Alarm 0 tree/sep + 33-orbit bijection/distinctness/orbit_size/family regression controls!)
    al0 = cert_t1["alarms"][0]
    r_ids0 = []
    rmap0 = {}
    slr0 = []
    for s in al0["cert_rep"]:
        cur = []
        for gr in sets92[s]:
            if gr not in rmap0:
                rmap0[gr] = len(r_ids0)
                r_ids0.append(gr)
            cur.append(rmap0[gr])
        slr0.append(cur)
    lr0 = [rays201[g] for g in r_ids0]
    ln0, rlm0 = build_local_lines_exact(lr0)
    pi0 = [plane_cache[g] for g in r_ids0]
    lq0 = [precomp_quad18(u) for u in ln0]

    def mut_al0(fn):
        w = copy.deepcopy(al0["words"])
        sp = copy.deepcopy(al0["seps"])
        tr = copy.deepcopy(al0["tree"])
        fn(w, sp, tr)
        v = verify_sep_table_and_tree(4, w, sp, tr, slr0, al0["nr"], al0["nl"], pi0, lq0, rlm0)
        assert v == al0["n_nodes"]

    expect_fail("t1_sep_pos_trace", lambda: mut_al0(lambda w, sp, tr: sp[0]["hw9"].__setitem__(0, abs(sp[0]["hw9"][1]) + abs(sp[0]["hw9"][2]) + 10000)))
    expect_fail("t1_sep_negate_hw9", lambda: mut_al0(lambda w, sp, tr: sp[0].__setitem__("hw9", [-x for x in sp[0]["hw9"]])))
    expect_fail("t1_sep_shrink_pmask", lambda: mut_al0(lambda w, sp, tr: [x.__setitem__("p_mask", 0) for x in sp]))
    expect_fail("t1_sep_shrink_lmask", lambda: mut_al0(lambda w, sp, tr: [x.__setitem__("l_mask_hex", "0x0") for x in sp]))
    expect_fail("t1_tree_drop_child", lambda: mut_al0(lambda w, sp, tr: tr[3].pop()))
    expect_fail("t1_tree_dup_word", lambda: mut_al0(lambda w, sp, tr: tr[3][0][1].__setitem__(1, tr[1])))
    expect_fail("t1_tree_fake_trivial_sid", lambda: mut_al0(lambda w, sp, tr: sp.clear()))
    expect_fail("t1_tree_bad_tag", lambda: mut_al0(lambda w, sp, tr: tr.__setitem__(0, "X")))
    expect_fail("t1_word_oob", lambda: mut_al0(lambda w, sp, tr: w[0].__setitem__(0, 3)))
    expect_fail("t1_wrong_r9_count", lambda: verify_task1_33tails(cert_t1, r9_struct, r9_screen_rows[:-1]))

    r9_alarms = [(idx, r) for idx, r in enumerate(r9_screen_rows) if r["alarm"] is True]
    al_meta_only = [{k: v for k, v in a.items()} for a in cert_t1["alarms"]]

    def mut_t1_orbits(fn):
        als = [dict(a) for a in al_meta_only]
        fn(als)
        verify_t1_alarm_metadata_and_orbits(als, r9_alarms, hc10, perms92)

    # Duplicate cert_rep from alarm 6 onto alarm 5 (same (10,30,310) bucket!) -> MUST reject!
    expect_fail("t1_dup_cert_rep_orbit", lambda: mut_t1_orbits(lambda als: als[5].__setitem__("cert_rep", list(als[6]["cert_rep"]))))
    # Forged orbit_size on alarm 0 (coupled with r9_row to isolate S_6 orbit_size check!)
    def mut_t1_forged_osz():
        als = [dict(a) for a in al_meta_only]
        r9a = [(idx, dict(r)) for idx, r in r9_alarms]
        als[0]["orbit_size"] = als[0]["orbit_size"] + 1
        r9a[0][1]["orbit_size"] = als[0]["orbit_size"]
        verify_t1_alarm_metadata_and_orbits(als, r9a, hc10, perms92)
    expect_fail("t1_forged_orbit_size", mut_t1_forged_osz)
    expect_fail("t1_forged_all_hesse", lambda: mut_t1_orbits(lambda als: als[0].__setitem__("all_hesse_copies", [0])))

    # 34-41: Task 3 (Val_70 projective exclusion) mutations
    def mut_t3(fn):
        c = copy.deepcopy(cert_t3)
        fn(c)
        verify_task3_val70_proj(c, r9_struct)

    expect_fail("t3_bad_schema", lambda: mut_t3(lambda c: c.__setitem__("schema", "bad")))
    expect_fail("t3_drop_orb4", lambda: mut_t3(lambda c: c["conv1_orb4"].pop()))
    expect_fail("t3_dup_orb4", lambda: mut_t3(lambda c: c["conv1_orb4"].__setitem__(1, copy.deepcopy(c["conv1_orb4"][0]))))
    expect_fail("t3_flip_bo_char", lambda: mut_t3(lambda c: c["conv1_orb4"][0].__setitem__("bo", "0" * 70)))
    expect_fail("t3_drop_M_cert", lambda: mut_t3(lambda c: c["conv1_orb4"][0]["M_certs"].pop()))
    expect_fail("t3_drop_orth_fix", lambda: mut_t3(lambda c: next(e for e in c["conv1_orb4"] if e["orth_fixes"])["orth_fixes"].pop()))
    expect_fail("t3_bad_titov_ray", lambda: mut_t3(lambda c: c["positive_controls"]["titov12_povms_ray_ids"][0].__setitem__(1, 0)))
    expect_fail("t3_bad_conv2_len", lambda: mut_t3(lambda c: c["conv2_single_word70"].pop()))

    # 42-52: Task 2 standout exact mutations — ALL routed through actual verify_task2_single_entry / bundle verifier!
    emp_ent = next(e for e in cert_t2["entries"] if e["proof_type"] == "empty_W" and "ks13_m5" in e["tags"])
    clq_ent = next(e for e in cert_t2["entries"] if e["proof_type"] == "clique_at_I" and e["contains_hesse4"] is True)

    def mut_t2_ent(base_ent, fn):
        e = copy.deepcopy(base_ent)
        fn(e)
        verify_task2_single_entry(e, rays201, sets92, hc10, plane_cache, perms92, ks13_set, stab_ks13)

    expect_fail("t2_emp_drop_cut", lambda: mut_t2_ent(emp_ent, lambda e: e["cuts"].clear()))
    expect_fail("t2_emp_negate_cut", lambda: mut_t2_ent(emp_ent, lambda e: e["cuts"][0].__setitem__("hw9", [-x for x in e["cuts"][0]["hw9"]])))
    expect_fail("t2_emp_shift_pos_sum", lambda: mut_t2_ent(emp_ent, lambda e: e["cuts"][0]["hw9"].__setitem__(0, e["cuts"][0]["hw9"][0] + 1000000000)))
    expect_fail("t2_emp_forged_ks13_orb_sz", lambda: mut_t2_ent(emp_ent, lambda e: e.__setitem__("ks13_orb_sz", e["ks13_orb_sz"] + 1)))
    expect_fail("t2_emp_non_ks13_rep", lambda: mut_t2_ent(emp_ent, lambda e: e.__setitem__("ks13_rep", [0, 1, 2, 3, 4])))
    expect_fail("t2_clq_drop_pair", lambda: mut_t2_ent(clq_ent, lambda e: e["pairs"].pop()))
    expect_fail("t2_clq_pos_tr", lambda: mut_t2_ent(clq_ent, lambda e: e["seps"][0]["hw9"].__setitem__(0, abs(e["seps"][0]["hw9"][1]) + abs(e["seps"][0]["hw9"][2]) + 1000000)))
    expect_fail("t2_clq_negate_sep", lambda: mut_t2_ent(clq_ent, lambda e: e["seps"][0].__setitem__("hw9", [-x for x in e["seps"][0]["hw9"]])))
    expect_fail("t2_clq_wrong_hesse_flag", lambda: mut_t2_ent(clq_ent, lambda e: e.__setitem__("hesse_copy_idx", -1)))
    expect_fail("t2_clq_fake_non_hesse", lambda: mut_t2_ent(clq_ent, lambda e: (e.__setitem__("contains_hesse4", False), e.__setitem__("hesse_copy_idx", -1))))

    def mut_t2_dup_orbit():
        c = copy.deepcopy(cert_t2)
        c["entries"][1] = copy.deepcopy(c["entries"][0])
        verify_task2_standout_and_results(c, cert_t1, r9_struct, perms92)
    expect_fail("t2_dup_s6_orbit", mut_t2_dup_orbit)

    return n_pass


def assert_true(cond):
    if not cond:
        raise AssertionError("Condition false")


def main():
    if (not __debug__) or sys.flags.optimize != 0 or os.environ.get("PYTHONOPTIMIZE", "") not in ("", "0"):
        sys.stderr.write("ERROR: Refusing to run under -O / PYTHONOPTIMIZE!\n")
        sys.exit(2)
    if len(sys.argv) != 1:
        sys.stderr.write("ERROR: Unexpected CLI arguments: " + str(sys.argv[1:]) + "\n")
        sys.exit(2)

    t0 = time.time()
    verify_self_ast()
    print("[0/4] Self-AST check PASSED (0 float literals, 0 float refs, 0 unused defs).")

    r9_struct = load_exact_gz(R9_STRUCT)
    r9_screen_rows = [
        json.loads(ln, parse_float=str, parse_constant=_reject_const, object_pairs_hook=_no_dup_pairs)
        for ln in R9_SCREEN.read_text(encoding="utf-8").splitlines() if ln.strip()
    ]
    assert len(r9_screen_rows) == 1091

    t1 = time.time()
    cert_t1 = load_exact_gz(HERE / "certs" / "cert_val_33tails_exact_r10.json.gz")
    tot_nodes, tot_seps, perms92 = verify_task1_33tails(cert_t1, r9_struct, r9_screen_rows)
    print("[1/4] Task 1 PASSED: 33/33 distinct S_6-orbit Valentiner tails excluded at I_3/3 over Z[omega,phi] (nodes="
          + str(tot_nodes) + ", seps=" + str(tot_seps) + ", " + str(int(time.time() - t1)) + "s).")

    t2 = time.time()
    cert_t2 = load_exact_gz(HERE / "certs" / "cert_val_mixed_standout_exact_r10.json.gz")
    n_t2_ex, n_t2_jl, ks13_set, stab_ks13 = verify_task2_standout_and_results(cert_t2, cert_t1, r9_struct, perms92)
    print("[2/4] Task 2 PASSED: " + str(n_t2_ex) + " distinct standout exact Z[omega,phi] certs (Stab(KS13)=36 verified) + "
          + str(n_t2_jl) + "/24321 mixed orbits reconciled (0 alarms, 9/9 controls, " + str(int(time.time() - t2)) + "s).")

    t3 = time.time()
    cert_t3 = load_exact_gz(HERE / "certs" / "cert_val70_proj_excl_r10.json.gz")
    tot_M, tot_ok = verify_task3_val70_proj(cert_t3, r9_struct)
    print("[3/4] Task 3 PASSED: Val_70 exact m<=6 projective exclusion Conv1+Conv2 (orb4=1574, M="
          + str(tot_M) + ", orth_killed=" + str(tot_ok) + ", 9x70 & 4x12 controls, " + str(int(time.time() - t3)) + "s).")

    t4 = time.time()
    n_neg = run_negative_controls(cert_t1, cert_t2, cert_t3, r9_struct, r9_screen_rows, perms92, ks13_set, stab_ks13)
    assert n_neg >= 50
    print("[4/4] Hostile negative controls PASSED: " + str(n_neg) + "/" + str(n_neg)
          + " non-vacuous controls rejected (" + str(int(time.time() - t4)) + "s).")
    print("ALL ROUND 10 LINE 5 (val_tails) CHECKS PASSED in " + str(int(time.time() - t0)) + "s!")


if __name__ == "__main__":
    main()
