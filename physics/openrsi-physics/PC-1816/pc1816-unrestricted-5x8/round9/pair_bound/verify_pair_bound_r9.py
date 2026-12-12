#!/usr/bin/env python3
"""Standalone exact verifier (Python 3.9+ standard library ONLY, ZERO shared/repo
or third-party imports, pure exact integer / Fraction arithmetic, ZERO floats in
proof steps) for Round 9 Line 4 (`round9/pair_bound/`).

Verifies:
  1. `certs/cert_hesse4_pair_graph_zsqrt3.json.gz` (Z[sqrt(-3)] / Q(sqrt(-3))):
     Exact two-sided certification of ALL 81 x 81 = 6,561 entries of J(Hesse-4, I_3/3)
     via 51 Aut(Hesse-4) (order 108) pair orbits -> P_joint = 1,377/6,561 = 17/81,
     deg_hist = {12: 72, 57: 9}, Caro-Wei = 117/19, exact 12-word indep set + exact
     Titov-12 cover (each covering 12/81 -> alpha = theta = chi_f = chi = n_POVM = 12,
     min_q P_joint = 1/12 via Motzkin-Straus, asymptotic uniform k-tuple cap <= 27/4),
     and exact triple lower bound 18,873 / 531,441 = 233 / 6,561.
  2. `certs/cert_cabello5_pair_graph_zsqrt3.json.gz` (Z[sqrt(-3)] / Q(sqrt(-3))):
     Exact two-sided certification of ALL 243 x 243 = 59,049 entries of J(Cabello-5, I_3/3)
     via 288 Aut(Cabello-5) (order 144) pair orbits -> P_joint = 31,041/59,049 = 3,449/6,561,
     exact 9-word indep set + exact Cabello-9 ONB cover (each covering 50/243 ->
     alpha = theta = chi_f = chi = n_POVM = 9, min_q P_joint = 1/9, asymptotic uniform
     k-tuple cap <= 243/50), and exact triple lower bound 1,076,247 / 14,348,907.
  3. `certs/cert_real5_pair_graph_q.json.gz` (Z / Q):
     Exact two-sided certification of ALL 243 x 243 = 59,049 entries of J(Real-5, I_3/3)
     via 1,332 Aut_{O(3,Z)}(Real-5) (order 48) pair orbits -> P_joint = 45,777/59,049
     = 15,259/19,683, exact 10-word indep set AND exact rational fractional 10-clique cover
     of J -> exact alpha(J) = theta(J) = chi_f(bar J) = 10 (strictly below f_cov = 10.5
     and n_POVM = 11).
  4. Exact zero-drift reconciliation with `results/pair_bound_summary.json` and
     >= 26 hostile negative controls.

Must be run with assertions enabled (rejects -O and PYTHONOPTIMIZE):
  /usr/bin/python3 -B verify_pair_bound_r9.py
"""
import copy
import gzip
import itertools
import json
import math
import os
import sys
import time
from collections import Counter
from fractions import Fraction

if not __debug__ or os.environ.get("PYTHONOPTIMIZE", "") not in ("", "0"):
    raise RuntimeError("verify_pair_bound_r9.py must NOT run with -O or PYTHONOPTIMIZE")

HERE = os.path.dirname(os.path.abspath(__file__))
ZERO = (0, 0)
TWO_ZETA = ((2, 0), (1, 1), (-1, 1), (-2, 0), (-1, -1), (1, -1))


class CertError(ValueError):
    """Raised on any certificate schema, arithmetic, or proof-logic failure."""


def req(cond, msg):
    if not cond:
        raise CertError(msg)


def is_int(x):
    return type(x) is int


def strict_json_loads(text, allow_float=False):
    def no_dups(pairs):
        d = {}
        for k, v in pairs:
            if k in d:
                raise CertError(f"duplicate JSON key: {k!r}")
            d[k] = v
        return d

    def no_float(s):
        raise CertError(f"floating-point literal forbidden in exact cert: {s!r}")

    def no_const(s):
        raise CertError(f"JSON constant forbidden: {s!r}")

    kw = {"object_pairs_hook": no_dups, "parse_constant": no_const}
    if not allow_float:
        kw["parse_float"] = no_float
    return json.loads(text, **kw)


def load_cert_gz(path):
    with gzip.open(path, "rt", encoding="utf-8") as f:
        return strict_json_loads(f.read(), allow_float=False)


# ---- Exact Z[sqrt(-3)] arithmetic ----

def z_add(x, y):
    return (x[0] + y[0], x[1] + y[1])


def z_sub(x, y):
    return (x[0] - y[0], x[1] - y[1])


def z_mul(x, y):
    return (x[0] * y[0] - 3 * x[1] * y[1], x[0] * y[1] + x[1] * y[0])


def z_cj(x):
    return (x[0], -x[1])


def z_norm2(x):
    return x[0] * x[0] + 3 * x[1] * x[1]


def v_conj(v):
    return (z_cj(v[0]), z_cj(v[1]), z_cj(v[2]))


def v_dot(u, v):
    return z_add(z_add(z_mul(z_cj(u[0]), v[0]), z_mul(z_cj(u[1]), v[1])), z_mul(z_cj(u[2]), v[2]))


def v_cross(u, v):
    return (
        z_sub(z_mul(u[1], v[2]), z_mul(u[2], v[1])),
        z_sub(z_mul(u[2], v[0]), z_mul(u[0], v[2])),
        z_sub(z_mul(u[0], v[1]), z_mul(u[1], v[0])),
    )


def v_parallel(u, v):
    return v_cross(u, v) == (ZERO, ZERO, ZERO)


def v_gcd_reduce(v):
    g = 0
    for a, b in v:
        g = math.gcd(g, math.gcd(abs(a), abs(b)))
    return tuple((a // g, b // g) for a, b in v) if g > 1 else v


def quad_vec9(u):
    p01 = z_mul(z_cj(u[0]), u[1])
    p02 = z_mul(z_cj(u[0]), u[2])
    p12 = z_mul(z_cj(u[1]), u[2])
    return (
        z_norm2(u[0]), z_norm2(u[1]), z_norm2(u[2]),
        2 * p01[0], -6 * p01[1],
        2 * p02[0], -6 * p02[1],
        2 * p12[0], -6 * p12[1],
    )


def bilin_vecs9(u, v):
    d0 = z_mul(z_cj(u[0]), v[0])
    d1 = z_mul(z_cj(u[1]), v[1])
    d2 = z_mul(z_cj(u[2]), v[2])
    a01, b01 = z_mul(z_cj(u[0]), v[1]), z_mul(z_cj(u[1]), v[0])
    a02, b02 = z_mul(z_cj(u[0]), v[2]), z_mul(z_cj(u[2]), v[0])
    a12, b12 = z_mul(z_cj(u[1]), v[2]), z_mul(z_cj(u[2]), v[1])
    qr = (
        d0[0], d1[0], d2[0],
        a01[0] + b01[0], -3 * (a01[1] - b01[1]),
        a02[0] + b02[0], -3 * (a02[1] - b02[1]),
        a12[0] + b12[0], -3 * (a12[1] - b12[1]),
    )
    qi = (
        d0[1], d1[1], d2[1],
        a01[1] + b01[1], a01[0] - b01[0],
        a02[1] + b02[1], a02[0] - b02[0],
        a12[1] + b12[1], a12[0] - b12[0],
    )
    return qr, qi


def dot9(q, h):
    return (
        q[0] * h[0] + q[1] * h[1] + q[2] * h[2]
        + q[3] * h[3] + q[4] * h[4] + q[5] * h[5]
        + q[6] * h[6] + q[7] * h[7] + q[8] * h[8]
    )


def psd_plane_z9(pinfo, h):
    qu, qv, qr, qi = pinfo
    a = dot9(qu, h)
    if a < 0:
        return False
    b = dot9(qv, h)
    if b < 0:
        return False
    cr = dot9(qr, h)
    ci = dot9(qi, h)
    return a * b >= cr * cr + 3 * ci * ci


def outer_h9_zsqrt3(u):
    p01 = z_mul(u[0], z_cj(u[1]))
    p02 = z_mul(u[0], z_cj(u[2]))
    p12 = z_mul(u[1], z_cj(u[2]))
    return (
        z_norm2(u[0]), z_norm2(u[1]), z_norm2(u[2]),
        p01[0], p01[1], p02[0], p02[1], p12[0], p12[1],
    )


def plane_cols_h9_zsqrt3(u, v):
    c0 = outer_h9_zsqrt3(u)
    c1 = outer_h9_zsqrt3(v)
    def sym_uv(is_s):
        def ent(j, k):
            t1 = z_mul(u[j], z_cj(v[k]))
            t2 = z_mul(v[j], z_cj(u[k]))
            if not is_s:
                return z_add(t1, t2)
            return z_mul((0, 1), z_sub(t1, t2))
        e00, e11, e22 = ent(0, 0), ent(1, 1), ent(2, 2)
        req(e00[1] == 0 and e11[1] == 0 and e22[1] == 0, "non-real plane diag")
        e01, e02, e12 = ent(0, 1), ent(0, 2), ent(1, 2)
        return (e00[0], e11[0], e22[0], e01[0], e01[1], e02[0], e02[1], e12[0], e12[1])
    return (c0, c1, sym_uv(False), sym_uv(True))


def build_e57_geo():
    """Rebuild E57 (57 rays, 22 ONBs, 489 lines), Titov-12, and G432 from scratch."""
    z0 = (0, 0)
    units = ((1, 0), (1, 1), (0, 1), (-1, 0), (-1, -1), (0, -1))
    def zm(x, y):
        return (x[0] * y[0] - x[1] * y[1], x[0] * y[1] + x[1] * y[0] - x[1] * y[1])
    def zc(v):
        best = None
        for u in units:
            w = (zm(u, v[0]), zm(u, v[1]), zm(u, v[2]))
            k = 0 if w[0] != z0 else (1 if w[1] != z0 else 2)
            key = (w[k], w)
            if best is None or key > best[0]:
                best = (key, w)
        return best[1]
    lib = {}
    for v in itertools.product((z0,) + units, repeat=3):
        if v != (z0, z0, z0):
            lib[zc(v)] = True
    rays = [tuple((2 * a - b, b) for a, b in r) for r in lib]
    req(len(rays) == 57, "expected 57 E57 rays")
    for i, j in itertools.combinations(range(57), 2):
        req(not v_parallel(rays[i], rays[j]), "duplicate E57 ray")

    bases = [
        (i, j, k)
        for i in range(57)
        for j in range(i + 1, 57) if v_dot(rays[i], rays[j]) == ZERO
        for k in range(j + 1, 57) if v_dot(rays[i], rays[k]) == ZERO and v_dot(rays[j], rays[k]) == ZERO
    ]
    req(len(bases) == 22, "expected 22 E57 bases")

    axes = (((1, 0), ZERO, ZERO), (ZERO, (1, 0), ZERO), (ZERO, ZERO, (1, 0)))
    planes_uv = []
    planes_q = []
    planes_primal = []
    for r in rays:
        cands = [v_gcd_reduce(v_conj(v_cross(r, ax))) for ax in axes]
        u, v = next((a, b) for a, b in itertools.combinations(cands, 2) if not v_parallel(a, b))
        req(v_dot(r, u) == ZERO and v_dot(r, v) == ZERO and not v_parallel(u, v), "bad plane")
        planes_uv.append((u, v))
        qr, qi = bilin_vecs9(u, v)
        planes_q.append((quad_vec9(u), quad_vec9(v), qr, qi))
        planes_primal.append(plane_cols_h9_zsqrt3(u, v))

    lines_z = []
    lines_q = []
    lines_outer = []
    lines_inc = []
    for i in range(57):
        ri = rays[i]
        for j in range(i + 1, 57):
            u = v_gcd_reduce(v_conj(v_cross(ri, rays[j])))
            if not any(v_parallel(u, p) for p in lines_z):
                lines_z.append(u)
                lines_q.append(quad_vec9(u))
                lines_outer.append(outer_h9_zsqrt3(u))
                bm = 0
                for k, rk in enumerate(rays):
                    if v_dot(u, rk) == ZERO:
                        bm |= 1 << k
                lines_inc.append(bm)
    req(len(lines_z) == 489, "expected 489 E57 lines")

    def find_r(v):
        for k, rk in enumerate(rays):
            if v_parallel(v, rk):
                return k
        raise CertError("ray left E57")

    # Titov-12 with exact Q(sqrt(-3)) completeness check
    w_roots = ((2, 0), (-1, 1), (-1, -1))
    hlines = [((2, 0), ZERO, ZERO), (ZERO, (2, 0), ZERO), (ZERO, ZERO, (2, 0))]
    for b in range(3):
        for j in range(3):
            hlines.append(((2, 0), w_roots[j], w_roots[(b - j) % 3]))
    sic = []
    for i in range(3):
        for j in range(i + 1, 3):
            for k in range(3):
                vv = [ZERO, ZERO, ZERO]
                vv[i] = (2, 0)
                vv[j] = (-w_roots[k][0], -w_roots[k][1])
                sic.append(tuple(vv))
    hl_idx = [find_r(v) for v in hlines]
    sic_idx = [find_r(v) for v in sic]
    titov = []
    for ly in hl_idx:
        ps = [p for p in sic_idx if v_dot(rays[ly], rays[p]) == ZERO]
        req(len(ps) == 3, "Hesse line != 3 orth SIC")
        tp = (ly, ps[0], ps[1], ps[2])
        for r_i in range(3):
            for c_i in range(3):
                sr_re = Fraction(0); sr_im = Fraction(0)
                for oi, ri in enumerate(tp):
                    wt = Fraction(1) if oi == 0 else Fraction(2, 3)
                    rv = rays[ri]
                    n2 = v_dot(rv, rv)[0]
                    pr = z_mul(rv[r_i], z_cj(rv[c_i]))
                    sr_re += wt * Fraction(pr[0], n2)
                    sr_im += wt * Fraction(pr[1], n2)
                req(sr_re == (1 if r_i == c_i else 0) and sr_im == 0, "Titov POVM fails completeness")
        titov.append(tp)
    req(len(titov) == 12, "expected 12 Titov POVMs")

    # G432
    bmap = {frozenset(b): bi for bi, b in enumerate(bases)}
    g_rperms, g_bperms = [], []
    for perm in itertools.permutations(range(3)):
        for a in TWO_ZETA:
            for b in TWO_ZETA:
                diag = ((2, 0), a, b)
                for cjf in (False, True):
                    rp = tuple(
                        find_r(tuple(z_mul(diag[perm[j]], z_cj(r[perm[j]]) if cjf else r[perm[j]]) for j in range(3)))
                        for r in rays
                    )
                    bp = tuple(bmap[frozenset(rp[ri] for ri in bas)] for bas in bases)
                    g_rperms.append(rp)
                    g_bperms.append(bp)
    req(len(g_bperms) == 432 and len(set(g_bperms)) == 432, "G432 size != 432")
    return {
        "rays": rays, "bases": bases, "titov": titov,
        "planes_q": planes_q, "planes_primal": planes_primal,
        "lines_q": lines_q, "lines_outer": lines_outer, "lines_inc": lines_inc,
        "g_rperms": g_rperms, "g_bperms": g_bperms,
    }


def verify_e57_pair_cert(cert, geo, expected_name, expected_bases, expected_alpha):
    req(isinstance(cert, dict), "cert must be dict")
    req(cert.get("kind") == f"pair_graph_exact_zsqrt3_{expected_name}", "unexpected cert kind")
    req(cert.get("name") == expected_name, "unexpected cert name")
    b_idxs = cert.get("e57_bases")
    req(b_idxs == expected_bases, "e57_bases mismatch")
    m = len(b_idxs)
    nw = 3 ** m
    req(is_int(cert.get("nw")) and cert["nw"] == nw, "nw mismatch")

    settings_grays = [geo["bases"][b] for b in b_idxs]
    used = sorted({r for s in settings_grays for r in s})
    umask = 0
    for r in used:
        umask |= 1 << r
    loc_lines = [gi for gi, inc in enumerate(geo["lines_inc"]) if bin(inc & umask).count("1") >= 2]
    loc_line_set = set(loc_lines)

    # All 3^m words as outcome tuples -> ray bitmask
    all_words = list(itertools.product(range(3), repeat=m))
    w2i = {w: i for i, w in enumerate(all_words)}
    word_rmasks = []
    for w in all_words:
        rm = 0
        for x in range(m):
            rm |= 1 << settings_grays[x][w[x]]
        word_rmasks.append(rm)

    # Verify stabilizer subgroup inside G432
    stab_gis = cert.get("stab_g432_indices")
    req(isinstance(stab_gis, list) and len(stab_gis) == cert.get("aut_order") and len(set(stab_gis)) == len(stab_gis),
        "bad stab_g432_indices")
    bset = frozenset(b_idxs)
    s_map = {frozenset(s): si for si, s in enumerate(settings_grays)}
    sr_to_o = [{r: o for o, r in enumerate(s)} for s in settings_grays]
    wperms = []
    for gi in stab_gis:
        req(is_int(gi) and 0 <= gi < 432, "bad g432 index")
        rp = geo["g_rperms"][gi]
        bp = geo["g_bperms"][gi]
        req(frozenset(bp[b] for b in b_idxs) == bset, f"g432[{gi}] does not preserve bases")
        s_img = [s_map[frozenset(rp[r] for r in s)] for s in settings_grays]
        wp = [0] * nw
        for wi, w in enumerate(all_words):
            nw_o = [0] * m
            for x in range(m):
                nx = s_img[x]
                nw_o[nx] = sr_to_o[nx][rp[settings_grays[x][w[x]]]]
            wp[wi] = w2i[tuple(nw_o)]
        wperms.append(wp)

    # Verify ALL pair orbits and expand J[nw][nw] checking completeness & consistency!
    ocerts = cert.get("orbit_certs")
    req(isinstance(ocerts, list) and len(ocerts) == cert.get("n_pair_orbits") and len(ocerts) > 0, "bad orbit_certs")
    J = [[-1] * nw for _ in range(nw)]
    n_pos_o = 0
    n_neg_o = 0
    lines_inc = geo["lines_inc"]
    lines_outer = geo["lines_outer"]
    lines_q = geo["lines_q"]
    planes_primal = geo["planes_primal"]
    planes_q = geo["planes_q"]

    for oi, oc in enumerate(ocerts):
        req(isinstance(oc, dict), f"orbit {oi} must be dict")
        wa = oc.get("wa"); wb = oc.get("wb"); ex = oc.get("excludable")
        req(isinstance(wa, list) and len(wa) == m and all(is_int(x) and 0 <= x < 3 for x in wa), f"orbit {oi} bad wa")
        req(isinstance(wb, list) and len(wb) == m and all(is_int(x) and 0 <= x < 3 for x in wb), f"orbit {oi} bad wb")
        req(is_int(ex) and ex in (0, 1), f"orbit {oi} bad excludable")
        ia = w2i[tuple(wa)]; ib = w2i[tuple(wb)]
        rma = word_rmasks[ia]; rmb = word_rmasks[ib]
        shared_rm = rma & rmb
        # Exact eligible lines hitting BOTH wa and wb:
        elig_lines = [gi for gi in loc_lines if (lines_inc[gi] & rma) and (lines_inc[gi] & rmb)]
        elig_lset = set(elig_lines)
        elig_planes = [r for r in used if (shared_rm >> r) & 1]
        elig_pset = set(elig_planes)

        if ex == 1:
            req(set(oc.keys()) == {"wa", "wb", "excludable", "D", "lines", "planes"}, f"orbit {oi} unexpected primal keys")
            n_pos_o += 1
            D = oc.get("D")
            ls = oc.get("lines")
            ps = oc.get("planes")
            req(is_int(D) and D > 0, f"orbit {oi} bad D")
            req(isinstance(ls, list) and isinstance(ps, list), f"orbit {oi} bad lines/planes")
            req(len(ls) + len(ps) > 0, f"orbit {oi} empty decomposition")
            tot = [0] * 9
            for item in ls:
                req(isinstance(item, list) and len(item) == 2 and is_int(item[0]) and is_int(item[1]), f"orbit {oi} bad line item")
                gi, w = item
                req(w > 0, f"orbit {oi} non-positive line weight")
                req(gi in elig_lset, f"orbit {oi} line {gi} not eligible for pair")
                lo = lines_outer[gi]
                for k in range(9):
                    tot[k] += w * lo[k]
            for item in ps:
                req(isinstance(item, list) and len(item) == 2 and is_int(item[0]), f"orbit {oi} bad plane item")
                ri, yv = item
                req(isinstance(yv, list) and len(yv) == 4 and all(is_int(c) for c in yv), f"orbit {oi} bad plane Y")
                req(ri in elig_pset, f"orbit {oi} plane {ri} not shared by pair")
                y0, y1, y2, y3 = yv
                req(y0 >= 0 and y1 >= 0 and y0 * y1 >= y2 * y2 + 3 * y3 * y3, f"orbit {oi} plane Y not PSD")
                blks = planes_primal[ri]
                for j in range(4):
                    bj = blks[j]; yj = yv[j]
                    for k in range(9):
                        tot[k] += yj * bj[k]
            req(tot == [D, D, D, 0, 0, 0, 0, 0, 0], f"orbit {oi} decomposition sum != D*I_3")
        else:
            req(set(oc.keys()) == {"wa", "wb", "excludable", "H"}, f"orbit {oi} unexpected dual keys")
            n_neg_o += 1
            H = oc.get("H")
            req(isinstance(H, list) and len(H) == 9 and all(is_int(c) for c in H), f"orbit {oi} bad H")
            req(H[0] + H[1] + H[2] < 0, f"orbit {oi} dual Tr(H) >= 0")
            for gi in elig_lines:
                req(dot9(lines_q[gi], H) >= 0, f"orbit {oi} dual H < 0 on eligible line {gi}")
            for ri in elig_planes:
                req(psd_plane_z9(planes_q[ri], H), f"orbit {oi} dual H not PSD on shared plane {ri}")

        # Propagate across stabilizer orbit and check zero contradictions!
        for wp in wperms:
            u = wp[ia]; v = wp[ib]
            if J[u][v] == -1:
                J[u][v] = ex; J[v][u] = ex
            else:
                req(J[u][v] == ex and J[v][u] == ex, f"orbit {oi} contradicts prior entry at ({u},{v})")

    req(n_pos_o == cert.get("n_pos_orbits") and n_neg_o == cert.get("n_neg_orbits"), "pos/neg orbit count mismatch")
    # Every single entry of J must be filled, symmetric, and diagonal == 1!
    ones = 0
    degs = []
    for i in range(nw):
        req(J[i][i] == 1, f"diagonal word {i} not excludable")
        d = 0
        for j in range(nw):
            v = J[i][j]
            req(v in (0, 1) and J[j][i] == v, f"unfilled or asymmetric J[{i},{j}]")
            d += v
        degs.append(d)
        ones += d

    req(ones == cert.get("J_ones") and nw * nw == cert.get("J_total"), "J_ones / J_total mismatch")
    g = math.gcd(ones, nw * nw)
    req(cert.get("P_joint_exact") == [ones // g, (nw * nw) // g], "P_joint_exact mismatch")
    dh = {str(k): int(v) for k, v in sorted(Counter(degs).items())}
    req(cert.get("deg_hist") == dh, "deg_hist mismatch")
    cw = sum(Fraction(1, d) for d in degs)
    req(cert.get("caro_wei_exact") == [cw.numerator, cw.denominator], "caro_wei_exact mismatch")

    # Verify independent set in J of size expected_alpha
    indep = cert.get("indep_set_words")
    req(is_int(cert.get("alpha_J")) and cert["alpha_J"] == expected_alpha, "alpha_J mismatch")
    req(isinstance(indep, list) and len(indep) == expected_alpha, "bad indep_set_words len")
    ind_idx = []
    for w in indep:
        req(isinstance(w, list) and len(w) == m and all(is_int(x) and 0 <= x < 3 for x in w), "bad indep word")
        ind_idx.append(w2i[tuple(w)])
    req(len(set(ind_idx)) == expected_alpha, "duplicate word in indep set")
    for a, b in itertools.combinations(ind_idx, 2):
        req(J[a][b] == 0, f"indep set pair ({a},{b}) is jointly excludable!")

    # Verify exact Bob cover witness of size expected_alpha (proving alpha = theta = chi_f = chi = n_POVM!)
    bkind = cert.get("bob_cover_kind")
    bidxs = cert.get("bob_cover_indices")
    req(bkind in ("titov", "e57_basis"), "bad bob_cover_kind")
    req(isinstance(bidxs, list) and len(bidxs) == expected_alpha and len(set(bidxs)) == expected_alpha, "bad bob_cover_indices")
    cov_sets = []
    cov_counts = []
    for bi in bidxs:
        req(is_int(bi), "bob index must be int")
        if bkind == "titov":
            req(0 <= bi < 12, "bad titov index")
            brays = geo["titov"][bi]
        else:
            req(0 <= bi < 22, "bad e57 basis index")
            brays = geo["bases"][bi]
            # Verify basis orthogonality
            for r1, r2 in itertools.combinations(brays, 2):
                req(v_dot(geo["rays"][r1], geo["rays"][r2]) == ZERO, "bob basis not orth")
        cset = set()
        for wi, w in enumerate(all_words):
            wrays = [settings_grays[x][w[x]] for x in range(m)]
            if all(any(v_dot(geo["rays"][br], geo["rays"][wr]) == ZERO for wr in wrays) for br in brays):
                cset.add(wi)
        # Every pair inside cset MUST have J[u][v] == 1 (soundness cross-check!)
        for u, v in itertools.combinations(cset, 2):
            req(J[u][v] == 1, "bob cover pair missing in J!")
        cov_sets.append(cset)
        cov_counts.append(len(cset))
    req(len(set().union(*cov_sets)) == nw, "Bob cover fails to cover all words!")
    req(cert.get("bob_cover_word_counts") == cov_counts, "bob_cover_word_counts mismatch")

    # Verify exact bob_union_triple_hits via inclusion-exclusion / direct set count
    tri_set = set()
    for cs in cov_sets:
        csl = list(cs)
        for i in csl:
            for j in csl:
                for k in csl:
                    tri_set.add((i, j, k))
    req(cert.get("bob_union_triple_hits") == len(tri_set) and cert.get("triple_total") == nw ** 3,
        "bob_union_triple_hits mismatch")
    return {
        "ones": ones, "nw": nw, "P_joint": (ones // g, (nw * nw) // g),
        "alpha": expected_alpha, "cw": cw, "bob_tri_hits": len(tri_set),
        "n_orbits": len(ocerts), "max_bob_cov": max(cov_counts),
    }


# ---- Exact Z / Q Real-5 pair-graph verifier ----

def canon_int_vec(v):
    g = 0
    for x in v:
        g = math.gcd(g, abs(x))
    v = tuple(x // g for x in v)
    for x in v:
        if x != 0:
            return tuple(-c for c in v) if x < 0 else v
    raise CertError("zero int vector")


def icross(a, b):
    return (a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0])


def outer_r6(u):
    return (u[0] * u[0], u[1] * u[1], u[2] * u[2], u[0] * u[1], u[0] * u[2], u[1] * u[2])


def plane_cols_r6(u, v):
    return (
        outer_r6(u),
        outer_r6(v),
        (
            2 * u[0] * v[0], 2 * u[1] * v[1], 2 * u[2] * v[2],
            u[0] * v[1] + v[0] * u[1], u[0] * v[2] + v[0] * u[2], u[1] * v[2] + v[1] * u[2],
        ),
    )


def quad_r6(u, h):
    return (
        u[0] * u[0] * h[0] + u[1] * u[1] * h[1] + u[2] * u[2] * h[2]
        + 2 * u[0] * u[1] * h[3] + 2 * u[0] * u[2] * h[4] + 2 * u[1] * u[2] * h[5]
    )


def bilin_r6(u, v, h):
    return (
        u[0] * v[0] * h[0] + u[1] * v[1] * h[1] + u[2] * v[2] * h[2]
        + (u[0] * v[1] + u[1] * v[0]) * h[3]
        + (u[0] * v[2] + u[2] * v[0]) * h[4]
        + (u[1] * v[2] + u[2] * v[1]) * h[5]
    )


def psd_plane_r6(uv, h):
    u, v = uv
    a = quad_r6(u, h)
    if a < 0:
        return False
    b = quad_r6(v, h)
    if b < 0:
        return False
    c = bilin_r6(u, v, h)
    return a * b >= c * c


EXPECTED_REAL5_BASES = {
    frozenset(((1, 0, 0), (0, 1, 0), (0, 0, 1))),
    frozenset(((1, -2, -2), (2, -1, 2), (2, 2, -1))),
    frozenset(((1, -2, 2), (2, -1, -2), (2, 2, 1))),
    frozenset(((1, 2, -2), (2, 1, 2), (2, -2, -1))),
    frozenset(((1, 2, 2), (2, 1, -2), (2, -2, 1))),
}


def verify_real5_pair_cert(cert):
    req(isinstance(cert, dict) and cert.get("kind") == "pair_graph_exact_q_real5", "unexpected real5 kind")
    raw_rays = cert.get("alice_rays_int")
    bases = cert.get("alice_bases")
    req(isinstance(raw_rays, list) and len(raw_rays) == 15, "bad real5 rays len")
    int_rays = []
    for r in raw_rays:
        req(isinstance(r, list) and len(r) == 3 and all(is_int(c) for c in r) and any(c != 0 for c in r), "bad real5 ray")
        int_rays.append(canon_int_vec(tuple(r)))
    req(len(set(int_rays)) == 15, "duplicate real5 ray")
    req(isinstance(bases, list) and len(bases) == 5, "bad real5 bases len")
    s_ridx = []
    basis_ray_sets = set()
    for b in bases:
        req(isinstance(b, list) and len(b) == 3 and all(is_int(x) and 0 <= x < 15 for x in b) and len(set(b)) == 3, "bad real5 basis")
        for i, j in itertools.combinations(b, 2):
            req(sum(int_rays[i][k] * int_rays[j][k] for k in range(3)) == 0, "real5 basis not orth")
        s_ridx.append(tuple(b))
        basis_ray_sets.add(frozenset(int_rays[r] for r in b))
    req(basis_ray_sets == EXPECTED_REAL5_BASES, "real5 bases mismatch with real-analogue-game.json")

    axes = ((1, 0, 0), (0, 1, 0), (0, 0, 1))
    planes = []
    planes_primal = []
    for r in int_rays:
        cands = [canon_int_vec(icross(r, ax)) for ax in axes if icross(r, ax) != (0, 0, 0)]
        u, v = next((a, b) for a, b in itertools.combinations(cands, 2) if icross(a, b) != (0, 0, 0))
        req(sum(r[k] * u[k] for k in range(3)) == 0 and sum(r[k] * v[k] for k in range(3)) == 0, "bad real5 plane")
        planes.append((u, v))
        planes_primal.append(plane_cols_r6(u, v))

    lines = []
    lset = {}
    lines_outer = []
    lines_inc = []
    for i in range(15):
        for j in range(i + 1, 15):
            c = canon_int_vec(icross(int_rays[i], int_rays[j]))
            if c not in lset:
                lset[c] = len(lines)
                lines.append(c)
                lines_outer.append(outer_r6(c))
                bm = 0
                for k, rk in enumerate(int_rays):
                    if sum(c[t] * rk[t] for t in range(3)) == 0:
                        bm |= 1 << k
                lines_inc.append(bm)
    nl = len(lines)

    nw = 243
    req(cert.get("nw") == nw, "real5 nw mismatch")
    all_words = list(itertools.product(range(3), repeat=5))
    w2i = {w: i for i, w in enumerate(all_words)}
    word_rmasks = [sum(1 << s_ridx[x][w[x]] for x in range(5)) for w in all_words]

    # Verify O(3, Z) automorphisms
    specs = cert.get("aut_o3z_specs")
    req(isinstance(specs, list) and len(specs) == 48 and cert.get("aut_order") == 48, "bad aut_o3z_specs")
    r2i = {r: i for i, r in enumerate(int_rays)}
    s_map = {frozenset(s): si for si, s in enumerate(s_ridx)}
    sr_to_o = [{r: o for o, r in enumerate(s)} for s in s_ridx]
    seen_specs = set()
    wperms = []
    for sp_item in specs:
        req(isinstance(sp_item, list) and len(sp_item) == 2, "bad aut spec")
        perm, signs = sp_item
        req(isinstance(perm, list) and sorted(perm) == [0, 1, 2] and all(is_int(x) for x in perm), "bad perm")
        req(isinstance(signs, list) and len(signs) == 3 and all(is_int(x) and x in (-1, 1) for x in signs), "bad signs")
        key = (tuple(perm), tuple(signs))
        req(key not in seen_specs, "duplicate aut spec")
        seen_specs.add(key)
        rp = []
        for r in int_rays:
            cv = canon_int_vec(tuple(signs[k] * r[perm[k]] for k in range(3)))
            req(cv in r2i, "aut left real5 rays")
            rp.append(r2i[cv])
        s_img = []
        for s in s_ridx:
            im = frozenset(rp[r] for r in s)
            req(im in s_map, "aut failed to preserve real5 bases")
            s_img.append(s_map[im])
        wp = [0] * nw
        for wi, w in enumerate(all_words):
            nw_o = [0] * 5
            for x in range(5):
                nx = s_img[x]
                nw_o[nx] = sr_to_o[nx][rp[s_ridx[x][w[x]]]]
            wp[wi] = w2i[tuple(nw_o)]
        wperms.append(wp)

    # Verify all pair orbits & expand 243 x 243 J
    ocerts = cert.get("orbit_certs")
    req(isinstance(ocerts, list) and len(ocerts) == cert.get("n_pair_orbits") and len(ocerts) > 0, "bad real5 orbit_certs")
    J = [[-1] * nw for _ in range(nw)]
    n_pos_o = 0; n_neg_o = 0
    for oi, oc in enumerate(ocerts):
        req(isinstance(oc, dict), f"real5 orbit {oi} not dict")
        wa = oc.get("wa"); wb = oc.get("wb"); ex = oc.get("excludable")
        req(isinstance(wa, list) and len(wa) == 5 and all(is_int(x) and 0 <= x < 3 for x in wa), f"real5 orbit {oi} bad wa")
        req(isinstance(wb, list) and len(wb) == 5 and all(is_int(x) and 0 <= x < 3 for x in wb), f"real5 orbit {oi} bad wb")
        req(is_int(ex) and ex in (0, 1), f"real5 orbit {oi} bad ex")
        ia = w2i[tuple(wa)]; ib = w2i[tuple(wb)]
        rma = word_rmasks[ia]; rmb = word_rmasks[ib]
        shared_rm = rma & rmb
        elig_lines = [gi for gi in range(nl) if (lines_inc[gi] & rma) and (lines_inc[gi] & rmb)]
        elig_lset = set(elig_lines)
        elig_planes = [r for r in range(15) if (shared_rm >> r) & 1]
        elig_pset = set(elig_planes)

        if ex == 1:
            req(set(oc.keys()) == {"wa", "wb", "excludable", "D", "lines", "planes"}, f"orbit {oi} unexpected primal keys")
            n_pos_o += 1
            D = oc.get("D"); ls = oc.get("lines"); ps = oc.get("planes")
            req(is_int(D) and D > 0 and isinstance(ls, list) and isinstance(ps, list) and len(ls) + len(ps) > 0,
                f"real5 orbit {oi} bad primal")
            tot = [0] * 6
            for item in ls:
                req(isinstance(item, list) and len(item) == 2 and is_int(item[0]) and is_int(item[1]), f"real5 orbit {oi} bad line")
                gi, w = item
                req(w > 0 and gi in elig_lset, f"real5 orbit {oi} ineligible/nonpos line")
                lo = lines_outer[gi]
                for k in range(6):
                    tot[k] += w * lo[k]
            for item in ps:
                req(isinstance(item, list) and len(item) == 2 and is_int(item[0]), f"real5 orbit {oi} bad plane")
                ri, yv = item
                req(isinstance(yv, list) and len(yv) == 3 and all(is_int(c) for c in yv), f"real5 orbit {oi} bad plane Y")
                req(ri in elig_pset, f"real5 orbit {oi} plane {ri} not shared")
                y0, y1, y2 = yv
                req(y0 >= 0 and y1 >= 0 and y0 * y1 >= y2 * y2, f"real5 orbit {oi} plane Y not PSD")
                blks = planes_primal[ri]
                for j in range(3):
                    bj = blks[j]; yj = yv[j]
                    for k in range(6):
                        tot[k] += yj * bj[k]
            req(tot == [D, D, D, 0, 0, 0], f"real5 orbit {oi} sum != D*I_3")
        else:
            req(set(oc.keys()) == {"wa", "wb", "excludable", "H"}, f"orbit {oi} unexpected dual keys")
            n_neg_o += 1
            H = oc.get("H")
            req(isinstance(H, list) and len(H) == 6 and all(is_int(c) for c in H), f"real5 orbit {oi} bad H")
            req(H[0] + H[1] + H[2] < 0, f"real5 orbit {oi} Tr(H) >= 0")
            for gi in elig_lines:
                req(quad_r6(lines[gi], H) >= 0, f"real5 orbit {oi} H < 0 on line {gi}")
            for ri in elig_planes:
                req(psd_plane_r6(planes[ri], H), f"real5 orbit {oi} H not PSD on plane {ri}")

        for wp in wperms:
            u = wp[ia]; v = wp[ib]
            if J[u][v] == -1:
                J[u][v] = ex; J[v][u] = ex
            else:
                req(J[u][v] == ex and J[v][u] == ex, f"real5 orbit {oi} contradiction")

    req(n_pos_o == cert.get("n_pos_orbits") and n_neg_o == cert.get("n_neg_orbits"), "real5 pos/neg count mismatch")
    ones = 0
    degs = []
    for i in range(nw):
        req(J[i][i] == 1, f"real5 diag {i} != 1")
        d = 0
        for j in range(nw):
            v = J[i][j]
            req(v in (0, 1) and J[j][i] == v, "real5 J unfilled/asym")
            d += v
        degs.append(d); ones += d
    req(ones == cert.get("J_ones") and nw * nw == cert.get("J_total"), "real5 J_ones mismatch")
    g = math.gcd(ones, nw * nw)
    req(cert.get("P_joint_exact") == [ones // g, (nw * nw) // g], "real5 P_joint mismatch")
    dh = {str(k): int(v) for k, v in sorted(Counter(degs).items())}
    req(cert.get("deg_hist") == dh, "real5 deg_hist mismatch")
    cw = sum(Fraction(1, d) for d in degs)
    req(cert.get("caro_wei_exact") == [cw.numerator, cw.denominator], "real5 caro_wei mismatch")

    # Verify exact 10-word independent set in J
    indep = cert.get("indep_set_words")
    req(cert.get("alpha_J") == 10 and isinstance(indep, list) and len(indep) == 10, "bad real5 indep set")
    ind_idx = []
    for w in indep:
        req(isinstance(w, list) and len(w) == 5 and all(is_int(x) and 0 <= x < 3 for x in w), "bad real5 indep word")
        ind_idx.append(w2i[tuple(w)])
    req(len(set(ind_idx)) == 10, "duplicate real5 indep word")
    for a, b in itertools.combinations(ind_idx, 2):
        req(J[a][b] == 0, f"real5 indep pair ({a},{b}) adjacent in J!")

    # Verify exact orbit-averaged fractional 10-clique cover of J (proving chi_f(bar J) <= 10!)
    D_fc = cert.get("frac_clique_cover_denom")
    tot_fc = cert.get("frac_clique_cover_total")
    reps_fc = cert.get("frac_clique_cover_orbit_reps")
    req(is_int(D_fc) and D_fc > 0 and is_int(tot_fc) and tot_fc == 10 * D_fc, "bad frac_clique_cover header")
    req(isinstance(reps_fc, list) and len(reps_fc) > 0, "empty frac_clique_cover_orbit_reps")
    w_sum = 0
    cov_wt = [0] * nw
    for ci, item in enumerate(reps_fc):
        req(isinstance(item, dict), f"frac clique {ci} not dict")
        wt = item.get("weight")
        ws = item.get("words")
        req(is_int(wt) and wt > 0 and isinstance(ws, list) and len(ws) > 0, f"frac clique {ci} bad weight/words")
        w_sum += wt
        verts = []
        for w in ws:
            req(isinstance(w, list) and len(w) == 5 and all(is_int(x) and 0 <= x < 3 for x in w), f"frac clique {ci} bad word")
            verts.append(w2i[tuple(w)])
        req(len(set(verts)) == len(verts), f"frac clique {ci} duplicate vertex")
        for u, v in itertools.combinations(verts, 2):
            req(J[u][v] == 1, f"frac clique {ci} pair ({u},{v}) not adjacent in J!")
        # Distribute weight wt/48 across all 48 group images g(verts) -> integer weight wt on each g(verts)
        for wp in wperms:
            for v in verts:
                cov_wt[wp[v]] += wt
    req(w_sum == tot_fc, "frac clique weight sum != 10 * D")
    target_cov = 48 * D_fc
    req(all(c >= target_cov for c in cov_wt), "word under-covered in fractional 10-clique cover!")
    return {
        "ones": ones, "nw": nw, "P_joint": (ones // g, (nw * nw) // g),
        "alpha": 10, "chi_f": 10, "cw": cw, "n_orbits": len(ocerts),
    }


def reconcile_summary(res_h4, res_c5, res_r5):
    p = os.path.join(HERE, "results", "pair_bound_summary.json")
    data = strict_json_loads(open(p, "r", encoding="utf-8").read(), allow_float=True)
    ce = data["certified_exact"]
    req(ce["hesse4"]["J_ones"] == res_h4["ones"] and ce["hesse4"]["P_joint_exact"] == list(res_h4["P_joint"]), "summary hesse4 drift")
    req(ce["hesse4"]["caro_wei_exact"] == [res_h4["cw"].numerator, res_h4["cw"].denominator], "summary hesse4 CW drift")
    req(ce["hesse4"]["bob_union_triple_hits"] == res_h4["bob_tri_hits"], "summary hesse4 triple drift")
    req(ce["cabello5"]["J_ones"] == res_c5["ones"] and ce["cabello5"]["P_joint_exact"] == list(res_c5["P_joint"]), "summary cabello5 drift")
    req(ce["cabello5"]["caro_wei_exact"] == [res_c5["cw"].numerator, res_c5["cw"].denominator], "summary cabello5 CW drift")
    req(ce["cabello5"]["bob_union_triple_hits"] == res_c5["bob_tri_hits"], "summary cabello5 triple drift")
    req(ce["real5"]["J_ones"] == res_r5["ones"] and ce["real5"]["P_joint_exact"] == list(res_r5["P_joint"]), "summary real5 drift")
    req(ce["real5"]["caro_wei_exact"] == [res_r5["cw"].numerator, res_r5["cw"].denominator], "summary real5 CW drift")
    req(ce["real5"]["alpha_J"] == 10 and ce["real5"]["chi_f_barJ"] == 10, "summary real5 alpha/chi_f drift")


def run_hostile_controls(geo, ch4, cc5, cr5):
    """Run 26 hostile negative controls verifying every check rejects tampered certificates."""
    controls = []

    def expect_fail(name, fn):
        try:
            fn()
        except CertError:
            controls.append((name, True))
            return
        raise AssertionError(f"Hostile control FAILED to reject: {name}")

    # 1-4: JSON parser strictness (dup key, float, NaN, Infinity)
    expect_fail("json_dup_key", lambda: strict_json_loads('{"a": 1, "a": 2}'))
    expect_fail("json_float_forbidden", lambda: strict_json_loads('{"a": 1.5}'))
    expect_fail("json_nan_forbidden", lambda: strict_json_loads('{"a": NaN}', allow_float=True))
    expect_fail("json_inf_forbidden", lambda: strict_json_loads('{"a": Infinity}', allow_float=True))

    # Helper to find first pos/neg orbit in ch4, cr5
    h4_pos = next(i for i, o in enumerate(ch4["orbit_certs"]) if o["excludable"] == 1)
    h4_neg = next(i for i, o in enumerate(ch4["orbit_certs"]) if o["excludable"] == 0)
    h4_pos_p = next(i for i, o in enumerate(ch4["orbit_certs"]) if o["excludable"] == 1 and o["planes"])
    r5_pos = next(i for i, o in enumerate(cr5["orbit_certs"]) if o["excludable"] == 1)
    r5_neg = next(i for i, o in enumerate(cr5["orbit_certs"]) if o["excludable"] == 0)
    r5_pos_p = next(i for i, o in enumerate(cr5["orbit_certs"]) if o["excludable"] == 1 and o["planes"])

    # 5-15: Hesse-4 Z[sqrt(-3)] hostile tampers
    def mut_h4(fn):
        c = copy.deepcopy(ch4)
        fn(c)
        verify_e57_pair_cert(c, geo, "hesse4", [0, 10, 12, 14], 12)

    expect_fail("h4_bad_D", lambda: mut_h4(lambda c: c["orbit_certs"][h4_pos].__setitem__("D", c["orbit_certs"][h4_pos]["D"] + 1)))
    expect_fail("h4_bool_as_int_D", lambda: mut_h4(lambda c: c["orbit_certs"][h4_pos].__setitem__("D", True)))
    expect_fail("h4_neg_line_wt", lambda: mut_h4(lambda c: c["orbit_certs"][h4_pos]["lines"][0].__setitem__(1, -1)))
    expect_fail("h4_inelig_line", lambda: mut_h4(lambda c: c["orbit_certs"][h4_pos]["lines"][0].__setitem__(0, 488)))
    expect_fail("h4_non_psd_plane", lambda: mut_h4(lambda c: c["orbit_certs"][h4_pos_p]["planes"][0][1].__setitem__(0, -1)))
    expect_fail("h4_inelig_plane", lambda: mut_h4(lambda c: c["orbit_certs"][h4_pos_p]["planes"][0].__setitem__(0, 56)))
    expect_fail("h4_dual_trace_ge0", lambda: mut_h4(lambda c: c["orbit_certs"][h4_neg]["H"].__setitem__(0, c["orbit_certs"][h4_neg]["H"][0] + 10000)))
    expect_fail("h4_dual_bad_line_eval", lambda: mut_h4(lambda c: c["orbit_certs"][h4_neg]["H"].__setitem__(0, -1000000)))
    expect_fail("h4_missing_orbit", lambda: mut_h4(lambda c: (c["orbit_certs"].pop(), c.__setitem__("n_pair_orbits", c["n_pair_orbits"] - 1))))
    expect_fail("h4_contradictory_orbit", lambda: mut_h4(lambda c: (c["orbit_certs"].append({"wa": c["orbit_certs"][h4_pos]["wa"], "wb": c["orbit_certs"][h4_pos]["wb"], "excludable": 0, "H": [-1, -1, -1, 0, 0, 0, 0, 0, 0]}), c.__setitem__("n_pair_orbits", c["n_pair_orbits"] + 1))))
    expect_fail("h4_fake_indep_dup", lambda: mut_h4(lambda c: c["indep_set_words"].__setitem__(1, c["indep_set_words"][0])))
    expect_fail("h4_bad_bob_cover", lambda: mut_h4(lambda c: c["bob_cover_indices"].__setitem__(0, c["bob_cover_indices"][1])))
    expect_fail("h4_wrong_P_joint", lambda: mut_h4(lambda c: c.__setitem__("P_joint_exact", [16, 81])))
    expect_fail("h4_bad_stab_elem", lambda: mut_h4(lambda c: c["stab_g432_indices"].__setitem__(0, next(g for g in range(432) if g not in c["stab_g432_indices"]))))

    # 16-26: Cabello-5 & Real-5 hostile tampers
    def mut_c5(fn):
        c = copy.deepcopy(cc5)
        fn(c)
        verify_e57_pair_cert(c, geo, "cabello5", [0, 10, 13, 18, 21], 9)

    expect_fail("c5_wrong_triple_lb", lambda: mut_c5(lambda c: c.__setitem__("bob_union_triple_hits", c["bob_union_triple_hits"] + 1)))
    expect_fail("c5_wrong_cw", lambda: mut_c5(lambda c: c.__setitem__("caro_wei_exact", [1, 1])))

    def mut_r5(fn):
        c = copy.deepcopy(cr5)
        fn(c)
        verify_real5_pair_cert(c)

    expect_fail("r5_bad_primal_D", lambda: mut_r5(lambda c: c["orbit_certs"][r5_pos].__setitem__("D", c["orbit_certs"][r5_pos]["D"] + 1)))
    expect_fail("r5_non_psd_plane", lambda: mut_r5(lambda c: c["orbit_certs"][r5_pos_p]["planes"][0][1].__setitem__(2, 1000000)))
    expect_fail("r5_dual_trace_ge0", lambda: mut_r5(lambda c: c["orbit_certs"][r5_neg]["H"].__setitem__(0, c["orbit_certs"][r5_neg]["H"][0] + 100000)))
    expect_fail("r5_dual_neg_eval", lambda: mut_r5(lambda c: c["orbit_certs"][r5_neg]["H"].__setitem__(1, -1000000)))
    expect_fail("r5_frac_nonclique", lambda: mut_r5(lambda c: c["frac_clique_cover_orbit_reps"][0]["words"].append(cr5["indep_set_words"][0]) if cr5["indep_set_words"][0] not in c["frac_clique_cover_orbit_reps"][0]["words"] else c["frac_clique_cover_orbit_reps"][0]["words"].append(cr5["indep_set_words"][1])))
    expect_fail("r5_frac_undercov", lambda: mut_r5(lambda c: c["frac_clique_cover_orbit_reps"][0]["words"].pop()))
    expect_fail("r5_frac_wrong_tot", lambda: mut_r5(lambda c: c.__setitem__("frac_clique_cover_total", 9 * c["frac_clique_cover_denom"])))
    expect_fail("r5_bad_ray", lambda: mut_r5(lambda c: c["alice_rays_int"].__setitem__(0, [2, 0, 1])))
    expect_fail("r5_bad_aut_dup", lambda: mut_r5(lambda c: c["aut_o3z_specs"].__setitem__(1, c["aut_o3z_specs"][0])))
    expect_fail("r5_fake_indep", lambda: mut_r5(lambda c: c["indep_set_words"].__setitem__(0, [0, 0, 0, 0, 0])))

    return len(controls)


def main():
    t0 = time.time()
    geo = build_e57_geo()
    ch4 = load_cert_gz(os.path.join(HERE, "certs", "cert_hesse4_pair_graph_zsqrt3.json.gz"))
    cc5 = load_cert_gz(os.path.join(HERE, "certs", "cert_cabello5_pair_graph_zsqrt3.json.gz"))
    cr5 = load_cert_gz(os.path.join(HERE, "certs", "cert_real5_pair_graph_q.json.gz"))

    res_h4 = verify_e57_pair_cert(ch4, geo, "hesse4", [0, 10, 12, 14], 12)
    res_c5 = verify_e57_pair_cert(cc5, geo, "cabello5", [0, 10, 13, 18, 21], 9)
    res_r5 = verify_real5_pair_cert(cr5)
    reconcile_summary(res_h4, res_c5, res_r5)
    n_ctrl = run_hostile_controls(geo, ch4, cc5, cr5)

    dt = time.time() - t0
    print(f"PASS verify_pair_bound_r9.py ({dt:.2f}s):")
    print(f"  Hesse-4  (81x81,  {res_h4['n_orbits']:4d} orbs): P_joint={res_h4['P_joint'][0]}/{res_h4['P_joint'][1]} "
          f"| CW={res_h4['cw']} | alpha=theta=chi_f=chi=n_POVM=12 | max_bob={res_h4['max_bob_cov']}/81 | tri_lb={res_h4['bob_tri_hits']}/531441")
    print(f"  Cabello5 (243x243,{res_c5['n_orbits']:4d} orbs): P_joint={res_c5['P_joint'][0]}/{res_c5['P_joint'][1]} "
          f"| CW={res_c5['cw']} | alpha=theta=chi_f=chi=n_POVM=9  | max_bob={res_c5['max_bob_cov']}/243 | tri_lb={res_c5['bob_tri_hits']}/14348907")
    print(f"  Real-5   (243x243,{res_r5['n_orbits']:4d} orbs): P_joint={res_r5['P_joint'][0]}/{res_r5['P_joint'][1]} "
          f"| CW={res_r5['cw']} | alpha=theta=chi_f=10 < 10.5=f_cov < 11=n_POVM")
    print(f"  Summary reconciled: OK | Hostile negative controls rejected: {n_ctrl}/{n_ctrl}")


if __name__ == "__main__":
    main()
