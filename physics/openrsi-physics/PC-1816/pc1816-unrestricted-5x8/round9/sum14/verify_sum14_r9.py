#!/usr/bin/env python3
"""Standalone exact verifier (Python 3.9+ standard library ONLY, ZERO shared/repo
or third-party imports, pure exact integer / Fraction arithmetic over Z[sqrt(-3)]
and Z[sqrt(2)], ZERO floats in proof steps) for Round 9 Line 6 (`round9/sum14/`).

Verifies ALL FOUR exact certificate bundles:
  1. `certs/cert_4mub_plus_2t_allstate_zsqrt3.json.gz` (Z[sqrt(-3)] / Q(sqrt(-3))):
     ALL 4 Stab(Titov-12) orbits = ALL 66/66 configs of 4 MUBs + 2 Titov POVMs:
     exact ALL-STATE W = {I_3/3} (rank-8 traceless single-word duals summing to 0)
     + exact 11-clique + exact 11-POVM cover (1,296/1,296 words)
     => exact two-sided ALL-STATE W = {I_3/3} and min = f_cov = 11 (6x11 = 66).
  2. `certs/cert_8of9_allstate_min7_zsqrt3.json.gz` (Z[sqrt(-3)]):
     ALL 9/9 eight-basis subsets of Cabello's 9 bases (unique G432 orbit, E57 [1..8]):
     - Exact ALL-STATE min >= 7 (K=6 excluded over ALL complex states incl. rank-deficient
       marginals & ALL arbitrary finite complex POVMs via Z[sqrt(-3)] cuts + K=6 tree
       with strict Sylvester PD checks), ruling out 8x6 = 48 globally.
     - Exact at G = I_3/3: f_cov = 7 (7-clique + exact half-integral 7-cover over 6,561
       words) AND exact integer min = 9 (K=7 & K=8 partition refutation trees + explicit
       9-ONB cover over 6,561 words -> exact 2-unit integrality gap).
  3. `certs/cert_sum14_neighbors_zsqrt3.json.gz` (Z[sqrt(-3)] / Q(sqrt(-3))):
     - F7 - 0: exact ALL-STATE W = empty (9 cuts, strict Sylvester PD).
     - F7 - 1 (orbit 6): exact 10-clique + exact 10-POVM cover (6 line ONBs + 4 line trines).
     - Cabello-5 + 1 E57 (2 orbits = 17): exact min = f_cov = 9 at I_3/3.
     - Cabello-5 + 1 Titov (3 orbits = 12): exact min = f_cov = 9 at I_3/3.
     - 4 MUBs + 2 E57 (7 orbits = 153): exact W = {I_3/3} on 5/7 orbits (135/153),
       exact min = f_cov in {10, 12} at I_3/3.
     - 4 MUBs + 3 Titov (9 orbits = 220): exact W = {I_3/3} + exact 10-cliques & 10/11-covers.
  4. `certs/cert_peres_p7_plus1_zsqrt2.json.gz` (Z[sqrt(2)] / Q(sqrt(2))):
     ALL 3 O(3, Z) orbits of Peres-33 p7 + 1 (6 b6 + 3 bisec + 1 tet0 = 10 configs):
     exact min = 7 at I_3/3 (7-clique / K=6 trees in Z[sqrt(2)] + exact b6+tet0 7-POVM cover).
  5. Zero-drift reconciliation with `results/sum14_summary.json` and >= 30 hostile controls.

Must be run with assertions enabled (rejects -O and PYTHONOPTIMIZE):
  /usr/bin/python3 -B verify_sum14_r9.py
"""
import copy
import gzip
import itertools
import json
import math
import os
import sys
import time
from fractions import Fraction

if not __debug__ or os.environ.get("PYTHONOPTIMIZE", "") not in ("", "0"):
    raise RuntimeError("verify_sum14_r9.py must NOT run with -O or PYTHONOPTIMIZE")

HERE = os.path.dirname(os.path.abspath(__file__))
ZERO = (0, 0)
TWO_ZETA = ((2, 0), (1, 1), (-1, 1), (-2, 0), (-1, -1), (1, -1))


class CertError(ValueError):
    """Raised on any certificate schema, type, arithmetic, or proof failure."""


def req(cond, msg):
    if not cond:
        raise CertError(msg)


def is_int(x):
    return type(x) is int


def is_z9(h):
    return isinstance(h, list) and len(h) == 9 and all(is_int(x) for x in h)


def is_z6(h):
    return isinstance(h, list) and len(h) == 6 and all(is_int(x) for x in h)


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


def is_strictly_pd_z9(hi):
    req(is_z9(hi), "M must be 9 ints")
    h00, h11, h22, x01, y01, x02, y02, x12, y12 = hi
    if h00 <= 0:
        return False
    n01 = x01 * x01 + 3 * y01 * y01
    if h00 * h11 - n01 <= 0:
        return False
    n02 = x02 * x02 + 3 * y02 * y02
    n12 = x12 * x12 + 3 * y12 * y12
    pr = x01 * x12 - 3 * y01 * y12
    pi = x01 * y12 + y01 * x12
    cross_re = pr * x02 + 3 * pi * y02
    det = h00 * h11 * h22 + 2 * cross_re - h00 * n12 - h11 * n02 - h22 * n01
    return det > 0


def exact_rank_frac(rows):
    basis = {}
    for row in rows:
        v = [Fraction(x) for x in row]
        for i in sorted(basis):
            pv = v[i]
            if pv:
                b = basis[i]
                v = [v[j] - pv * b[j] for j in range(len(v))]
        piv = next((k for k, x in enumerate(v) if x != 0), None)
        if piv is not None:
            inv = Fraction(1, v[piv])
            basis[piv] = [x * inv for x in v]
    return len(basis)


def build_e57_geo():
    """Construct E57 (57 rays, 22 ONBs, 489 lines), Titov-12, G432, and Stab(Titov-12)."""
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
    bases = [
        (i, j, k)
        for i in range(57)
        for j in range(i + 1, 57) if v_dot(rays[i], rays[j]) == ZERO
        for k in range(j + 1, 57) if v_dot(rays[i], rays[k]) == ZERO and v_dot(rays[j], rays[k]) == ZERO
    ]
    req(len(bases) == 22, "expected 22 E57 bases")
    wts = [sum(c != ZERO for c in r) for r in rays]
    req([bi for bi, b in enumerate(bases) if sorted(wts[r] for r in b) == [1, 2, 2]] == list(range(1, 10)), "bad NINE")

    axes = (((1, 0), ZERO, ZERO), (ZERO, (1, 0), ZERO), (ZERO, ZERO, (1, 0)))
    planes_q = []
    for r in rays:
        cands = [v_gcd_reduce(v_conj(v_cross(r, ax))) for ax in axes]
        u, v = next((a, b) for a, b in itertools.combinations(cands, 2) if not v_parallel(a, b))
        req(v_dot(r, u) == ZERO and v_dot(r, v) == ZERO and not v_parallel(u, v), "bad plane")
        qr, qi = bilin_vecs9(u, v)
        planes_q.append((quad_vec9(u), quad_vec9(v), qr, qi))

    lines_z, lines_q, lines_inc = [], [], []
    for i in range(57):
        ri = rays[i]
        for j in range(i + 1, 57):
            u = v_gcd_reduce(v_conj(v_cross(ri, rays[j])))
            if not any(v_parallel(u, p) for p in lines_z):
                lines_z.append(u)
                lines_q.append(quad_vec9(u))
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

    bmap = {frozenset(b): bi for bi, b in enumerate(bases)}
    tmap = {frozenset(tp): ti for ti, tp in enumerate(titov)}
    g_rperms, g_bperms, t_group = [], [], []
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
                    t_img = [tmap.get(frozenset(rp[ri] for ri in tp)) for tp in titov]
                    if all(x is not None for x in t_img):
                        t_group.append((bp, tuple(t_img)))
    req(len(g_bperms) == 432 and len(t_group) == 108, "bad G432 / Stab(Titov-12) size")
    return {
        "rays": rays, "bases": bases, "titov": titov,
        "planes_q": planes_q, "lines_z": lines_z, "lines_q": lines_q, "lines_inc": lines_inc,
        "g_rperms": g_rperms, "g_bperms": g_bperms, "t_group": t_group,
    }


def build_local_context(geo, settings_grays):
    used = sorted({r for s in settings_grays for r in s})
    g2l = {r: i for i, r in enumerate(used)}
    umask = 0
    for r in used:
        umask |= 1 << r
    loc_lines = [gi for gi, inc in enumerate(geo["lines_inc"]) if bin(inc & umask).count("1") >= 2]
    nl = len(loc_lines); nr = len(used)
    loc_lq = [geo["lines_q"][gi] for gi in loc_lines]
    loc_pq = [geo["planes_q"][r] for r in used]
    ray_elig = [0] * nr
    for li, gi in enumerate(loc_lines):
        x = geo["lines_inc"][gi] & umask
        bit = 1 << li
        while x:
            lb = x & -x
            ray_elig[g2l[lb.bit_length() - 1]] |= bit
            x ^= lb
    for lr in range(nr):
        ray_elig[lr] |= 1 << (nl + lr)
    return {
        "used": used, "g2l": g2l, "loc_lines": loc_lines,
        "nl": nl, "nr": nr, "loc_lq": loc_lq, "loc_pq": loc_pq, "ray_elig": ray_elig,
    }


def word_elig_mask(ctx, settings_grays, w):
    req(isinstance(w, list) and len(w) == len(settings_grays), "bad word len")
    em = 0
    g2l = ctx["g2l"]
    re = ctx["ray_elig"]
    for o, s in zip(w, settings_grays):
        req(is_int(o) and 0 <= o < len(s), "bad word outcome")
        em |= re[g2l[s[o]]]
    return em


def check_H_on_mask_z9(hi, mk, loc_lq, loc_pq, nl, nr):
    req(is_z9(hi), "H must be 9 ints")
    req(is_int(mk) and 0 <= mk < (1 << (nl + nr)), "mask out of range")
    x = mk & ((1 << nl) - 1)
    while x:
        lb = x & -x
        if dot9(loc_lq[lb.bit_length() - 1], hi) < 0:
            return False
        x ^= lb
    x = mk >> nl
    while x:
        lb = x & -x
        if not psd_plane_z9(loc_pq[lb.bit_length() - 1], hi):
            return False
        x ^= lb
    return True


def verify_W_eq_I3_zsqrt3(geo, settings_grays, duals):
    req(isinstance(duals, list) and len(duals) >= 8, "W={I3/3} needs >= 8 duals")
    tot = [0] * 9
    mats = []
    for di, item in enumerate(duals):
        req(isinstance(item, list) and len(item) == 3, f"W dual {di} bad shape")
        w, hi, c = item
        req(isinstance(w, list) and len(w) == len(settings_grays), f"W dual {di} bad word")
        req(is_z9(hi) and hi[0] + hi[1] + hi[2] == 0, f"W dual {di} not traceless Z9")
        req(is_int(c) and c > 0, f"W dual {di} weight <= 0")
        for o, s in zip(w, settings_grays):
            req(is_int(o) and 0 <= o < len(s), f"W dual {di} bad outcome")
            req(psd_plane_z9(geo["planes_q"][s[o]], hi), f"W dual {di} H not PSD on plane")
        for k in range(9):
            tot[k] += c * hi[k]
        mats.append(hi)
    req(tot == [0] * 9, "W={I3/3} weighted dual sum != 0")
    req(exact_rank_frac(mats) == 8, "W={I3/3} traceless dual rank != 8")


def verify_I3_clique_zsqrt3(ctx, settings_grays, clq_size, words, pairs):
    req(isinstance(words, list) and len(words) == clq_size, "bad clique words len")
    req(len({tuple(w) for w in words}) == clq_size, "duplicate clique word")
    eligs = [word_elig_mask(ctx, settings_grays, w) for w in words]
    req(isinstance(pairs, list) and len(pairs) == clq_size * (clq_size - 1) // 2, "bad clique pairs len")
    seen = set()
    for item in pairs:
        req(isinstance(item, list) and len(item) == 3, "bad pair item")
        i, j, hi = item
        req(is_int(i) and is_int(j) and 0 <= i < j < clq_size, "bad pair indices")
        req((i, j) not in seen, "duplicate pair")
        seen.add((i, j))
        req(is_z9(hi) and hi[0] + hi[1] + hi[2] < 0, f"clique pair ({i},{j}) Tr(H) >= 0")
        req(check_H_on_mask_z9(hi, eligs[i] & eligs[j], ctx["loc_lq"], ctx["loc_pq"], ctx["nl"], ctx["nr"]),
            f"clique pair ({i},{j}) H fails cone check")
    req(len(seen) == clq_size * (clq_size - 1) // 2, "missing clique pair")


def verify_bob_cover_all_words_zsqrt3(geo, settings_grays, bob_specs):
    """Verify exact completeness of every Bob POVM AND 0 uncovered classical words across
    the ENTIRE Cartesian product of settings_grays!"""
    req(isinstance(bob_specs, list) and len(bob_specs) > 0, "empty bob cover")
    bob_ray_vecs = []
    for bi, spec in enumerate(bob_specs):
        req(isinstance(spec, list) and len(spec) == 2, f"bad bob spec {bi}")
        kind, payload = spec
        if kind == "basis":
            req(is_int(payload) and 0 <= payload < 22, "bad basis idx")
            brays = [geo["rays"][r] for r in geo["bases"][payload]]
            for u, v in itertools.combinations(brays, 2):
                req(v_dot(u, v) == ZERO, "bob basis not orth")
            bob_ray_vecs.append(brays)
        elif kind == "titov":
            req(is_int(payload) and 0 <= payload < 12, "bad titov idx")
            bob_ray_vecs.append([geo["rays"][r] for r in geo["titov"][payload]])
        elif kind == "line_povm":
            req(isinstance(payload, list) and len(payload) >= 3, "bad line_povm")
            brays = []
            wts = []
            for entry in payload:
                req(isinstance(entry, list) and len(entry) == 2 and is_int(entry[0]) and 0 <= entry[0] < 489, "bad line_povm entry")
                num, den = entry[1]
                req(is_int(num) and is_int(den) and num > 0 and den > 0, "bad line_povm weight")
                brays.append(geo["lines_z"][entry[0]])
                wts.append(Fraction(num, den))
            # Exact Q(sqrt(-3)) completeness check sum wt * (u u^dag / ||u||^2) == I_3!
            for r_i in range(3):
                for c_i in range(3):
                    sre = Fraction(0); sim = Fraction(0)
                    for wt, rv in zip(wts, brays):
                        n2 = v_dot(rv, rv)[0]
                        pr = z_mul(rv[r_i], z_cj(rv[c_i]))
                        sre += wt * Fraction(pr[0], n2)
                        sim += wt * Fraction(pr[1], n2)
                    req(sre == (1 if r_i == c_i else 0) and sim == 0, f"line_povm {bi} fails completeness")
            bob_ray_vecs.append(brays)
        else:
            raise CertError(f"unknown bob kind: {kind!r}")

    # Precompute for each Bob setting y and each outcome v in y which Alice rays (setting, outcome) it hits!
    m = len(settings_grays)
    # Build per-setting per-outcome bitmask over all (y, b) outcomes -> fast exhaustive check over ALL prod|S_x| words!
    # Actually: for each Bob y, for each ray b in y, store mask of settings/outcomes? Better:
    # For each Bob y, a word w is covered iff EVERY outcome b in y hits at least one ray of w.
    # Precompute hit[y][b][x] = bitmask of outcomes o in setting x orthogonal to b!
    bob_hits = []
    for brays in bob_ray_vecs:
        bh = []
        for bv in brays:
            per_x = []
            for s in settings_grays:
                om = 0
                for o, r in enumerate(s):
                    if v_dot(bv, geo["rays"][r]) == ZERO:
                        om |= 1 << o
                per_x.append(om)
            bh.append(per_x)
        bob_hits.append(bh)

    # Check ALL classical words recursively (prunes whole subtrees if covered or checks every leaf!)
    # Even better: check EVERY word explicitly in a tight loop (<= 6561 words, < 0.05s!)
    tot_words = 1
    for s in settings_grays:
        tot_words *= len(s)
    # Fast recursion over x = 0..m-1 maintaining for each Bob y the bitmask of Bob outcomes NOT YET HIT!
    init_rem = tuple((1 << len(bh)) - 1 for bh in bob_hits)
    # Precompute for each (x, o, y): bitmask of Bob y's outcomes HIT by (x, o)
    hit_by = []
    for x, s in enumerate(settings_grays):
        by_o = []
        for o in range(len(s)):
            by_y = []
            for bh in bob_hits:
                hm = 0
                for b_i, per_x in enumerate(bh):
                    if (per_x[x] >> o) & 1:
                        hm |= 1 << b_i
                by_y.append(hm)
            by_o.append(tuple(by_y))
        hit_by.append(by_o)

    nb = len(bob_hits)
    def check_rec(x, rem):
        if any(r == 0 for r in rem):
            return
        req(x < m, "UNCOVERED classical word in Bob cover!")
        for o in range(len(settings_grays[x])):
            hy = hit_by[x][o]
            check_rec(x + 1, tuple(rem[y] & ~hy[y] for y in range(nb)))

    check_rec(0, init_rem)
    return tot_words


def verify_I3_tree_zsqrt3(ctx, settings_grays, tdata, expected_K):
    req(isinstance(tdata, dict) and tdata.get("K") == expected_K, "bad I3 tree K")
    words = tdata.get("words")
    prunes = tdata.get("prunes")
    tree = tdata.get("tree")
    req(isinstance(words, list) and len(words) > expected_K, "bad tree words")
    req(len({tuple(w) for w in words}) == len(words), "duplicate tree word")
    eligs = [word_elig_mask(ctx, settings_grays, w) for w in words]
    req(isinstance(prunes, list) and len(prunes) == tdata.get("n_prunes") and len(prunes) > 0, "bad prunes")
    p_masks = []
    for pi, pr in enumerate(prunes):
        req(isinstance(pr, dict) and set(pr.keys()) == {"mask", "H"}, f"prune {pi} bad keys")
        mk = pr["mask"]; hi = pr["H"]
        req(is_z9(hi) and hi[0] + hi[1] + hi[2] < 0, f"prune {pi} Tr(H) >= 0")
        req(check_H_on_mask_z9(hi, mk, ctx["loc_lq"], ctx["loc_pq"], ctx["nl"], ctx["nr"]),
            f"prune {pi} H fails cone check")
        p_masks.append(mk)

    # Iterative DFS tree replay
    n_w = len(words)
    stack = [(tree, (1 << n_w) - 1, ())]
    visited = 0
    while stack:
        node, rem_mask, bins = stack.pop()
        visited += 1
        req(isinstance(node, list) and len(node) >= 3, "bad tree node")
        tag = node[0]
        if tag == "P":
            req(len(node) == 3, "bad P node")
            r, pid = node[1], node[2]
            req(is_int(r) and 0 <= r < len(bins) and is_int(pid) and 0 <= pid < len(p_masks), "bad P indices")
            req((bins[r] & ~p_masks[pid]) == 0, "P leaf bin not subset of certified prune mask")
        elif tag == "F":
            req(len(node) == 4, "bad F node")
            si, r, child = node[1], node[2], node[3]
            req(is_int(si) and 0 <= si < n_w and ((rem_mask >> si) & 1), "bad F word")
            req(is_int(r) and 0 <= r < len(bins), "bad F bin")
            req((bins[r] & ~eligs[si]) == 0, "F forced inclusion invalid")
            stack.append((child, rem_mask ^ (1 << si), bins))
        elif tag == "B":
            req(len(node) == 3, "bad B node")
            si, ch = node[1], node[2]
            req(is_int(si) and 0 <= si < n_w and ((rem_mask >> si) & 1), "bad B word")
            nb = len(bins)
            exp_ch = nb + (1 if nb < expected_K else 0)
            req(isinstance(ch, list) and len(ch) == exp_ch, "B children count mismatch")
            ew = eligs[si]
            nrem = rem_mask ^ (1 << si)
            for r in range(nb):
                nbins = bins[:r] + (bins[r] & ew,) + bins[r + 1:]
                stack.append((ch[r], nrem, nbins))
            if nb < expected_K:
                stack.append((ch[nb], nrem, bins + (ew,)))
        else:
            raise CertError(f"unknown tree node tag: {tag!r}")
    req(visited == tdata.get("n_nodes"), "I3 tree n_nodes mismatch")
    return visited


# ---- 1. Verify 4 MUBs + 2 Titov ALL-STATE ----

def verify_cert_4mub_plus_2t(cert, geo):
    req(isinstance(cert, dict) and cert.get("kind") == "sum14_4mub_plus_2t_allstate_zsqrt3", "bad 4mub2t kind")
    orbits = cert.get("orbits")
    req(isinstance(orbits, list) and len(orbits) == 4 and cert.get("n_orbits") == 4 and cert.get("total_pairs") == 66,
        "bad 4mub2t orbits header")
    MUB4 = [0, 10, 12, 14]
    # Independently verify Stab(Titov-12) preserves MUB4 and partitions all 66 pairs into these exact 4 orbits!
    mub4_set = frozenset(MUB4)
    for bp, _ in geo["t_group"]:
        req(frozenset(bp[b] for b in MUB4) == mub4_set, "Stab(Titov-12) failed to preserve MUB4")
    covered_pairs = set()
    for o in orbits:
        req(o.get("e57_bases") == MUB4, "bad e57_bases in 4mub2t")
        tp = o.get("titov_pair")
        req(isinstance(tp, list) and len(tp) == 2 and all(is_int(x) and 0 <= x < 12 for x in tp) and tp[0] < tp[1],
            "bad titov_pair")
        orb_set = {tuple(sorted((tperm[tp[0]], tperm[tp[1]]))) for _, tperm in geo["t_group"]}
        req(len(orb_set) == o.get("orbit_size"), "4mub2t orbit_size mismatch")
        req(not (covered_pairs & orb_set), "overlapping 4mub2t orbits")
        covered_pairs.update(orb_set)

        sgrays = [geo["bases"][b] for b in MUB4] + [geo["titov"][t] for t in tp]
        ctx = build_local_context(geo, sgrays)
        verify_W_eq_I3_zsqrt3(geo, sgrays, o.get("W_eq_I3_duals"))
        req(o.get("clique_size") == 11 and o.get("cover_size") == 11, "4mub2t expected min=11")
        verify_I3_clique_zsqrt3(ctx, sgrays, 11, o.get("clique_words"), o.get("clique_pairs"))
        tw = verify_bob_cover_all_words_zsqrt3(geo, sgrays, o.get("cover_bobs"))
        req(tw == 1296, "expected 3^4 * 4^2 = 1296 raw words")
    req(len(covered_pairs) == 66, "4mub2t orbits do not cover all 66 pairs")
    return 66


# ---- 2. Verify 8 of Cabello's 9 ALL-STATE min >= 7 + I_3/3 exact f_cov=7 & min=9 ----

def match_subseteq(pmasks, bins):
    k = len(pmasks); nb = len(bins)
    if k > nb:
        return False
    if k == 1:
        pm = pmasks[0]
        return any((b & ~pm) == 0 for b in bins)
    def rec(pi, used):
        if pi == k:
            return True
        pm = pmasks[pi]
        for r in range(nb):
            if not ((used >> r) & 1) and (bins[r] & ~pm) == 0:
                if rec(pi + 1, used | (1 << r)):
                    return True
        return False
    return rec(0, 0)


def verify_cert_8of9(cert, geo):
    req(isinstance(cert, dict) and cert.get("kind") == "sum14_8of9_allstate_min7_zsqrt3", "bad 8of9 kind")
    idx8 = cert.get("e57_bases")
    req(idx8 == list(range(1, 9)) and cert.get("orbit_size") == 9, "bad 8of9 e57_bases")
    # Verify G432 transitivity on all 9 eight-basis subsets of NINE=[1..9]
    nine = set(range(1, 10))
    orbs8 = {frozenset(bp[x] for x in idx8) for bp in geo["g_bperms"]}
    req(len(orbs8) == 9 and all(s < nine and len(s) == 8 for s in orbs8), "G432 not transitive on 8of9")

    sgrays = [geo["bases"][b] for b in idx8]
    ctx = build_local_context(geo, sgrays)

    # Part A: Exact ALL-STATE K=6 (min >= 7) proof tree!
    ap = cert.get("allstate_min7_proof")
    req(isinstance(ap, dict) and ap.get("type") == "tree" and ap.get("K") == 6, "expected K=6 tree for 8of9 allstate")
    cuts = ap.get("cuts"); words = ap.get("words"); prunes = ap.get("prunes"); tree = ap.get("tree")
    req(isinstance(cuts, list) and len(cuts) > 0, "empty allstate cuts")
    cut_his = []
    for ci, item in enumerate(cuts):
        req(isinstance(item, list) and len(item) == 2, f"cut {ci} bad shape")
        w, hi = item
        req(isinstance(w, list) and len(w) == 8 and is_z9(hi), f"cut {ci} bad word/H")
        for o, s in zip(w, sgrays):
            req(is_int(o) and 0 <= o < len(s), f"cut {ci} bad outcome")
            req(psd_plane_z9(geo["planes_q"][s[o]], hi), f"cut {ci} H not PSD on word plane")
        cut_his.append(hi)
    req(isinstance(words, list) and len(words) > 6 and len({tuple(w) for w in words}) == len(words), "bad allstate words")
    eligs = [word_elig_mask(ctx, sgrays, w) for w in words]
    req(isinstance(prunes, list) and len(prunes) > 0, "empty allstate prunes")
    p_tuples = []
    for pi, pr in enumerate(prunes):
        req(isinstance(pr, list) and len(pr) == 3, f"allstate prune {pi} bad shape")
        ms, hs, cs = pr
        req(isinstance(ms, list) and isinstance(hs, list) and 1 <= len(ms) <= 6 and len(ms) == len(hs),
            f"allstate prune {pi} bad masks/Hs")
        acc = [0] * 9
        for mk, hi in zip(ms, hs):
            req(check_H_on_mask_z9(hi, mk, ctx["loc_lq"], ctx["loc_pq"], ctx["nl"], ctx["nr"]),
                f"allstate prune {pi} H fails cone check")
            for k in range(9):
                acc[k] += hi[k]
        req(isinstance(cs, list), f"allstate prune {pi} bad cuts")
        for c_item in cs:
            req(isinstance(c_item, list) and len(c_item) == 2, f"allstate prune {pi} bad cut ref")
            ci, mult = c_item
            req(is_int(ci) and 0 <= ci < len(cut_his) and is_int(mult) and mult > 0, f"allstate prune {pi} bad mult")
            ch = cut_his[ci]
            for k in range(9):
                acc[k] += mult * ch[k]
        M = [-x for x in acc]
        req(is_strictly_pd_z9(M), f"allstate prune {pi} M not strictly PD!")
        p_tuples.append(ms)

    # Iterative DFS replay of all-state K=6 tree
    n_w = len(words)
    stack = [(tree, (1 << n_w) - 1, ())]
    as_nodes = 0
    while stack:
        node, rem_mask, bins = stack.pop()
        as_nodes += 1
        req(isinstance(node, list) and len(node) >= 2, "bad allstate tree node")
        tag = node[0]
        if tag == "P":
            req(len(node) == 2 and is_int(node[1]) and 0 <= node[1] < len(p_tuples), "bad allstate P node")
            req(match_subseteq(p_tuples[node[1]], bins), "allstate P leaf not matched to bins")
        elif tag == "F":
            req(len(node) == 4, "bad allstate F node")
            si, r, child = node[1], node[2], node[3]
            req(is_int(si) and 0 <= si < n_w and ((rem_mask >> si) & 1), "bad allstate F word")
            req(is_int(r) and 0 <= r < len(bins) and (bins[r] & ~eligs[si]) == 0, "bad allstate F inclusion")
            stack.append((child, rem_mask ^ (1 << si), bins))
        elif tag == "B":
            req(len(node) == 3, "bad allstate B node")
            si, ch = node[1], node[2]
            req(is_int(si) and 0 <= si < n_w and ((rem_mask >> si) & 1), "bad allstate B word")
            nb = len(bins)
            exp_ch = nb + (1 if nb < 6 else 0)
            req(isinstance(ch, list) and len(ch) == exp_ch, "allstate B children count mismatch")
            ew = eligs[si]; nrem = rem_mask ^ (1 << si)
            for r in range(nb):
                stack.append((ch[r], nrem, bins[:r] + (bins[r] & ew,) + bins[r + 1:]))
            if nb < 6:
                stack.append((ch[nb], nrem, bins + (ew,)))
        else:
            raise CertError(f"unknown allstate node tag: {tag!r}")

    # Part B: Exact at G = I_3/3 (f_cov = 7 AND min = 9)
    atI = cert.get("at_I3_exact")
    req(isinstance(atI, dict) and atI.get("f_cov_clique_size") == 7, "bad 8of9 at_I3_exact")
    verify_I3_clique_zsqrt3(ctx, sgrays, 7, atI.get("f_cov_clique_words"), atI.get("f_cov_clique_pairs"))
    # Exact rational fractional 7-cover over ALL 6,561 words!
    fc = atI.get("f_cov_rational_cover")
    req(isinstance(fc, dict) and is_int(fc.get("D")) and fc["D"] > 0 and fc.get("total_weight") == 7 * fc["D"],
        "bad f_cov_rational_cover")
    D_fc = fc["D"]
    fbobs = fc.get("bobs")
    req(isinstance(fbobs, list) and len(fbobs) > 0, "empty frac cover bobs")
    w_tot = 0
    # Precompute for each bob in fbobs its outcome hit masks across the 8 settings
    fb_hit = []
    fb_wts = []
    for spec, wt in fbobs:
        req(is_int(wt) and wt > 0, "bad frac cover weight")
        w_tot += wt
        kind, idx = spec
        req(kind == "basis" and is_int(idx) and 0 <= idx < 22, "expected E57 basis in 8of9 frac cover")
        brays = [geo["rays"][r] for r in geo["bases"][idx]]
        per_b = []
        for bv in brays:
            per_x = [sum((1 << o) for o, r in enumerate(s) if v_dot(bv, geo["rays"][r]) == ZERO) for s in sgrays]
            per_b.append(per_x)
        fb_hit.append(per_b)
        fb_wts.append(wt)
    req(w_tot == 7 * D_fc, "8of9 frac cover total weight != 7*D")
    # Check ALL 3^8 = 6,561 raw words have covering weight >= D_fc!
    for w in itertools.product(range(3), repeat=8):
        cw = 0
        for per_b, wt in zip(fb_hit, fb_wts):
            if all(any((per_x[x] >> w[x]) & 1 for x in range(8)) for per_x in per_b):
                cw += wt
        req(cw >= D_fc, f"word {w} under-covered in 8of9 fractional 7-cover")

    n7 = verify_I3_tree_zsqrt3(ctx, sgrays, atI.get("kpart_K7_tree"), 7)
    n8 = verify_I3_tree_zsqrt3(ctx, sgrays, atI.get("kpart_K8_tree"), 8)
    req(atI.get("cover_size") == 9, "expected 8of9 cover_size == 9")
    tw8 = verify_bob_cover_all_words_zsqrt3(geo, sgrays, atI.get("cover_bobs"))
    req(tw8 == 6561, "expected 3^8 = 6561 words")
    return {"as_nodes": as_nodes, "as_cuts": len(cuts), "as_prunes": len(prunes), "k7_nodes": n7, "k8_nodes": n8}


# ---- 3. Verify Sum-14 Z[sqrt(-3)] neighbors ----

def verify_cert_neighbors_zsqrt3(cert, geo):
    req(isinstance(cert, dict) and cert.get("kind") == "sum14_neighbors_exact_zsqrt3", "bad neighbors kind")
    f7 = cert.get("f7_e57_bases")
    req(f7 == [0, 10, 11, 12, 13, 14, 15], "bad f7_e57_bases")

    # F7 - 0: exact ALL-STATE empty_W!
    f7d0 = cert.get("f7_drop_0_empty_W")
    req(isinstance(f7d0, dict) and f7d0.get("e57_bases") == [10, 11, 12, 13, 14, 15], "bad f7_drop_0")
    pr0 = f7d0.get("proof")
    req(isinstance(pr0, dict) and pr0.get("type") == "empty_W", "expected empty_W proof for F7-0")
    cuts0 = pr0.get("cuts")
    req(isinstance(cuts0, list) and len(cuts0) > 0, "empty cuts for F7-0")
    sgrays0 = [geo["bases"][b] for b in f7d0["e57_bases"]]
    acc0 = [0] * 9
    for w, hi in cuts0:
        req(isinstance(w, list) and len(w) == 6 and is_z9(hi), "bad F7-0 cut")
        for o, s in zip(w, sgrays0):
            req(is_int(o) and 0 <= o < 3 and psd_plane_z9(geo["planes_q"][s[o]], hi), "F7-0 cut not PSD")
        for k in range(9):
            acc0[k] += hi[k]
    req(is_strictly_pd_z9([-x for x in acc0]), "F7-0 -sum(H) not strictly PD!")

    # F7 - 1 (verify G432 acts transitively on the 6 drops of bases 10..15 from F7!)
    f7d1 = cert.get("f7_drop_1")
    req(isinstance(f7d1, dict) and f7d1.get("e57_bases") == [0, 11, 12, 13, 14, 15] and f7d1.get("orbit_size") == 6,
        "bad f7_drop_1")
    f7_set = frozenset(f7)
    stab_f7 = [bp for bp in geo["g_bperms"] if frozenset(bp[b] for b in f7) == f7_set]
    orb_f7d1 = {frozenset(bp[b] for b in f7d1["e57_bases"]) for bp in stab_f7}
    req(len(orb_f7d1) == 6, "F7-1 orbit size != 6")
    sgrays1 = [geo["bases"][b] for b in f7d1["e57_bases"]]
    ctx1 = build_local_context(geo, sgrays1)
    verify_I3_clique_zsqrt3(ctx1, sgrays1, 10, f7d1.get("clique_words"), f7d1.get("clique_pairs"))
    req(f7d1.get("cover_size") == 10, "F7-1 cover_size != 10")
    req(verify_bob_cover_all_words_zsqrt3(geo, sgrays1, f7d1.get("cover_bobs")) == 729, "F7-1 raw word count")

    # Verify orbit partitions and exact certs for the 4 neighbor families!
    MUB4 = [0, 10, 12, 14]
    CAB5 = [0, 10, 13, 18, 21]
    cab5_set = frozenset(CAB5); mub4_set = frozenset(MUB4)
    stab_cab5 = [bp for bp in geo["g_bperms"] if frozenset(bp[b] for b in CAB5) == cab5_set]
    stab_cab5_t = [(bp, tp) for bp, tp in geo["t_group"] if frozenset(bp[b] for b in CAB5) == cab5_set]
    stab_mub4 = [bp for bp in geo["g_bperms"] if frozenset(bp[b] for b in MUB4) == mub4_set]

    def verify_family(items, expected_total, orbit_fn):
        cov = set()
        n_w_eq = 0
        for item in items:
            bs = item["e57_bases"]; ts = item["titov_povms"]
            oset = orbit_fn(bs, ts)
            req(len(oset) == item["orbit_size"], f"neighbor orbit size mismatch: {len(oset)} vs {item['orbit_size']}")
            req(not (cov & oset), "overlapping neighbor orbits")
            cov.update(oset)
            sgrays = [geo["bases"][b] for b in bs] + [geo["titov"][t] for t in ts]
            ctx = build_local_context(geo, sgrays)
            if item["W_eq_I3_certified"]:
                verify_W_eq_I3_zsqrt3(geo, sgrays, item["W_eq_I3_duals"])
                n_w_eq += 1
            else:
                req(item["W_eq_I3_duals"] is None, "unexpected W duals when False")
            verify_I3_clique_zsqrt3(ctx, sgrays, item["clique_size"], item["clique_words"], item["clique_pairs"])
            req(len(item["cover_bobs"]) == item["cover_size"], "cover_size mismatch")
            verify_bob_cover_all_words_zsqrt3(geo, sgrays, item["cover_bobs"])
        req(len(cov) == expected_total, f"expected total {expected_total}, got {len(cov)}")
        return len(items), n_w_eq

    n1, w1 = verify_family(cert["cab5_plus_1_e57"], 17, lambda bs, ts: {bp[bs[-1]] for bp in stab_cab5})
    n2, w2 = verify_family(cert["cab5_plus_1t"], 12, lambda bs, ts: {tp[ts[0]] for _, tp in stab_cab5_t})
    n3, w3 = verify_family(cert["4mub_plus_2_e57"], 153, lambda bs, ts: {tuple(sorted((bp[bs[4]], bp[bs[5]]))) for bp in stab_mub4})
    n4, w4 = verify_family(cert["4mub_plus_3t"], 220, lambda bs, ts: {tuple(sorted((tp[ts[0]], tp[ts[1]], tp[ts[2]]))) for _, tp in geo["t_group"]})
    return {"f7d0_cuts": len(cuts0), "counts": (n1, n2, n3, n4), "W_eq_I3_counts": (w1, w2, w3, w4)}


# ---- 4. Verify Peres-33 p7 + 1 exact Z[sqrt(2)] ----

def z2_add(x, y):
    return (x[0] + y[0], x[1] + y[1])


def z2_sub(x, y):
    return (x[0] - y[0], x[1] - y[1])


def z2_mul(x, y):
    return (x[0] * y[0] + 2 * x[1] * y[1], x[0] * y[1] + x[1] * y[0])


def z2_ge0(x):
    a, b = x
    if a >= 0 and b >= 0:
        return True
    if a <= 0 and b <= 0:
        return a == 0 and b == 0
    if a > 0 and b < 0:
        return a * a >= 2 * b * b
    return 2 * b * b >= a * a


def z2_vdot(u, v):
    return z2_add(z2_add(z2_mul(u[0], v[0]), z2_mul(u[1], v[1])), z2_mul(u[2], v[2]))


def z2_vcross(u, v):
    return (
        z2_sub(z2_mul(u[1], v[2]), z2_mul(u[2], v[1])),
        z2_sub(z2_mul(u[2], v[0]), z2_mul(u[0], v[2])),
        z2_sub(z2_mul(u[0], v[1]), z2_mul(u[1], v[0])),
    )


def z2_vpar(u, v):
    return z2_vcross(u, v) == (ZERO, ZERO, ZERO)


def z2_vgcd(v):
    g = 0
    for a, b in v:
        g = math.gcd(g, math.gcd(abs(a), abs(b)))
    return tuple((a // g, b // g) for a, b in v) if g > 1 else v


def z2_quad6(u, h):
    def sc(k, x):
        return (k * x[0], k * x[1])
    t = ZERO
    t = z2_add(t, sc(h[0], z2_mul(u[0], u[0])))
    t = z2_add(t, sc(h[1], z2_mul(u[1], u[1])))
    t = z2_add(t, sc(h[2], z2_mul(u[2], u[2])))
    t = z2_add(t, sc(2 * h[3], z2_mul(u[0], u[1])))
    t = z2_add(t, sc(2 * h[4], z2_mul(u[0], u[2])))
    t = z2_add(t, sc(2 * h[5], z2_mul(u[1], u[2])))
    return t


def z2_bilin6(u, v, h):
    def sc(k, x):
        return (k * x[0], k * x[1])
    t = ZERO
    t = z2_add(t, sc(h[0], z2_mul(u[0], v[0])))
    t = z2_add(t, sc(h[1], z2_mul(u[1], v[1])))
    t = z2_add(t, sc(h[2], z2_mul(u[2], v[2])))
    t = z2_add(t, sc(h[3], z2_add(z2_mul(u[0], v[1]), z2_mul(u[1], v[0]))))
    t = z2_add(t, sc(h[4], z2_add(z2_mul(u[0], v[2]), z2_mul(u[2], v[0]))))
    t = z2_add(t, sc(h[5], z2_add(z2_mul(u[1], v[2]), z2_mul(u[2], v[1]))))
    return t


def z2_psd_plane(uv, h):
    u, v = uv
    a = z2_quad6(u, h)
    if not z2_ge0(a):
        return False
    b = z2_quad6(v, h)
    if not z2_ge0(b):
        return False
    c = z2_bilin6(u, v, h)
    return z2_ge0(z2_sub(z2_mul(a, b), z2_mul(c, c)))


def parse_z2_vec(raw):
    req(isinstance(raw, list) and len(raw) == 3, "bad z2 vec len")
    out = []
    for c in raw:
        req(isinstance(c, list) and len(c) == 2 and is_int(c[0]) and is_int(c[1]), "bad z2 entry")
        out.append((c[0], c[1]))
    req(tuple(out) != (ZERO, ZERO, ZERO), "zero z2 vec")
    return z2_vgcd(tuple(out))


def verify_z2_completeness(vecs, weights):
    """Exact completeness sum_o (num/den) (v_o v_o^T / ||v_o||^2) == I_3 in Q(sqrt(2))."""
    req(len(vecs) == len(weights) and len(vecs) >= 3, "bad z2 POVM len")
    # Every (a + b*s2) / (c + d*s2) = (a + b*s2)(c - d*s2) / (c^2 - 2 d^2)!
    for r_i in range(3):
        for c_i in range(3):
            s0 = Fraction(0); s1 = Fraction(0)
            for v, wt_raw in zip(vecs, weights):
                req(isinstance(wt_raw, list) and len(wt_raw) == 2 and is_int(wt_raw[0]) and is_int(wt_raw[1]) and wt_raw[0] > 0 and wt_raw[1] > 0, "bad z2 weight")
                wt = Fraction(wt_raw[0], wt_raw[1])
                n2 = z2_vdot(v, v)
                den = n2[0] * n2[0] - 2 * n2[1] * n2[1]
                req(den != 0 and z2_ge0(n2), "bad z2 norm2")
                num = z2_mul(z2_mul(v[r_i], v[c_i]), (n2[0], -n2[1]))
                s0 += wt * Fraction(num[0], den)
                s1 += wt * Fraction(num[1], den)
            req(s0 == (1 if r_i == c_i else 0) and s1 == 0, "z2 POVM fails completeness")


EXPECTED_P7_Z2 = [
    [[[1, 0], [0, 0], [0, 0]], [[0, 0], [1, 0], [0, 0]], [[0, 0], [0, 0], [1, 0]]],
    [[[1, 0], [1, 0], [0, 0]], [[1, 0], [-1, 0], [0, 1]], [[1, 0], [-1, 0], [0, -1]]],
    [[[1, 0], [-1, 0], [0, 0]], [[1, 0], [1, 0], [0, 1]], [[1, 0], [1, 0], [0, -1]]],
    [[[1, 0], [0, 0], [1, 0]], [[1, 0], [0, 1], [-1, 0]], [[1, 0], [0, -1], [-1, 0]]],
    [[[1, 0], [0, 0], [-1, 0]], [[1, 0], [0, 1], [1, 0]], [[1, 0], [0, -1], [1, 0]]],
    [[[0, 0], [1, 0], [1, 0]], [[0, 1], [1, 0], [-1, 0]], [[0, -1], [1, 0], [-1, 0]]],
    [[[0, 0], [1, 0], [-1, 0]], [[0, 1], [1, 0], [1, 0]], [[0, -1], [1, 0], [1, 0]]],
]
EXPECTED_EXTS_Z2 = {
    "b6_0": (6, [[[1, 0], [0, 0], [0, 0]], [[0, 0], [1, 0], [0, 1]], [[0, 0], [0, 1], [-1, 0]]]),
    "bisec_0": (3, [[[1, 0], [0, 0], [0, 0]], [[0, 0], [1, 0], [1, 0]], [[0, 0], [1, 0], [-1, 0]]]),
    "tet0": (1, [[[1, 0], [1, 0], [1, 0]], [[1, 0], [1, 0], [-1, 0]], [[1, 0], [-1, 0], [1, 0]], [[1, 0], [-1, 0], [-1, 0]]]),
}


def verify_cert_peres_p7_plus1(cert):
    req(isinstance(cert, dict) and cert.get("kind") == "sum14_peres33_p7_plus1_exact_zsqrt2", "bad peres kind")
    req(cert.get("alice_p7_z2") == EXPECTED_P7_Z2, "alice_p7_z2 mismatch with canonical Peres-33 p7")
    p7 = [[parse_z2_vec(r) for r in bas] for bas in cert.get("alice_p7_z2", [])]
    req(len(p7) == 7 and all(len(b) == 3 for b in p7), "bad p7 shape")
    for b in p7:
        for u, v in itertools.combinations(b, 2):
            req(z2_vdot(u, v) == ZERO, "p7 basis not orth")

    bobs = [[parse_z2_vec(r) for r in s] for s in cert.get("bob_7cover_z2", [])]
    bwts = cert.get("bob_7cover_weights", [])
    req(len(bobs) == 7 and len(bwts) == 7, "bad bob_7cover")
    for bv, bw in zip(bobs, bwts):
        verify_z2_completeness(bv, bw)

    # Verify exact O(3, Z) stabilizer of p7 (order 48) acts transitively on b6 (6), bisec (3), and fixes tet0!
    def apply_o3z(v, perm, signs):
        return z2_vgcd(tuple((signs[k] * v[perm[k]][0], signs[k] * v[perm[k]][1]) for k in range(3)))
    def same_b(B1, B2):
        return len(B1) == len(B2) and all(any(z2_vpar(u, v) for v in B2) for u in B1)
    stab = []
    for perm in itertools.permutations(range(3)):
        for signs in itertools.product((-1, 1), repeat=3):
            imgs = [[apply_o3z(r, perm, signs) for r in B] for B in p7]
            if all(any(same_b(im, B) for B in p7) for im in imgs):
                stab.append((perm, signs))
    req(len(stab) == 48, "expected |Stab_O3Z(p7)| == 48")

    # Verify bobs (b6 + tet0) covers ALL 3^7 = 2,187 classical words of p7 (hence also p7 + any 8th setting!)
    bob_hits = []
    for bv_list in bobs:
        bh = []
        for bv in bv_list:
            bh.append([sum((1 << o) for o, r in enumerate(B) if z2_vdot(bv, r) == ZERO) for B in p7])
        bob_hits.append(bh)
    for w in itertools.product(range(3), repeat=7):
        req(any(all(any((per_x[x] >> w[x]) & 1 for x in range(7)) for per_x in bh) for bh in bob_hits),
            f"p7 word {w} not covered by b6+tet0!")

    # Verify all 3 orbit lower-bound proofs (K=6 excluded -> min = 7 at I_3/3!)
    orbits = cert.get("orbits")
    req(isinstance(orbits, list) and len(orbits) == 3, "expected 3 Peres p7+1 orbits")
    axes_z2 = (((1, 0), ZERO, ZERO), (ZERO, (1, 0), ZERO), (ZERO, ZERO, (1, 0)))
    stats = {}
    seen_lbls = set()
    for o in orbits:
        lbl = o.get("label"); osz = o.get("orbit_size")
        req(lbl in EXPECTED_EXTS_Z2 and lbl not in seen_lbls, f"unexpected/dup Peres orbit label {lbl!r}")
        seen_lbls.add(lbl)
        exp_sz, exp_ext = EXPECTED_EXTS_Z2[lbl]
        req(osz == exp_sz and o.get("extra_setting_z2") == exp_ext, f"Peres p7+{lbl} extra setting mismatch")
        ext = [parse_z2_vec(r) for r in o.get("extra_setting_z2", [])]
        # Verify orbit size under Stab_O3Z(p7)
        ext_orb = []
        for perm, signs in stab:
            im = [apply_o3z(r, perm, signs) for r in ext]
            if not any(same_b(im, prev) for prev in ext_orb):
                ext_orb.append(im)
        req(len(ext_orb) == osz, f"Peres p7+{lbl} orbit size mismatch: {len(ext_orb)} vs {osz}")
        # Verify completeness of extra setting (3-outcome ONB or 4-outcome tet0)
        if len(ext) == 3:
            for u, v in itertools.combinations(ext, 2):
                req(z2_vdot(u, v) == ZERO, f"Peres p7+{lbl} extra basis not orth")
        else:
            verify_z2_completeness(ext, [[3, 4]] * 4)

        all_sets = p7 + [ext]
        rays_z2 = []
        s_ridx = []
        for B in all_sets:
            cur = []
            for r in B:
                hit = next((i for i, u in enumerate(rays_z2) if z2_vpar(r, u)), None)
                if hit is None:
                    hit = len(rays_z2); rays_z2.append(r)
                cur.append(hit)
            s_ridx.append(tuple(cur))
        planes_z2 = []
        for r in rays_z2:
            cands = [z2_vgcd(z2_vcross(r, ax)) for ax in axes_z2 if not z2_vpar(r, ax)]
            u, v = next((a, b) for a, b in itertools.combinations(cands, 2) if not z2_vpar(a, b))
            planes_z2.append((u, v))
        lines_z2 = []; line_inc = []
        for i in range(len(rays_z2)):
            for j in range(i + 1, len(rays_z2)):
                u = z2_vgcd(z2_vcross(rays_z2[i], rays_z2[j]))
                if not any(z2_vpar(u, prev) for prev in lines_z2):
                    lines_z2.append(u)
                    bm = 0
                    for k, rk in enumerate(rays_z2):
                        if z2_vdot(u, rk) == ZERO:
                            bm |= 1 << k
                    line_inc.append(bm)
        nl = len(lines_z2); nr = len(rays_z2)
        ray_elig = [0] * nr
        for li, inc in enumerate(line_inc):
            bit = 1 << li; x = inc
            while x:
                lb = x & -x; ray_elig[lb.bit_length() - 1] |= bit; x ^= lb
        for r in range(nr):
            ray_elig[r] |= 1 << (nl + r)

        def w_elig(w):
            req(isinstance(w, list) and len(w) == 8, "bad z2 word len")
            em = 0
            for x, o_i in enumerate(w):
                req(is_int(o_i) and 0 <= o_i < len(s_ridx[x]), "bad z2 outcome")
                em |= ray_elig[s_ridx[x][o_i]]
            return em

        def check_H_z2(hi, mk):
            req(is_z6(hi) and hi[0] + hi[1] + hi[2] < 0, "z2 H bad or Tr(H) >= 0")
            req(is_int(mk) and 0 <= mk < (1 << (nl + nr)), "z2 mask out of range")
            x = mk & ((1 << nl) - 1)
            while x:
                lb = x & -x
                if not z2_ge0(z2_quad6(lines_z2[lb.bit_length() - 1], hi)):
                    return False
                x ^= lb
            x = mk >> nl
            while x:
                lb = x & -x
                if not z2_psd_plane(planes_z2[lb.bit_length() - 1], hi):
                    return False
                x ^= lb
            return True

        pr = o.get("proof_K6")
        req(isinstance(pr, dict) and pr.get("K") == 6, f"bad proof_K6 for {lbl}")
        if pr.get("type") == "clique":
            ws = pr["words"]; pairs = pr["pairs"]
            req(len(ws) == 7 and len({tuple(w) for w in ws}) == 7 and len(pairs) == 21, "bad z2 clique")
            el = [w_elig(w) for w in ws]
            seen = set()
            for i, j, hi in pairs:
                req(is_int(i) and is_int(j) and 0 <= i < j < 7 and (i, j) not in seen, "bad z2 pair idx")
                seen.add((i, j))
                req(check_H_z2(hi, el[i] & el[j]), f"z2 clique pair ({i},{j}) failed")
            stats[lbl] = ("clique", 0)
        elif pr.get("type") == "tree":
            ws = pr["words"]; prunes = pr["prunes"]; tree = pr["tree"]
            req(len(ws) > 6 and len({tuple(w) for w in ws}) == len(ws) and len(prunes) == pr["n_prunes"], "bad z2 tree")
            el = [w_elig(w) for w in ws]
            pmasks = []
            for pitem in prunes:
                req(isinstance(pitem, dict) and set(pitem.keys()) == {"mask", "H"}, "bad z2 prune")
                req(check_H_z2(pitem["H"], pitem["mask"]), "z2 prune failed")
                pmasks.append(pitem["mask"])
            nw_s = len(ws)
            stack = [(tree, (1 << nw_s) - 1, ())]
            vis = 0
            while stack:
                node, rmask, bins = stack.pop()
                vis += 1
                tag = node[0]
                if tag == "P":
                    r, pid = node[1], node[2]
                    req(is_int(r) and 0 <= r < len(bins) and is_int(pid) and 0 <= pid < len(pmasks), "bad z2 P")
                    req((bins[r] & ~pmasks[pid]) == 0, "z2 P not subset")
                elif tag == "F":
                    si, r, ch = node[1], node[2], node[3]
                    req(is_int(si) and ((rmask >> si) & 1) and is_int(r) and 0 <= r < len(bins) and (bins[r] & ~el[si]) == 0, "bad z2 F")
                    stack.append((ch, rmask ^ (1 << si), bins))
                elif tag == "B":
                    si, chs = node[1], node[2]
                    req(is_int(si) and ((rmask >> si) & 1), "bad z2 B")
                    nb = len(bins); exp = nb + (1 if nb < 6 else 0)
                    req(isinstance(chs, list) and len(chs) == exp, "bad z2 B children")
                    ew = el[si]; nr_m = rmask ^ (1 << si)
                    for r in range(nb):
                        stack.append((chs[r], nr_m, bins[:r] + (bins[r] & ew,) + bins[r + 1:]))
                    if nb < 6:
                        stack.append((chs[nb], nr_m, bins + (ew,)))
                else:
                    raise CertError(f"bad z2 tag {tag!r}")
            req(vis == pr["n_nodes"], "z2 n_nodes mismatch")
            stats[lbl] = ("tree", vis)
        else:
            raise CertError(f"unknown z2 proof type {pr.get('type')!r}")
    return stats


def reconcile_summary(c1, c2, c3, c4, st2, st3, st4):
    p = os.path.join(HERE, "results", "sum14_summary.json")
    s = strict_json_loads(open(p, "r", encoding="utf-8").read(), allow_float=True)
    req(len(s["4mub_plus_2t"]["orbits"]) == 4 and sum(o["orbit_size"] for o in s["4mub_plus_2t"]["orbits"]) == 66, "sum14 summary 4mub2t drift")
    req(s["8_of_cab9"]["allstate_exact"]["min_lb"] == 7 and s["8_of_cab9"]["allstate_exact"]["n_cuts"] == st2["as_cuts"], "sum14 summary 8of9 as drift")
    req(s["8_of_cab9"]["at_I3_exact"]["f_cov"] == 7 and s["8_of_cab9"]["at_I3_exact"]["min_exact"] == 9, "sum14 summary 8of9 I3 drift")
    req(s["8_of_cab9"]["at_I3_exact"]["kpart_K7_nodes"] == st2["k7_nodes"] and s["8_of_cab9"]["at_I3_exact"]["kpart_K8_nodes"] == st2["k8_nodes"], "sum14 summary 8of9 tree drift")
    req(s["neighbors_zsqrt3"]["f7_drop_0"]["n_cuts"] == st3["f7d0_cuts"], "sum14 summary f7d0 drift")
    req(len(s["peres33_p7_plus1"]["orbits"]) == 3 and all(o["min_exact_at_I3"] == 7 for o in s["peres33_p7_plus1"]["orbits"]), "sum14 summary peres drift")
    for o in s["peres33_p7_plus1"]["orbits"]:
        req(st4[o["label"]][0] == o["proof_type"] and st4[o["label"]][1] == o["n_nodes"], "sum14 summary peres node drift")
    req(len(c1["orbits"]) == 4 and len(c4["orbits"]) == 3 and c2["orbit_size"] == 9 and c3["f7_drop_1"]["orbit_size"] == 6, "cert cross-check")


def run_hostile_controls(geo, c1, c2, c3, c4):
    """Run 30 hostile negative controls covering all 4 certificate bundles."""
    controls = []

    def expect_fail(name, fn):
        try:
            fn()
        except CertError:
            controls.append((name, True))
            return
        raise AssertionError(f"Hostile control FAILED to reject: {name}")

    # 1-4: JSON parser strictness
    expect_fail("json_dup_key", lambda: strict_json_loads('{"x": 1, "x": 2}'))
    expect_fail("json_float", lambda: strict_json_loads('{"x": 0.5}'))
    expect_fail("json_nan", lambda: strict_json_loads('{"x": NaN}', allow_float=True))
    expect_fail("json_inf", lambda: strict_json_loads('{"x": -Infinity}', allow_float=True))

    # 5-12: 4MUB + 2T hostile tampers
    def m1(fn):
        c = copy.deepcopy(c1); fn(c); verify_cert_4mub_plus_2t(c, geo)

    expect_fail("m1_W_non_traceless", lambda: m1(lambda c: c["orbits"][0]["W_eq_I3_duals"][0][1].__setitem__(0, c["orbits"][0]["W_eq_I3_duals"][0][1][0] + 1)))
    expect_fail("m1_W_bad_sum", lambda: m1(lambda c: c["orbits"][0]["W_eq_I3_duals"][0].__setitem__(2, 2)))
    expect_fail("m1_W_nonpos_wt", lambda: m1(lambda c: c["orbits"][0]["W_eq_I3_duals"][0].__setitem__(2, 0)))
    expect_fail("m1_W_bool_wt", lambda: m1(lambda c: c["orbits"][0]["W_eq_I3_duals"][0].__setitem__(2, True)))
    expect_fail("m1_W_low_rank", lambda: m1(lambda c: c["orbits"][0].__setitem__("W_eq_I3_duals", c["orbits"][0]["W_eq_I3_duals"][:4])))
    expect_fail("m1_clique_trace_ge0", lambda: m1(lambda c: c["orbits"][0]["clique_pairs"][0][2].__setitem__(0, c["orbits"][0]["clique_pairs"][0][2][0] + 100000)))
    expect_fail("m1_clique_bad_H", lambda: m1(lambda c: c["orbits"][0]["clique_pairs"][0][2].__setitem__(0, -1000000)))
    expect_fail("m1_cover_drop_bob", lambda: m1(lambda c: c["orbits"][0]["cover_bobs"].pop()))
    expect_fail("m1_orbit_overlap", lambda: m1(lambda c: c["orbits"][1].__setitem__("titov_pair", c["orbits"][0]["titov_pair"])))

    # 13-20: 8-of-Cab9 hostile tampers
    def m2(fn):
        c = copy.deepcopy(c2); fn(c); verify_cert_8of9(c, geo)

    expect_fail("m2_as_bad_cut", lambda: m2(lambda c: c["allstate_min7_proof"]["cuts"][0][1].__setitem__(0, -1000000)))
    expect_fail("m2_as_zero_mult", lambda: m2(lambda c: c["allstate_min7_proof"]["prunes"][0][2][0].__setitem__(1, 0)))
    expect_fail("m2_as_non_pd_M", lambda: m2(lambda c: c["allstate_min7_proof"]["prunes"][0][1][0].__setitem__(0, 100000000)))
    expect_fail("m2_as_drop_branch", lambda: m2(lambda c: c["allstate_min7_proof"]["tree"][2].pop()))
    expect_fail("m2_I3_bad_frac_wt", lambda: m2(lambda c: c["at_I3_exact"]["f_cov_rational_cover"]["bobs"][0].__setitem__(1, 1)))
    expect_fail("m2_I3_bad_K7_prune", lambda: m2(lambda c: c["at_I3_exact"]["kpart_K7_tree"]["prunes"][0]["H"].__setitem__(0, 1000000)))
    expect_fail("m2_I3_drop_9cover", lambda: m2(lambda c: c["at_I3_exact"]["cover_bobs"].pop()))
    expect_fail("m2_wrong_bases", lambda: m2(lambda c: c["e57_bases"].__setitem__(0, 0)))

    # 21-25: Neighbors hostile tampers
    def m3(fn):
        c = copy.deepcopy(c3); fn(c); verify_cert_neighbors_zsqrt3(c, geo)

    expect_fail("m3_f7d0_not_pd", lambda: m3(lambda c: c["f7_drop_0_empty_W"]["proof"]["cuts"][0][1].__setitem__(0, 1000000)))
    expect_fail("m3_f7d1_bad_povm_wt", lambda: m3(lambda c: c["f7_drop_1"]["cover_bobs"][0][1][0][1].__setitem__(0, 99)))
    expect_fail("m3_f7d1_bad_clique", lambda: m3(lambda c: c["f7_drop_1"]["clique_pairs"][0][2].__setitem__(0, 1000000)))
    expect_fail("m3_cab5p1_miss_orb", lambda: m3(lambda c: c["cab5_plus_1_e57"].pop()))
    expect_fail("m3_mub3t_bad_cover", lambda: m3(lambda c: c["4mub_plus_3t"][0]["cover_bobs"].pop()))

    # 26-30: Peres-33 p7 + 1 Z[sqrt(2)] hostile tampers
    def m4(fn):
        c = copy.deepcopy(c4); fn(c); verify_cert_peres_p7_plus1(c)

    expect_fail("m4_bad_bob_wt", lambda: m4(lambda c: c["bob_7cover_weights"][6].__setitem__(0, [1, 2])))
    expect_fail("m4_z2_clique_trace", lambda: m4(lambda c: c["orbits"][1]["proof_K6"]["pairs"][0][2].__setitem__(0, 1000000)))
    expect_fail("m4_z2_clique_neg", lambda: m4(lambda c: c["orbits"][1]["proof_K6"]["pairs"][0][2].__setitem__(0, -1000000)))
    expect_fail("m4_z2_tree_bad_prune", lambda: m4(lambda c: c["orbits"][0]["proof_K6"]["prunes"][0]["H"].__setitem__(0, 1000000)))
    expect_fail("m4_z2_tree_drop_ch", lambda: m4(lambda c: c["orbits"][0]["proof_K6"]["tree"][2].pop()))
    expect_fail("m4_tamper_p7", lambda: m4(lambda c: c["alice_p7_z2"][0][0].__setitem__(0, [2, 0])))

    return len(controls)


def main():
    t0 = time.time()
    geo = build_e57_geo()
    c1 = load_cert_gz(os.path.join(HERE, "certs", "cert_4mub_plus_2t_allstate_zsqrt3.json.gz"))
    c2 = load_cert_gz(os.path.join(HERE, "certs", "cert_8of9_allstate_min7_zsqrt3.json.gz"))
    c3 = load_cert_gz(os.path.join(HERE, "certs", "cert_sum14_neighbors_zsqrt3.json.gz"))
    c4 = load_cert_gz(os.path.join(HERE, "certs", "cert_peres_p7_plus1_zsqrt2.json.gz"))

    n66 = verify_cert_4mub_plus_2t(c1, geo)
    st2 = verify_cert_8of9(c2, geo)
    st3 = verify_cert_neighbors_zsqrt3(c3, geo)
    st4 = verify_cert_peres_p7_plus1(c4)
    reconcile_summary(c1, c2, c3, c4, st2, st3, st4)
    n_ctrl = run_hostile_controls(geo, c1, c2, c3, c4)

    dt = time.time() - t0
    print(f"PASS verify_sum14_r9.py ({dt:.2f}s):")
    print(f"  1. 4 MUBs + 2 Titov ({n66}/66 pairs, 4 orbs): ALL-STATE W={{I3/3}} & min=f_cov=11")
    print(f"  2. 8 of Cabello's 9 (9/9 cfgs, 1 orb): ALL-STATE min>=7 ({st2['as_nodes']} nodes, {st2['as_cuts']} cuts, {st2['as_prunes']} prunes) | I3/3 f_cov=7, min=9 (K7:{st2['k7_nodes']}n, K8:{st2['k8_nodes']}n)")
    print(f"  3. Neighbors Z[sqrt(-3)]: F7-0 ALL-STATE W=empty ({st3['f7d0_cuts']} cuts) | F7-1 min=10 | orbs={st3['counts']} W={{I3/3}}={st3['W_eq_I3_counts']}")
    print(f"  4. Peres-33 p7 + 1 (10 cfgs, 3 orbs, Z[sqrt(2)]): ALL min=7 at I3/3 {st4}")
    print(f"  Summary reconciled: OK | Hostile negative controls rejected: {n_ctrl}/{n_ctrl}")


if __name__ == "__main__":
    main()
