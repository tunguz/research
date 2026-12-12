#!/usr/bin/env python3
"""Standalone exact verifier (Python 3.9+ standard library ONLY, ZERO repo or
third-party imports, pure exact integer arithmetic in Z[sqrt(-3)], zero floats)
for Round 8 E57 projective & E57 + Titov-12 hybrid all-state flagship certificate bundles.

Mathematical soundness (arbitrary states & arbitrary finite complex POVMs):
  Let party A measure m fixed rank-one settings S_0, ..., S_{m-1} drawn from
  E57's 22 projective orthonormal bases (3 outcomes, weight 1) and/or Titov's
  12 four-outcome Hesse POVMs (1 Hesse line of weight 1 + 3 orthogonal Hesse
  SIC rays of weight 2/3; exact completeness sum w_a |a><a| = I_3 verified in
  exact arithmetic over Q(sqrt(-3))).
  For ANY shared two-qutrit state rho (pure or mixed, any Schmidt rank <= 3,
  including rank-deficient marginals) and ANY K arbitrary finite complex POVMs
  {E_{y,b}} for party B, define steered operators
    F_{y,b} = Tr_B((I x E_{y,b}) rho) >= 0,   sum_b F_{y,b} = rho_A =: G >= 0,
  with Tr(G) = 1 (hence G != 0). Exact zero-error orthogonality gives
    P(o, b | x, y) = a_{x,o}^dag F_{y,b} a_{x,o} = 0.
  Spectrally refining each F_{y,b} into positive rank-one terms lambda u u^dag
  preserves all orthogonalities. Every nonzero u in C^3 orthogonal to >= 2
  distinct rays of the configuration lies on their unique complex special line
  conj(a x b); every u orthogonal to a single ray a lies in a^perp.
  Group symmetry (G432, order 432: coordinate permutations, diagonal 6th roots
  of unity, and complex conjugation) preserves orthogonality, ray-set
  completeness, PSD-ness, trace 1, and game existence via F -> U F U^dag
  (unitary) or F -> U overline{F} U^dag (antiunitary, since overline{F} = F^T >= 0
  for Hermitian F >= 0).
  Optional stabilizer Voronoi cuts: for any finite stabilizer H = Stab_{G432}(S)
  and Hermitian integer matrix F, choosing G_max in the finite orbit H . G
  maximizing Tr(F G_max) gives Tr((4F - 4 g^{-1}.F) G_max) >= 0 for every
  individual g in H.

  Proof types supported (exact key sets enforced; no None/bool/float, no
  duplicate JSON keys, no NaN/Infinity allowed):
    - `empty_W` : single-word cuts [w_j, H_j] with H_j PSD on a^perp for all
                  a in w_j and M = -sum_j H_j strictly PD (Sylvester).
    - `clique`  : K+1 distinct valid words with pairwise duals H_{ij} in
                  C(E_i cap E_j)^* and positive int cut multipliers c_k > 0
                  giving M = -(H_{ij} + sum c_k L_k) strictly PD.
    - `tree`    : disjoint K-partition proof tree (B/F/P/G nodes) over distinct
                  valid words with certified prune tuples (E_1, ..., E_r),
                  0 <= r <= K, and tautological multi-level Hermitian halfspace
                  splits `["G", L, left, right]` imposing Tr(L G) >= 0 on `left`
                  and Tr((-L) G) >= 0 on `right` for nonzero L in Z^9, and
                  strictly PD M = -(sum H_t + sum c_k L_k + sum g_q S_q).
                  Unreferenced prunes are strictly rejected.

  Explicit product bound: for 4 <= m <= 11, K == floor(44 / m) is enforced on
  every entry, proving min opposing POVMs >= K + 1 so m * (K + 1) >= 45.

Run with assertions enabled (omit -O and unset PYTHONOPTIMIZE):
  python3 -B verify_zsqrt3_r8.py [--selftest] certs/flagships_zsqrt3_r8.json.gz
"""
import copy
import gzip
import itertools
import json
import math
import sys
import time
from collections import Counter
from fractions import Fraction
from pathlib import Path

ZERO = (0, 0)
TWO_ZETA = ((2, 0), (1, 1), (-1, 1), (-2, 0), (-1, -1), (1, -1))  # 2 * exp(i pi k / 3)


def req(cond, msg):
    if not cond:
        raise ValueError(msg)


def is_int(x):
    return type(x) is int  # strictly excludes bool, float, None


def is_z9(h):
    return isinstance(h, list) and len(h) == 9 and all(is_int(x) for x in h)


def _no_dup_pairs(pairs):
    obj = {}
    for k, v in pairs:
        if k in obj:
            raise ValueError(f"duplicate JSON object key: {k!r}")
        obj[k] = v
    return obj


def _reject_const(tok):
    raise ValueError(f"forbidden JSON constant: {tok!r}")


def load_json_strict(text):
    return json.loads(text, object_pairs_hook=_no_dup_pairs, parse_constant=_reject_const)


def load_json_any(path):
    p = Path(path)
    if p.suffix == ".gz":
        with gzip.open(p, "rt", encoding="utf-8") as f:
            return json.load(f, object_pairs_hook=_no_dup_pairs, parse_constant=_reject_const)
    return load_json_strict(p.read_text(encoding="utf-8"))


# ---- Exact Z[sqrt(-3)] arithmetic: (a, b) <-> a + b * sqrt(-3) ----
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
    return z_add(
        z_add(z_mul(z_cj(u[0]), v[0]), z_mul(z_cj(u[1]), v[1])),
        z_mul(z_cj(u[2]), v[2]),
    )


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
    """Exact 9-int q such that u^dag H u == sum q[k]*hi[k]."""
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
    """Exact (qr, qi) such that u^dag H v == (qr.hi) + (qi.hi)*sqrt(-3)."""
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


def psd_plane_q(pinfo, h):
    qu, qv, qr, qi = pinfo
    h0, h1, h2, h3, h4, h5, h6, h7, h8 = h
    a = (qu[0]*h0 + qu[1]*h1 + qu[2]*h2 + qu[3]*h3 + qu[4]*h4
         + qu[5]*h5 + qu[6]*h6 + qu[7]*h7 + qu[8]*h8)
    if a < 0:
        return False
    b = (qv[0]*h0 + qv[1]*h1 + qv[2]*h2 + qv[3]*h3 + qv[4]*h4
         + qv[5]*h5 + qv[6]*h6 + qv[7]*h7 + qv[8]*h8)
    if b < 0:
        return False
    cr = (qr[0]*h0 + qr[1]*h1 + qr[2]*h2 + qr[3]*h3 + qr[4]*h4
          + qr[5]*h5 + qr[6]*h6 + qr[7]*h7 + qr[8]*h8)
    ci = (qi[0]*h0 + qi[1]*h1 + qi[2]*h2 + qi[3]*h3 + qi[4]*h4
          + qi[5]*h5 + qi[6]*h6 + qi[7]*h7 + qi[8]*h8)
    return a * b >= cr * cr + 3 * ci * ci


def is_strictly_pd(hi):
    """Exact Sylvester's criterion for 3x3 Hermitian M > 0 over Z[sqrt(-3)]."""
    h00, h11, h22, x01, y01, x02, y02, x12, y12 = hi
    if h00 <= 0:
        return False
    n01 = x01*x01 + 3*y01*y01
    if h00*h11 - n01 <= 0:
        return False
    n02 = x02*x02 + 3*y02*y02
    n12 = x12*x12 + 3*y12*y12
    pr = x01*x12 - 3*y01*y12
    pi = x01*y12 + y01*x12
    cross_re = pr*x02 + 3*pi*y02
    det = h00*h11*h22 + 2*cross_re - h00*n12 - h11*n02 - h22*n01
    return det > 0


def build_global_geometry():
    """Construct E57 (57 rays, 22 bases, 489 special lines), Titov-12 (12 exact
    4-outcome Hesse POVMs inside E57), G432 (order 432), and Stab(Titov-12)
    (order 108) from scratch in pure exact Z[sqrt(-3)]."""
    z0 = (0, 0)
    units = ((1, 0), (1, 1), (0, 1), (-1, 0), (-1, -1), (0, -1))

    def zm(x, y):
        return (x[0]*y[0] - x[1]*y[1], x[0]*y[1] + x[1]*y[0] - x[1]*y[1])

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
    rays = [tuple((2*a - b, b) for a, b in r) for r in lib]
    req(len(rays) == 57, "expected 57 E57 rays")
    allowed = set(TWO_ZETA) | {ZERO}
    for r in rays:
        req(r != (ZERO, ZERO, ZERO) and all(c in allowed for c in r), "bad E57 ray")
    for i, j in itertools.combinations(range(57), 2):
        req(not v_parallel(rays[i], rays[j]), "duplicate E57 ray")

    bases = [
        (i, j, k)
        for i in range(57)
        for j in range(i + 1, 57) if v_dot(rays[i], rays[j]) == ZERO
        for k in range(j + 1, 57) if v_dot(rays[i], rays[k]) == ZERO and v_dot(rays[j], rays[k]) == ZERO
    ]
    req(len(bases) == 22, "expected 22 E57 bases")
    # Verify exact basis resolution of I_3 over Q(sqrt(-3))
    for bi, bas in enumerate(bases):
        for r_i in range(3):
            for c_i in range(3):
                sr_re = Fraction(0); sr_im = Fraction(0)
                for ri in bas:
                    rv = rays[ri]
                    n2 = v_dot(rv, rv)[0]
                    pr = z_mul(rv[r_i], z_cj(rv[c_i]))
                    sr_re += Fraction(pr[0], n2)
                    sr_im += Fraction(pr[1], n2)
                req(sr_re == (1 if r_i == c_i else 0) and sr_im == 0, f"E57 basis {bi} fails completeness")

    axes = (((1, 0), ZERO, ZERO), (ZERO, (1, 0), ZERO), (ZERO, ZERO, (1, 0)))
    planes_q = []
    for r in rays:
        cands = [v_gcd_reduce(v_conj(v_cross(r, ax))) for ax in axes]
        u, v = next((a, b) for a, b in itertools.combinations(cands, 2) if not v_parallel(a, b))
        req(v_dot(r, u) == ZERO and v_dot(r, v) == ZERO and not v_parallel(u, v), "bad plane")
        qr, qi = bilin_vecs9(u, v)
        planes_q.append((quad_vec9(u), quad_vec9(v), qr, qi))

    lines_z = []
    lines_q = []
    lines_inc = []
    for i in range(57):
        ri = rays[i]
        for j in range(i + 1, 57):
            u = v_gcd_reduce(v_conj(v_cross(ri, rays[j])))
            req(u != (ZERO, ZERO, ZERO), "zero cross")
            if not any(v_parallel(u, p) for p in lines_z):
                lines_z.append(u)
                lines_q.append(quad_vec9(u))
                bm = 0
                for k, rk in enumerate(rays):
                    if v_dot(u, rk) == ZERO:
                        bm |= 1 << k
                req(bin(bm).count("1") >= 2, "line < 2 inc")
                lines_inc.append(bm)
    req(len(lines_z) == 489, f"expected 489 E57 lines, got {len(lines_z)}")

    def find_r(v):
        for k, rk in enumerate(rays):
            if v_parallel(v, rk):
                return k
        raise ValueError("ray left E57")

    # Titov's 12 four-outcome Hesse POVMs inside E57, with exact Q(sqrt(-3)) completeness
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
    req(len(set(hl_idx)) == 12 and len(set(sic_idx)) == 9 and not (set(hl_idx) & set(sic_idx)), "bad Hesse rays")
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

    # G432 (canonical indexing order) and Stab(Titov-12) (order 108)
    bmap = {frozenset(b): bi for bi, b in enumerate(bases)}
    tmap = {frozenset(tp): ti for ti, tp in enumerate(titov)}
    g_specs, g_rperms, g_bperms = [], [], []
    t_group = []
    for perm in itertools.permutations(range(3)):
        for ai, a in enumerate(TWO_ZETA):
            for bi, b in enumerate(TWO_ZETA):
                diag = ((2, 0), a, b)
                for cjf in (False, True):
                    rp = tuple(
                        find_r(tuple(z_mul(diag[perm[j]], z_cj(r[perm[j]]) if cjf else r[perm[j]]) for j in range(3)))
                        for r in rays
                    )
                    bp = tuple(bmap[frozenset(rp[ri] for ri in bas)] for bas in bases)
                    g_specs.append((perm, ai, bi, cjf))
                    g_rperms.append(rp)
                    g_bperms.append(bp)
                    t_img = [tmap.get(frozenset(rp[ri] for ri in tp)) for tp in titov]
                    if all(x is not None for x in t_img):
                        t_group.append((bp, tuple(t_img)))
    req(len(g_bperms) == 432 and len(set(g_bperms)) == 432, "G432 size != 432")
    req(len(t_group) == 108, f"expected |Stab(Titov-12)|=108, got {len(t_group)}")

    return {
        "rays": rays, "bases": bases, "titov": titov,
        "planes_q": planes_q, "lines_q": lines_q, "lines_inc": lines_inc,
        "g_specs": g_specs, "g_rperms": g_rperms, "g_bperms": g_bperms,
        "t_group": t_group,
    }


def verify_voronoi_cuts(geo, settings_grays, proof):
    """Verify optional exact stabilizer Voronoi cuts against explicit G432 elements."""
    has_f = "voronoi_F" in proof
    has_s = "sym_cuts" in proof
    req(has_f == has_s, "voronoi_F and sym_cuts must appear together")
    if not has_s:
        return []
    F_hi = proof["voronoi_F"]
    scuts = proof["sym_cuts"]
    req(is_z9(F_hi), "voronoi_F must be 9 ints")
    req(isinstance(scuts, list) and len(scuts) >= 1, "sym_cuts must be nonempty list when present")
    h00, h11, h22, x01, y01, x02, y02, x12, y12 = F_hi
    Fm = (
        ((h00, 0), (x01, y01), (x02, y02)),
        ((x01, -y01), (h11, 0), (x12, y12)),
        ((x02, -y02), (x12, -y12), (h22, 0)),
    )
    sset = {frozenset(s) for s in settings_grays}
    out = []
    for si, item in enumerate(scuts):
        req(isinstance(item, list) and len(item) == 3, f"sym_cut {si} bad shape")
        gi, div, hi = item
        req(is_int(gi) and 0 <= gi < 432, f"sym_cut {si} bad g_idx")
        req(is_int(div) and div > 0, f"sym_cut {si} bad div")
        req(is_z9(hi), f"sym_cut {si} bad H")
        rp = geo["g_rperms"][gi]
        for s in settings_grays:
            req(frozenset(rp[r] for r in s) in sset, f"sym_cut {si} g={gi} does not preserve settings")
        perm, ai, bi, cjf = geo["g_specs"][gi]
        diag = ((2, 0), TWO_ZETA[ai], TWO_ZETA[bi])
        invp = [0, 0, 0]
        for r in range(3):
            invp[perm[r]] = r

        def a_entry(p, q):
            v = z_mul(z_mul(z_cj(diag[p]), Fm[invp[p]][invp[q]]), diag[q])
            return z_cj(v) if cjf else v

        a00, a11, a22 = a_entry(0, 0), a_entry(1, 1), a_entry(2, 2)
        req(a00[1] == 0 and a11[1] == 0 and a22[1] == 0, "non-real rotated diag")
        a01, a02, a12 = a_entry(0, 1), a_entry(0, 2), a_entry(1, 2)
        A9 = [a00[0], a11[0], a22[0], a01[0], a01[1], a02[0], a02[1], a12[0], a12[1]]
        diff = [4 * F_hi[k] - A9[k] for k in range(9)]
        req([div * hi[k] for k in range(9)] == diff, f"sym_cut {si} H mismatch with (4F - 4 g^-1.F)/div")
        out.append(hi)
    return out


def match_subseteq(pmasks, bins):
    k = len(pmasks)
    nb = len(bins)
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


def check_valid_word(w, settings_grays):
    req(isinstance(w, list) and len(w) == len(settings_grays), "bad word len")
    for o, s in zip(w, settings_grays):
        req(is_int(o) and 0 <= o < len(s), "bad word outcome")


def check_H_on_mask_cached(hi, mk, loc_lq, loc_pq, nl, nr, h_ok_cache):
    req(is_z9(hi), "H must be 9 ints")
    req(is_int(mk) and 0 <= mk < (1 << (nl + nr)), "mask out of range")
    ht = tuple(hi)
    known = h_ok_cache.get(ht, 0)
    rem = mk & ~known
    if rem == 0:
        return True
    h0, h1, h2, h3, h4, h5, h6, h7, h8 = hi
    x = rem & ((1 << nl) - 1)
    while x:
        lb = x & -x
        q = loc_lq[lb.bit_length() - 1]
        if (q[0]*h0 + q[1]*h1 + q[2]*h2 + q[3]*h3 + q[4]*h4
                + q[5]*h5 + q[6]*h6 + q[7]*h7 + q[8]*h8) < 0:
            return False
        x ^= lb
    x = rem >> nl
    while x:
        lb = x & -x
        if not psd_plane_q(loc_pq[lb.bit_length() - 1], hi):
            return False
        x ^= lb
    h_ok_cache[ht] = known | rem
    return True


def verify_proof(geo, settings_grays, expected_K, proof):
    req(isinstance(proof, dict) and "type" in proof, "proof must be dict with type")
    ptype = proof["type"]
    planes_q = geo["planes_q"]

    if ptype == "empty_W":
        req(set(proof.keys()) == {"type", "cuts"}, f"unexpected empty_W keys: {sorted(proof.keys())}")
        cuts = proof["cuts"]
        req(isinstance(cuts, list) and len(cuts) >= 1, "empty_W requires >= 1 cut")
        M = [0] * 9
        for ci, item in enumerate(cuts):
            req(isinstance(item, list) and len(item) == 2, f"bad cut {ci}")
            w, hi = item
            check_valid_word(w, settings_grays)
            req(is_z9(hi), f"bad cut H {ci}")
            for o, s in zip(w, settings_grays):
                req(psd_plane_q(planes_q[s[o]], hi), f"empty_W cut {ci} not PSD on plane")
            for k in range(9):
                M[k] -= hi[k]
        req(is_strictly_pd(M), "empty_W -sum H_j not strictly PD")
        return {"type": "empty_W", "n_cuts": len(cuts), "nodes": 0, "nG": 0, "max_g_depth": 0}

    elif ptype == "clique":
        allowed_k = {"type", "K", "words", "cuts", "pairs"}
        req(set(proof.keys()) in (allowed_k, allowed_k | {"voronoi_F", "sym_cuts"}),
            f"unexpected clique keys: {sorted(proof.keys())}")
        K = proof["K"]
        req(is_int(K) and K == expected_K and K >= 1, f"bad clique K={K}")
        used = sorted({r for s in settings_grays for r in s})
        umask = sum(1 << r for r in used)
        loc_lines = [gi for gi, inc in enumerate(geo["lines_inc"]) if bin(inc & umask).count("1") >= 2]
        loc_lq = [geo["lines_q"][gi] for gi in loc_lines]
        loc_inc = [geo["lines_inc"][gi] & umask for gi in loc_lines]

        words = proof["words"]
        req(isinstance(words, list) and len(words) == K + 1, "clique needs K+1 words")
        seen_w = set()
        rmasks = []
        for w in words:
            check_valid_word(w, settings_grays)
            tw = tuple(w)
            req(tw not in seen_w, "duplicate clique word")
            seen_w.add(tw)
            rm = 0
            for o, s in zip(tw, settings_grays):
                rm |= 1 << s[o]
            rmasks.append(rm)

        cuts = proof["cuts"]
        req(isinstance(cuts, list), "cuts must be list")
        cut_H = []
        for ci, item in enumerate(cuts):
            req(isinstance(item, list) and len(item) == 2, f"bad cut {ci}")
            w, hi = item
            check_valid_word(w, settings_grays)
            req(is_z9(hi), f"bad cut H {ci}")
            for o, s in zip(w, settings_grays):
                req(psd_plane_q(planes_q[s[o]], hi), f"cut {ci} not PSD on plane")
            cut_H.append(hi)
        cut_H.extend(verify_voronoi_cuts(geo, settings_grays, proof))

        pairs = proof["pairs"]
        need_p = (K + 1) * K // 2
        req(isinstance(pairs, list) and len(pairs) == need_p, f"clique needs {need_p} pairs")
        seen_p = set()
        for item in pairs:
            req(isinstance(item, list) and len(item) == 4, "bad clique pair shape")
            i, j, hi, cp = item
            req(is_int(i) and is_int(j) and 0 <= i < j < K + 1 and (i, j) not in seen_p, "bad pair idx")
            seen_p.add((i, j))
            req(is_z9(hi), "bad pair H")
            ri, rj = rmasks[i], rmasks[j]
            h0, h1, h2, h3, h4, h5, h6, h7, h8 = hi
            for q, inc in zip(loc_lq, loc_inc):
                if (inc & ri) and (inc & rj):
                    req((q[0]*h0 + q[1]*h1 + q[2]*h2 + q[3]*h3 + q[4]*h4
                         + q[5]*h5 + q[6]*h6 + q[7]*h7 + q[8]*h8) >= 0,
                        f"pair ({i},{j}) line < 0")
            shared = ri & rj
            while shared:
                lb = shared & -shared
                req(psd_plane_q(planes_q[lb.bit_length() - 1], hi), f"pair ({i},{j}) plane not PSD")
                shared ^= lb
            M = [-hi[k] for k in range(9)]
            req(isinstance(cp, list), "bad pair cuts")
            seen_c = set()
            for pair_c in cp:
                req(isinstance(pair_c, list) and len(pair_c) == 2, "bad cut ref")
                ci, cc = pair_c
                req(is_int(ci) and 0 <= ci < len(cut_H) and ci not in seen_c, "bad cut idx")
                req(is_int(cc) and cc > 0, "non-positive cut coeff")
                seen_c.add(ci)
                ch = cut_H[ci]
                for k in range(9):
                    M[k] -= cc * ch[k]
            req(is_strictly_pd(M), f"pair ({i},{j}) M not strictly PD")
        return {"type": "clique", "n_cuts": len(cuts), "n_pairs": need_p, "nodes": 0, "nG": 0, "max_g_depth": 0}

    elif ptype == "tree":
        allowed_k = {"type", "K", "words", "cuts", "prunes", "tree"}
        req(set(proof.keys()) in (allowed_k, allowed_k | {"voronoi_F", "sym_cuts"}),
            f"unexpected tree keys: {sorted(proof.keys())}")
        K = proof["K"]
        req(is_int(K) and K == expected_K and K >= 1, f"bad tree K={K}")
        used = sorted({r for s in settings_grays for r in s})
        nr = len(used)
        g2l = {r: i for i, r in enumerate(used)}
        umask = sum(1 << r for r in used)
        loc_lines = [gi for gi, inc in enumerate(geo["lines_inc"]) if bin(inc & umask).count("1") >= 2]
        nl = len(loc_lines)
        loc_lq = [geo["lines_q"][gi] for gi in loc_lines]
        loc_inc = []
        for gi in loc_lines:
            ginc = geo["lines_inc"][gi] & umask
            lm = 0
            while ginc:
                lb = ginc & -ginc
                lm |= 1 << g2l[lb.bit_length() - 1]
                ginc ^= lb
            loc_inc.append(lm)
        loc_pq = [planes_q[r] for r in used]

        words = proof["words"]
        req(isinstance(words, list) and len(words) >= 1, "empty words")
        seen_w = set()
        w_elig = []
        for w in words:
            check_valid_word(w, settings_grays)
            tw = tuple(w)
            req(tw not in seen_w, "duplicate test word")
            seen_w.add(tw)
            rm = 0
            for o, s in zip(tw, settings_grays):
                rm |= 1 << g2l[s[o]]
            em = rm << nl
            for li, inc in enumerate(loc_inc):
                if inc & rm:
                    em |= 1 << li
            w_elig.append(em)

        cuts = proof["cuts"]
        req(isinstance(cuts, list), "cuts must be list")
        cut_H = []
        for ci, item in enumerate(cuts):
            req(isinstance(item, list) and len(item) == 2, f"bad cut {ci}")
            w, hi = item
            check_valid_word(w, settings_grays)
            req(is_z9(hi), f"bad cut H {ci}")
            for o, s in zip(w, settings_grays):
                req(psd_plane_q(planes_q[s[o]], hi), f"cut {ci} not PSD on plane")
            cut_H.append(hi)
        cut_H.extend(verify_voronoi_cuts(geo, settings_grays, proof))

        prunes = proof["prunes"]
        req(isinstance(prunes, list) and len(prunes) >= 1, "empty prunes")
        pmasks = []
        base_M = []
        base_pd_ok = {}
        h_ok_cache = {}
        for pid, p in enumerate(prunes):
            req(isinstance(p, list) and len(p) == 3, f"prune {pid} bad shape")
            masks, Hs, cp = p
            req(isinstance(masks, list) and 0 <= len(masks) <= K, f"prune {pid} bad masks len")
            req(isinstance(Hs, list) and len(Hs) == len(masks), f"prune {pid} Hs mismatch")
            req(isinstance(cp, list), f"prune {pid} bad cuts")
            M = [0] * 9
            for mk, hi in zip(masks, Hs):
                req(check_H_on_mask_cached(hi, mk, loc_lq, loc_pq, nl, nr, h_ok_cache),
                    f"prune {pid} H not in C(mask)^*")
                for k in range(9):
                    M[k] -= hi[k]
            seen_c = set()
            for pair_c in cp:
                req(isinstance(pair_c, list) and len(pair_c) == 2, f"prune {pid} bad cut pair")
                ci, cc = pair_c
                req(is_int(ci) and 0 <= ci < len(cut_H) and ci not in seen_c, f"prune {pid} bad cut idx")
                req(is_int(cc) and cc > 0, f"prune {pid} bad cut coeff")
                seen_c.add(ci)
                ch = cut_H[ci]
                for k in range(9):
                    M[k] -= cc * ch[k]
            pmasks.append(masks)
            base_M.append(M)

        nw = len(words)
        stk = [(proof["tree"], 0, (), ())]
        nB = nF = nP = nG = nP_empty = nP_gp = max_gd = 0
        used_pids = set()
        while stk:
            node, placed, bins, g_stack = stk.pop()
            req(isinstance(node, list) and len(node) >= 2, "malformed tree node")
            tag = node[0]
            if tag == "P":
                req(len(node) in (2, 3) and is_int(node[1]) and 0 <= node[1] < len(pmasks), "bad P node")
                pid = node[1]
                used_pids.add(pid)
                pm = pmasks[pid]
                if len(pm) >= 1:
                    req(len(bins) >= 1 and match_subseteq(pm, bins), f"P {pid} match fail")
                else:
                    nP_empty += 1
                if len(node) == 2:
                    if pid not in base_pd_ok:
                        req(is_strictly_pd(base_M[pid]), f"prune {pid} M not strictly PD")
                        base_pd_ok[pid] = True
                else:
                    gp = node[2]
                    req(isinstance(gp, list) and len(gp) >= 1, f"P {pid} gp must be nonempty list")
                    ng_cur = len(g_stack)
                    M = list(base_M[pid])
                    seen_g = set()
                    for gitem in gp:
                        req(isinstance(gitem, list) and len(gitem) == 2, f"P {pid} bad gp item")
                        gi, gc = gitem
                        req(is_int(gi) and 0 <= gi < ng_cur and gi not in seen_g, f"P {pid} bad gp idx")
                        req(is_int(gc) and gc > 0, f"P {pid} bad gp coeff")
                        seen_g.add(gi)
                        gh = g_stack[gi]
                        for k in range(9):
                            M[k] -= gc * gh[k]
                    req(is_strictly_pd(M), f"P {pid} M with g_cuts not strictly PD")
                    nP_gp += 1
                nP += 1
            elif tag == "G":
                # Exact tautological Hermitian halfspace split: Tr(L G) >= 0 OR Tr((-L) G) >= 0
                req(len(node) == 4, "bad G node len")
                _, L_z9, left_sub, right_sub = node
                req(is_z9(L_z9) and any(x != 0 for x in L_z9), "G node requires nonzero Z^9 L")
                neg_L = [-x for x in L_z9]
                nd_g = len(g_stack) + 1
                if nd_g > max_gd:
                    max_gd = nd_g
                stk.append((right_sub, placed, bins, g_stack + (neg_L,)))
                stk.append((left_sub, placed, bins, g_stack + (L_z9,)))
                nG += 1
            elif tag == "F":
                req(len(node) == 4, "bad F node len")
                _, wi, r, sub = node
                req(is_int(wi) and 0 <= wi < nw and not ((placed >> wi) & 1), "bad F word")
                req(is_int(r) and 0 <= r < len(bins), "bad F bin")
                req((bins[r] & ~w_elig[wi]) == 0, "invalid F subset")
                nF += 1
                stk.append((sub, placed | (1 << wi), bins, g_stack))
            elif tag == "B":
                req(len(node) == 3 and isinstance(node[2], list), "bad B node")
                _, wi, subs = node
                req(is_int(wi) and 0 <= wi < nw and not ((placed >> wi) & 1), "bad B word")
                nb = len(bins)
                req(len(subs) == nb + (1 if nb < K else 0), "bad B child count")
                ew = w_elig[wi]
                np_m = placed | (1 << wi)
                if nb < K:
                    stk.append((subs[nb], np_m, bins + (ew,), g_stack))
                for r in range(nb - 1, -1, -1):
                    stk.append((subs[r], np_m, bins[:r] + (bins[r] & ew,) + bins[r + 1:], g_stack))
                nB += 1
            else:
                raise ValueError(f"unknown tree tag: {tag}")
        req(len(used_pids) == len(prunes), f"unreferenced prune(s): {len(prunes) - len(used_pids)}")
        return {
            "type": "tree", "n_cuts": len(cuts), "n_prunes": len(prunes),
            "nodes": nB + nF + nP + nG, "nB": nB, "nF": nF, "nP": nP,
            "nP_empty": nP_empty, "nP_gp": nP_gp, "nG": nG, "max_g_depth": max_gd,
        }
    else:
        raise ValueError(f"unknown proof type: {ptype}")


def verify_bundle(geo, data, global_seen=None):
    req(isinstance(data, dict) and set(data.keys()) == {"kind", "entries"},
        "hybrid bundle must be dict with exact keys {'kind', 'entries'}")
    req(data["kind"] == "e57_titov_hybrid_bundle_zsqrt3",
        f"unexpected bundle kind: {data['kind']!r}")
    entries = data["entries"]
    req(isinstance(entries, list), "entries must be list")
    t0 = time.time()
    tgrp = geo["t_group"]
    seen_local = set()
    tc = Counter(); cc = Counter(); by_tag = Counter()
    tot_nodes = tot_nG = tot_emptyP = max_gd = 0
    for ei, ent in enumerate(entries):
        req(isinstance(ent, dict) and set(ent.keys()) == {"tag", "bases", "titov", "orbit_size", "K", "proof"},
            f"hybrid entry {ei} bad keys")
        tag, bt, tt, sz, K, proof = ent["tag"], ent["bases"], ent["titov"], ent["orbit_size"], ent["K"], ent["proof"]
        req(isinstance(tag, str) and len(tag) >= 1 and is_int(K) and K >= 1, f"hybrid entry {ei} bad tag/K")
        req(isinstance(bt, list) and all(is_int(b) and 0 <= b < 22 for b in bt) and bt == sorted(set(bt)),
            f"hybrid entry {ei} bad bases")
        req(isinstance(tt, list) and all(is_int(t) and 0 <= t < 12 for t in tt) and tt == sorted(set(tt)),
            f"hybrid entry {ei} bad titov")
        hm = len(bt) + len(tt)
        req(hm >= 1, "empty settings")
        if 4 <= hm <= 11:
            req(K == 44 // hm, f"hybrid entry {ei} K={K} != T({hm})={44 // hm}")
        orb = {(tuple(sorted(bp[b] for b in bt)), tuple(sorted(tp[t] for t in tt))) for bp, tp in tgrp}
        req(is_int(sz) and sz == len(orb), f"hybrid entry {ei} orbit_size {sz} != {len(orb)}")
        canon = min(orb)
        req(canon not in seen_local, f"hybrid entry {ei} duplicate Stab(Titov-12) orbit within shard")
        seen_local.add(canon)
        if global_seen is not None:
            req(canon not in global_seen, f"hybrid entry {ei} duplicate Stab(Titov-12) orbit across shards")
            global_seen.add(canon)
        sgr = [geo["bases"][b] for b in bt] + [geo["titov"][t] for t in tt]
        st = verify_proof(geo, sgr, K, proof)
        tc[st["type"]] += 1; cc[st["type"]] += sz; by_tag[tag] += sz
        tot_nodes += st["nodes"]; tot_nG += st.get("nG", 0)
        tot_emptyP += st.get("nP_empty", 0)
        max_gd = max(max_gd, st.get("max_g_depth", 0))
    return {
        "kind": data["kind"], "orbits": len(entries), "configs": sum(cc.values()),
        "types": dict(tc), "configs_by_tag": dict(by_tag),
        "total_tree_nodes": tot_nodes, "total_G_splits": tot_nG,
        "total_empty_mask_P": tot_emptyP, "max_g_depth": max_gd,
        "sec": round(time.time() - t0, 3),
    }


def _shift_g_up(nd, delta=1):
    tg = nd[0]
    if tg == "P":
        return (["P", nd[1], [[gi + delta, gc] for gi, gc in nd[2]]] if len(nd) == 3 else list(nd))
    if tg == "G":
        return ["G", list(nd[1]), _shift_g_up(nd[2], delta), _shift_g_up(nd[3], delta)]
    if tg == "F":
        return ["F", nd[1], nd[2], _shift_g_up(nd[3], delta)]
    return ["B", nd[1], [_shift_g_up(ch, delta) for ch in nd[2]]]


def _swap_first_P(nd, new_p):
    if nd[0] == "P":
        return new_p
    if nd[0] == "F":
        return ["F", nd[1], nd[2], _swap_first_P(nd[3], new_p)]
    if nd[0] == "G":
        return ["G", nd[1], _swap_first_P(nd[2], new_p), nd[3]]
    return ["B", nd[1], [_swap_first_P(nd[2][0], new_p)] + nd[2][1:]]


def _find_first_B(nd):
    if nd[0] == "B":
        return nd
    if nd[0] == "F":
        return _find_first_B(nd[3])
    if nd[0] == "G":
        return _find_first_B(nd[2]) or _find_first_B(nd[3])
    return None


def _replace_first_B(nd, fn):
    if nd[0] == "B":
        return fn(nd)
    if nd[0] == "F":
        return ["F", nd[1], nd[2], _replace_first_B(nd[3], fn)]
    if nd[0] == "G":
        return ["G", nd[1], _replace_first_B(nd[2], fn), nd[3]]
    return nd


def run_selftest(geo, sample_empty, sample_clique, sample_tree, sample_voronoi, sample_entry):
    """Comprehensive hostile + boundary negative controls covering JSON parsing,
    Sylvester PD boundaries, empty_W, clique, tree, Voronoi, depth-1 & depth-2
    G-splits, empty-mask P leaves, K == floor(44/m), and cross-shard uniqueness."""
    n_ok = 0
    muts = []

    # 1. Exact Sylvester PD boundary checks (all singular/semidefinite -> reject)
    for nm, mat in [
        ("pd_m1_zero", [0, 1, 1, 0, 0, 0, 0, 0, 0]),
        ("pd_m2_zero_real", [1, 1, 1, 1, 0, 0, 0, 0, 0]),
        ("pd_m2_zero_cplx", [2, 2, 1, 1, 1, 0, 0, 0, 0]),
        ("pd_det_zero_diag", [1, 1, 0, 0, 0, 0, 0, 0, 0]),
        ("pd_det_zero_cplx", [4, 2, 2, 2, 0, 1, 1, 0, 0]),
        ("pd_neg_diag", [-1, 1, 1, 0, 0, 0, 0, 0, 0]),
    ]:
        if is_strictly_pd(mat):
            raise AssertionError(f"BOUNDARY FAILED: {nm}")
        n_ok += 1
    req(is_strictly_pd([4, 2, 3, 2, 0, 1, 1, 0, 0]), "positive PD sanity failed")

    # 2. Strict JSON parser controls (duplicate keys, NaN, Infinity, -Infinity)
    for nm, raw in [
        ("json_dup_top", '{"a": 1, "a": 2}'),
        ("json_dup_nested", '{"a": {"x": 1, "x": 1}}'),
        ("json_nan", '{"a": NaN}'),
        ("json_inf", '{"a": Infinity}'),
        ("json_ninf", '{"a": -Infinity}'),
    ]:
        try:
            load_json_strict(raw)
        except ValueError:
            n_ok += 1
            continue
        raise AssertionError(f"JSON NEGATIVE CONTROL FAILED: accepted '{nm}'")

    # 3. Non-injective bin matching checks
    req(not match_subseteq([3, 3], (1,)), "non-injective match 1 accepted")
    req(not match_subseteq([1, 1], (1, 2)), "non-injective match 2 accepted")
    n_ok += 2

    # 4. empty_W hostile controls (real sample or synthetic hybrid settings)
    syn_sgr = [geo["bases"][b] for b in [0, 10, 13, 18, 21]] + [geo["titov"][t] for t in [6, 9]]
    syn_w = [0] * 7
    ew_sgr, ew_K, ew_pr = (sample_empty if sample_empty is not None
                           else (syn_sgr, 6, {"type": "empty_W", "cuts": [[syn_w, [1, 1, 1, 0, 0, 0, 0, 0, 0]]]}))
    p = copy.deepcopy(ew_pr); p["cuts"][0][1][0] -= 10**9; muts.append(("empty_cut_not_psd", ew_sgr, ew_K, p))
    p = copy.deepcopy(ew_pr); p["cuts"][0][1][0] += 10**12; muts.append(("empty_M_not_pd", ew_sgr, ew_K, p))
    p = copy.deepcopy(ew_pr); p["cuts"][0][1][0] = True; muts.append(("empty_bool_in_H", ew_sgr, ew_K, p))
    p = copy.deepcopy(ew_pr); p["cuts"][0][1][0] = 1.0; muts.append(("empty_float_in_H", ew_sgr, ew_K, p))
    p = copy.deepcopy(ew_pr); p["cuts"] = None; muts.append(("empty_none_cuts", ew_sgr, ew_K, p))
    p = copy.deepcopy(ew_pr); p["cuts"] = []; muts.append(("empty_zero_cuts", ew_sgr, ew_K, p))
    p = copy.deepcopy(ew_pr); p["extra"] = 1; muts.append(("empty_extra_key", ew_sgr, ew_K, p))
    p = copy.deepcopy(ew_pr); p["cuts"] = [[ew_pr["cuts"][0][0], [0]*9]]; muts.append(("empty_zero_H", ew_sgr, ew_K, p))
    p = copy.deepcopy(ew_pr); p["cuts"] = [[syn_w[:-1] + [4], [1, 1, 1, 0, 0, 0, 0, 0, 0]]]; muts.append(("empty_bad_outcome", syn_sgr, 6, p))

    # 5. clique hostile controls
    if sample_clique is not None:
        csgr, cK, cpr = sample_clique
        p = copy.deepcopy(cpr); p["words"][1] = list(p["words"][0]); muts.append(("clq_dup_word", csgr, cK, p))
        p = copy.deepcopy(cpr); p["pairs"].pop(); muts.append(("clq_missing_pair", csgr, cK, p))
        p = copy.deepcopy(cpr); p["pairs"][0][2][0] -= 10**12; muts.append(("clq_pair_H_bad", csgr, cK, p))
        p = copy.deepcopy(cpr); p["pairs"][0][2][0] += 10**15; muts.append(("clq_pair_M_bad", csgr, cK, p))
        p = copy.deepcopy(cpr); p["K"] = cK + 1; muts.append(("clq_wrong_K", csgr, cK, p))
        for pair in cpr["pairs"]:
            if pair[3]:
                idx_p = cpr["pairs"].index(pair)
                p = copy.deepcopy(cpr); p["pairs"][idx_p][3][0][1] = 0; muts.append(("clq_zero_coeff", csgr, cK, p))
                p = copy.deepcopy(cpr); p["pairs"][idx_p][3].append(list(p["pairs"][idx_p][3][0])); muts.append(("clq_dup_cut", csgr, cK, p))
                break
    else:
        muts.append(("clq_syn_wrong_K", syn_sgr, 6, {"type": "clique", "K": 7, "words": [], "cuts": [], "pairs": []}))
        muts.append(("clq_syn_short_words", syn_sgr, 6, {"type": "clique", "K": 6, "words": [syn_w], "cuts": [], "pairs": []}))
        muts.append(("clq_syn_dup_word", syn_sgr, 6, {"type": "clique", "K": 6, "words": [syn_w]*7, "cuts": [], "pairs": []}))

    # 6. tree + depth-1 AND depth-2 G-split controls
    if sample_tree is not None:
        tsgr, tK, tpr = sample_tree
        p = copy.deepcopy(tpr); p["tree"] = ["P", 0]; muts.append(("tree_root_P", tsgr, tK, p))
        p = copy.deepcopy(tpr)
        if len(p["words"]) >= 2:
            p["words"][1] = list(p["words"][0]); muts.append(("tree_dup_word", tsgr, tK, p))
        if _find_first_B(tpr["tree"]) is not None:
            p = copy.deepcopy(tpr)
            p["tree"] = _replace_first_B(p["tree"], lambda bn: ["B", bn[1], bn[2][:-1]])
            muts.append(("tree_drop_B_child", tsgr, tK, p))
            p = copy.deepcopy(tpr)
            p["tree"] = _replace_first_B(p["tree"], lambda bn: ["B", bn[1], bn[2] + [bn[2][0]]])
            muts.append(("tree_extra_B_child", tsgr, tK, p))
            p = copy.deepcopy(tpr)
            p["tree"] = _replace_first_B(p["tree"], lambda bn: ["B", len(p["words"]), bn[2]])
            muts.append(("tree_oob_B_word", tsgr, tK, p))
            p = copy.deepcopy(tpr)
            p["tree"] = _replace_first_B(p["tree"], lambda bn: ["B", bn[1], [["B", bn[1], bn[2]]] + bn[2][1:]])
            muts.append(("tree_reuse_word", tsgr, tK, p))
        p = copy.deepcopy(tpr); p["prunes"].append([[0], [[-1, -1, 0, 0, 0, 0, 0, 0, 0]], []])
        muts.append(("tree_unreferenced_prune", tsgr, tK, p))
        p = copy.deepcopy(tpr)
        p["prunes"][0] = [[0], [[-1, -1, 0, 0, 0, 0, 0, 0, 0]], []]
        p["tree"] = _swap_first_P(p["tree"], ["P", 0])
        muts.append(("tree_det_zero_prune", tsgr, tK, p))
        p = copy.deepcopy(tpr)
        p["prunes"][0] = [[0], [[-2, -2, -1, -1, -1, 0, 0, 0, 0]], []]
        p["tree"] = _swap_first_P(p["tree"], ["P", 0])
        muts.append(("tree_m2_zero_prune", tsgr, tK, p))
        # Mutate first nonempty prune H to bool/float/short
        ne_pid = next((i for i, pr_i in enumerate(tpr["prunes"]) if len(pr_i[1]) >= 1), None)
        if ne_pid is not None:
            p = copy.deepcopy(tpr); p["prunes"][ne_pid][1][0][0] = False; muts.append(("tree_bool_H", tsgr, tK, p))
            p = copy.deepcopy(tpr); p["prunes"][ne_pid][1][0][0] = 1.0; muts.append(("tree_float_H", tsgr, tK, p))
            p = copy.deepcopy(tpr); p["prunes"][ne_pid][1][0].pop(); muts.append(("tree_short_H", tsgr, tK, p))
        p = copy.deepcopy(tpr); p["sym_cuts"] = None; muts.append(("tree_none_sym", tsgr, tK, p))
        p = copy.deepcopy(tpr); p["type"] = "bogus"; muts.append(("tree_bad_type", tsgr, tK, p))
        p = copy.deepcopy(tpr); p["extra"] = 0; muts.append(("tree_extra_key", tsgr, tK, p))
        p = copy.deepcopy(tpr); p["K"] = tK + 1; muts.append(("tree_wrong_K", tsgr, tK, p))
        p = copy.deepcopy(tpr); p["tree"] = ["X", 0]; muts.append(("tree_unknown_tag", tsgr, tK, p))
        p = copy.deepcopy(tpr); p["tree"] = ["F", 0, 0, ["P", 0]]; muts.append(("tree_F_no_bins", tsgr, tK, p))
        if tpr["cuts"]:
            p = copy.deepcopy(tpr); p["cuts"][0][1][0] -= 10**12; muts.append(("tree_bad_cut_H", tsgr, tK, p))

        # Depth-1 G-split positive sanity + hostile mutations
        sh1 = _shift_g_up(tpr["tree"], 1)
        pg_ok = copy.deepcopy(tpr)
        pg_ok["tree"] = ["G", [1, -1, 0, 0, 0, 0, 0, 0, 0], copy.deepcopy(sh1), copy.deepcopy(sh1)]
        st_ok = verify_proof(geo, tsgr, tK, pg_ok)
        req(st_ok["nG"] >= 1 and st_ok["max_g_depth"] >= 1, "positive depth-1 G-split sanity failed")

        for nm, mut_L in [
            ("gsplit_zero_L", [0]*9),
            ("gsplit_bool_L", [True, 0, 0, 0, 0, 0, 0, 0, 0]),
            ("gsplit_float_L", [1.0, 0, 0, 0, 0, 0, 0, 0, 0]),
            ("gsplit_none_L", None),
            ("gsplit_short_L", [1, -1, 0, 0, 0, 0, 0, 0]),
            ("gsplit_long_L", [1, -1, 0, 0, 0, 0, 0, 0, 0, 0]),
        ]:
            pb = copy.deepcopy(pg_ok); pb["tree"][1] = mut_L
            muts.append((nm, tsgr, tK, pb))
        pb = copy.deepcopy(pg_ok); pb["tree"] = ["G", [1, -1, 0, 0, 0, 0, 0, 0, 0], sh1]
        muts.append(("gsplit_missing_right", tsgr, tK, pb))
        pb = copy.deepcopy(pg_ok); pb["tree"].append(copy.deepcopy(sh1))
        muts.append(("gsplit_extra_child", tsgr, tK, pb))

        # Right-empty branch positive (L=I_3 -> right has -I_3 -> M = I_3 > 0)
        pr_right_ok = copy.deepcopy(tpr)
        eid = len(pr_right_ok["prunes"])
        pr_right_ok["prunes"].append([[], [], []])
        pr_right_ok["tree"] = ["G", [1, 1, 1, 0, 0, 0, 0, 0, 0], copy.deepcopy(sh1), ["P", eid, [[0, 1]]]]
        verify_proof(geo, tsgr, tK, pr_right_ok)

        pb = copy.deepcopy(pr_right_ok); pb["tree"][1] = [-1, -1, -1, 0, 0, 0, 0, 0, 0]
        muts.append(("gsplit_wrong_sign_right", tsgr, tK, pb))
        pb = copy.deepcopy(pr_right_ok); pb["tree"] = ["G", [1, 1, 1, 0, 0, 0, 0, 0, 0], ["P", eid, [[0, 1]]], copy.deepcopy(sh1)]
        muts.append(("gsplit_wrong_sign_left", tsgr, tK, pb))

        # Left-empty branch positive (L=-I_3 -> left has -I_3 -> M = I_3 > 0)
        pr_left_ok = copy.deepcopy(tpr)
        pr_left_ok["prunes"].append([[], [], []])
        pr_left_ok["tree"] = ["G", [-1, -1, -1, 0, 0, 0, 0, 0, 0], ["P", eid, [[0, 1]]], copy.deepcopy(sh1)]
        verify_proof(geo, tsgr, tK, pr_left_ok)

        for nm, bad_gp in [
            ("gsplit_empty_gp", []),
            ("gsplit_gi_oob", [[1, 1]]),
            ("gsplit_gi_neg", [[-1, 1]]),
            ("gsplit_gi_bool", [[False, 1]]),
            ("gsplit_gc_zero", [[0, 0]]),
            ("gsplit_gc_neg", [[0, -1]]),
            ("gsplit_gc_bool", [[0, True]]),
            ("gsplit_dup_gi", [[0, 1], [0, 1]]),
            ("gsplit_gp_none", None),
        ]:
            pb = copy.deepcopy(pr_right_ok); pb["tree"][3] = ["P", eid, bad_gp]
            muts.append((nm, tsgr, tK, pb))
        pb = copy.deepcopy(pr_right_ok); pb["tree"] = ["P", eid, [[0, 1]]]
        muts.append(("gsplit_gp_at_root", tsgr, tK, pb))
        pb = copy.deepcopy(pr_right_ok); pb["prunes"][eid] = [[], [[-1, -1, -1, 0, 0, 0, 0, 0, 0]], []]
        muts.append(("gsplit_empty_mask_Hs_mismatch", tsgr, tK, pb))
        pb = copy.deepcopy(pr_right_ok); pb["tree"][1] = [1, 0, 0, 0, 0, 0, 0, 0, 0]
        muts.append(("gsplit_empty_mask_not_pd", tsgr, tK, pb))

        # Depth-2 multi-level G-split positive sanity + hostile mutations!
        # L0 = [-1, 0, 0, ...]: on LEFT branch g_stack[0] = [-1, 0, 0, ...]
        # L1 = [ 0, 1, 1, ...]: on LEFT->RIGHT branch g_stack[1] = [0, -1, -1, ...]
        # Hence M = -(g_stack[0] + g_stack[1]) = [1, 1, 1, ...] = I_3 > 0 (EXACTLY PD)!
        sh2 = _shift_g_up(tpr["tree"], 2)
        pr_d2_ok = copy.deepcopy(tpr)
        pr_d2_ok["prunes"].append([[], [], []])
        pr_d2_ok["tree"] = [
            "G", [-1, 0, 0, 0, 0, 0, 0, 0, 0],
            ["G", [0, 1, 1, 0, 0, 0, 0, 0, 0], copy.deepcopy(sh2), ["P", eid, [[0, 1], [1, 1]]]],
            copy.deepcopy(sh1),
        ]
        st_d2 = verify_proof(geo, tsgr, tK, pr_d2_ok)
        req(st_d2["nG"] >= 2 and st_d2["max_g_depth"] >= 2, "positive depth-2 G-split sanity failed")

        # Mutate depth-2 proof in 6 distinct hostile ways:
        pb = copy.deepcopy(pr_d2_ok); pb["tree"][1] = [1, 0, 0, 0, 0, 0, 0, 0, 0]
        muts.append(("gsplit_d2_flip_L0", tsgr, tK, pb))
        pb = copy.deepcopy(pr_d2_ok); pb["tree"][2][1] = [0, -1, -1, 0, 0, 0, 0, 0, 0]
        muts.append(("gsplit_d2_flip_L1", tsgr, tK, pb))
        pb = copy.deepcopy(pr_d2_ok); pb["tree"][2][2], pb["tree"][2][3] = pb["tree"][2][3], pb["tree"][2][2]
        muts.append(("gsplit_d2_swap_L1_children", tsgr, tK, pb))
        pb = copy.deepcopy(pr_d2_ok); pb["tree"][2][3] = ["P", eid, [[0, 1]]]
        muts.append(("gsplit_d2_drop_L1_ref", tsgr, tK, pb))
        pb = copy.deepcopy(pr_d2_ok); pb["tree"][2][3] = ["P", eid, [[1, 1]]]
        muts.append(("gsplit_d2_drop_L0_ref", tsgr, tK, pb))
        pb = copy.deepcopy(pr_d2_ok); pb["tree"][3] = ["P", eid, [[0, 1], [1, 1]]]
        muts.append(("gsplit_d2_scope_leak_sibling", tsgr, tK, pb))

    # 7. Voronoi stabilizer cut hostile controls
    if sample_voronoi is not None:
        vsgr, vK, vpr = sample_voronoi
        p = copy.deepcopy(vpr); p["sym_cuts"][0][1] += 1; muts.append(("vor_bad_div", vsgr, vK, p))
        p = copy.deepcopy(vpr); p["sym_cuts"][0][1] = 0; muts.append(("vor_zero_div", vsgr, vK, p))
        p = copy.deepcopy(vpr); p["sym_cuts"][0][2][0] += 1; muts.append(("vor_bad_H", vsgr, vK, p))
        sset = {frozenset(s) for s in vsgr}
        bad_g = next(gi for gi, rp in enumerate(geo["g_rperms"])
                     if not all(frozenset(rp[r] for r in s) in sset for s in vsgr))
        p = copy.deepcopy(vpr); p["sym_cuts"][0][0] = bad_g; muts.append(("vor_non_stab_g", vsgr, vK, p))
        p = copy.deepcopy(vpr); p["sym_cuts"][0][0] = 432; muts.append(("vor_oob_g", vsgr, vK, p))
        p = copy.deepcopy(vpr); del p["voronoi_F"]; muts.append(("vor_missing_F", vsgr, vK, p))
        p = copy.deepcopy(vpr); del p["sym_cuts"]; muts.append(("vor_missing_sym", vsgr, vK, p))
        p = copy.deepcopy(vpr); p["sym_cuts"] = []; muts.append(("vor_empty_sym", vsgr, vK, p))

    # 8. Execute proof-level negative controls
    for nm, sgr, K, bad in muts:
        try:
            verify_proof(geo, sgr, K, bad)
        except ValueError:
            n_ok += 1
            continue
        raise AssertionError(f"NEGATIVE CONTROL FAILED: accepted '{nm}'")

    # 9. Bundle-level negative controls (K != floor(44/m), bad kind/keys/orbit_size/dup orbit/cross-shard)
    bundle_muts = [
        ("bnd_bad_kind", {"kind": "bogus_kind", "entries": []}),
        ("bnd_extra_key", {"kind": "e57_titov_hybrid_bundle_zsqrt3", "entries": [], "x": 1}),
    ]
    for bad_m, bad_K in [(4, 12), (5, 9), (6, 8), (7, 7), (8, 6), (9, 5), (10, 5), (11, 5)]:
        bundle_muts.append((
            f"bnd_wrong_K_m{bad_m}",
            {"kind": "e57_titov_hybrid_bundle_zsqrt3", "entries": [{
                "tag": "t", "bases": list(range(bad_m)), "titov": [],
                "orbit_size": 1, "K": bad_K, "proof": {"type": "empty_W", "cuts": []},
            }]},
        ))
    if sample_entry is not None:
        e_sz = copy.deepcopy(sample_entry); e_sz["orbit_size"] += 1
        bundle_muts.append(("bnd_bad_orbit_size", {"kind": "e57_titov_hybrid_bundle_zsqrt3", "entries": [e_sz]}))
        e_ex = copy.deepcopy(sample_entry); e_ex["extra"] = 1
        bundle_muts.append(("bnd_entry_extra_key", {"kind": "e57_titov_hybrid_bundle_zsqrt3", "entries": [e_ex]}))
        if len(sample_entry["bases"]) >= 2:
            e_us = copy.deepcopy(sample_entry); e_us["bases"] = list(reversed(e_us["bases"]))
            bundle_muts.append(("bnd_unsorted_bases", {"kind": "e57_titov_hybrid_bundle_zsqrt3", "entries": [e_us]}))
        if len(sample_entry["titov"]) >= 2:
            e_ut = copy.deepcopy(sample_entry); e_ut["titov"] = list(reversed(e_ut["titov"]))
            bundle_muts.append(("bnd_unsorted_titov", {"kind": "e57_titov_hybrid_bundle_zsqrt3", "entries": [e_ut]}))
        bundle_muts.append(("bnd_dup_orbit_same_shard", {
            "kind": "e57_titov_hybrid_bundle_zsqrt3",
            "entries": [copy.deepcopy(sample_entry), copy.deepcopy(sample_entry)],
        }))
    for nm, bdata in bundle_muts:
        try:
            verify_bundle(geo, bdata)
        except ValueError:
            n_ok += 1
            continue
        raise AssertionError(f"BUNDLE NEGATIVE CONTROL FAILED: accepted '{nm}'")

    if sample_entry is not None:
        gseen = set()
        verify_bundle(geo, {"kind": "e57_titov_hybrid_bundle_zsqrt3", "entries": [copy.deepcopy(sample_entry)]}, gseen)
        try:
            verify_bundle(geo, {"kind": "e57_titov_hybrid_bundle_zsqrt3", "entries": [copy.deepcopy(sample_entry)]}, gseen)
        except ValueError:
            n_ok += 1
        else:
            raise AssertionError("BUNDLE NEGATIVE CONTROL FAILED: accepted cross-shard duplicate orbit")

    return n_ok


def main():
    if not __debug__:
        raise SystemExit("Run with assertions enabled (omit -O and unset PYTHONOPTIMIZE).")
    args = sys.argv[1:]
    do_st = "--selftest" in args
    paths = [a for a in args if a != "--selftest"]
    req(len(paths) >= 1, "supply at least one Round 8 Z[sqrt(-3)] bundle path")
    t_g = time.time()
    geo = build_global_geometry()
    print(f"GEOM OK: 57 rays, 22 bases (exact I_3), 489 lines, 12 Titov POVMs (exact I_3), "
          f"G432=432, Stab(T12)=108 ({time.time()-t_g:.2f}s)")

    s_emp = s_clq = s_tree = s_vor = s_ent = None
    global_seen = set()
    tot_orbs = tot_cfgs = tot_nodes = tot_nG = tot_ep = max_gd = 0
    for p in paths:
        data = load_json_any(p)
        res = verify_bundle(geo, data, global_seen=global_seen)
        print(f"OK {Path(p).name}: {json.dumps(res)}")
        tot_orbs += res["orbits"]; tot_cfgs += res["configs"]
        tot_nodes += res["total_tree_nodes"]; tot_nG += res["total_G_splits"]
        tot_ep += res["total_empty_mask_P"]; max_gd = max(max_gd, res["max_g_depth"])
        if do_st:
            for ent in data["entries"]:
                if s_ent is None:
                    s_ent = ent
                pr = ent["proof"]
                sgr = [geo["bases"][b] for b in ent["bases"]] + [geo["titov"][t] for t in ent["titov"]]
                K = ent["K"]
                if pr["type"] == "empty_W" and s_emp is None:
                    s_emp = (sgr, K, pr)
                elif pr["type"] == "clique" and s_clq is None:
                    s_clq = (sgr, K, pr)
                elif pr["type"] == "tree" and s_tree is None:
                    s_tree = (sgr, K, pr)
                if "sym_cuts" in pr and s_vor is None:
                    s_vor = (sgr, K, pr)
    print(f"TOTAL Z[sqrt(-3)] OK: shards={len(paths)} unique_orbits={tot_orbs} configs={tot_cfgs} "
          f"nodes={tot_nodes} G_splits={tot_nG} empty_mask_P={tot_ep} max_g_depth={max_gd}")
    if do_st:
        n_rej = run_selftest(geo, s_emp, s_clq, s_tree, s_vor, s_ent)
        print(f"SELFTEST OK: {n_rej}/{n_rej} hostile & boundary negative controls rejected.")


if __name__ == "__main__":
    main()
