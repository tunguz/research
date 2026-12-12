#!/usr/bin/env python3
"""Standalone exact verifier (Python 3.9+ standard library ONLY, ZERO repo or
third-party imports, pure exact integer arithmetic in Z[sqrt(-3)], zero floats)
for Round 5 E57 projective and E57+Titov hybrid all-state certificate bundles.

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
  of unity, and complex conjugation) preserves orthogonality, ray-set completeness,
  PSD-ness, trace 1, and game existence via F -> U F U^dag (unitary) or
  F -> U F* U^dag (antiunitary, since F* = F^T >= 0 for Hermitian F >= 0).
  Optional stabilizer Voronoi cuts: for any finite stabilizer H = Stab_{G432}(S)
  and Hermitian integer matrix F, choosing G* in the finite orbit H . G maximizing
  Tr(F G*) gives Tr((4F - 4 g^{-1}.F) G*) >= 0 for every individual g in H.

  Proof types supported (exact key sets enforced; no None/bool/float allowed):
    - `empty_W` : single-word cuts [w_j, H_j] with H_j PSD on a^perp for all
                  a in w_j and M = -sum_j H_j strictly PD (Sylvester).
    - `clique`  : K+1 distinct valid words with pairwise duals H_{ij} in
                  C(E_i cap E_j)* and positive int cut multipliers c_k > 0 giving
                  M = -(H_{ij} + sum c_k L_k) strictly PD for all C(K+1,2) pairs.
    - `tree`    : disjoint K-partition proof tree (B/F/P nodes) over distinct
                  valid words with certified prune tuples (E_1, ..., E_r),
                  1 <= r <= K, and strictly PD M = -(sum H_t + sum c_k L_k).

Run with assertions enabled (omit -O):
  python3 -B verify_e57_allstate_zsqrt3.py [--selftest] bundle1.json.gz [...]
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


# ---- Exact Z[sqrt(-3)] arithmetic: (a, b) <-> a + b * sqrt(-3) ----
def z_add(x, y):
    return (x[0] + y[0], x[1] + y[1])


def z_sub(x, y):
    return (x[0] - y[0], x[1] - y[1])


def z_mul(x, y):
    return (x[0]*y[0] - 3*x[1]*y[1], x[0]*y[1] + x[1]*y[0])


def z_cj(x):
    return (x[0], -x[1])


def z_norm2(x):
    return x[0]*x[0] + 3*x[1]*x[1]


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
    # Confirm every basis resolves I_3 and NINE=[1..9] are all [1,2,2]-weight bases
    wts = [sum(c != ZERO for c in r) for r in rays]
    req([bi for bi, b in enumerate(bases) if sorted(wts[r] for r in b) == [1, 2, 2]] == list(range(1, 10)),
        "unexpected NINE")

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

    # Titov's 12 four-outcome Hesse POVMs inside E57, with exact Q(sqrt(-3)) completeness!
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
        # Exact completeness check over Q(sqrt(-3)): sum w_o * (|r_o><r_o| / ||r_o||^2) == I_3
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

    # G432 (exact same indexing order as e57_exact_core.GlobalE57)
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
        # Verify g preserves the set of settings (and preserves ray weights automatically as G432 is monomial)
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


def check_H_on_mask(hi, mk, loc_lq, loc_pq, nl, nr):
    req(is_z9(hi), "H must be 9 ints")
    req(is_int(mk) and 0 <= mk < (1 << (nl + nr)), "mask out of range")
    h0, h1, h2, h3, h4, h5, h6, h7, h8 = hi
    x = mk & ((1 << nl) - 1)
    while x:
        lb = x & -x
        q = loc_lq[lb.bit_length() - 1]
        if (q[0]*h0 + q[1]*h1 + q[2]*h2 + q[3]*h3 + q[4]*h4
                + q[5]*h5 + q[6]*h6 + q[7]*h7 + q[8]*h8) < 0:
            return False
        x ^= lb
    x = mk >> nl
    while x:
        lb = x & -x
        if not psd_plane_q(loc_pq[lb.bit_length() - 1], hi):
            return False
        x ^= lb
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
        return {"type": "empty_W", "n_cuts": len(cuts), "nodes": 0}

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
        return {"type": "clique", "n_cuts": len(cuts), "n_pairs": need_p, "nodes": 0}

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
        mask_h_ok = set()
        for pid, p in enumerate(prunes):
            req(isinstance(p, list) and len(p) == 3, f"prune {pid} bad shape")
            masks, Hs, cp = p
            req(isinstance(masks, list) and 0 <= len(masks) <= K, f"prune {pid} bad masks len")
            req(isinstance(Hs, list) and len(Hs) == len(masks), f"prune {pid} Hs mismatch")
            req(isinstance(cp, list), f"prune {pid} bad cuts")
            M = [0] * 9
            for mk, hi in zip(masks, Hs):
                req(is_z9(hi), f"prune {pid} bad H")
                req(is_int(mk) and 0 <= mk < (1 << (nl + nr)), f"prune {pid} bad mask")
                hk = (mk, tuple(hi))
                if hk not in mask_h_ok:
                    req(check_H_on_mask(hi, mk, loc_lq, loc_pq, nl, nr), f"prune {pid} H not in C(mask)*")
                    mask_h_ok.add(hk)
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
        nB = nF = nP = nG = max_gd = 0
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
                nP += 1
            elif tag == "G":
                # Exact tautological Hermitian halfspace split: Tr(L G) >= 0 OR Tr(-L G) >= 0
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
                    stk.append((subs[r], np_m, bins[:r] + (bins[r] & ew,) + bins[r+1:], g_stack))
                nB += 1
            else:
                raise ValueError(f"unknown tree tag: {tag}")
        req(len(used_pids) == len(prunes), f"unreferenced prune(s): {len(prunes) - len(used_pids)}")
        return {"type": "tree", "n_cuts": len(cuts), "n_prunes": len(prunes),
                "nodes": nB + nF + nP + nG, "nG": nG, "max_g_depth": max_gd}
    else:
        raise ValueError(f"unknown proof type: {ptype}")


def load_json_any(path):
    p = Path(path)
    if p.suffix == ".gz":
        with gzip.open(p, "rt", encoding="utf-8") as f:
            return json.load(f)
    return json.loads(p.read_text(encoding="utf-8"))


def verify_bundle(geo, data, expected_kind=None):
    req(isinstance(data, dict) and "kind" in data, "bundle must be dict with kind")
    kind = data["kind"]
    if expected_kind is not None:
        req(kind == expected_kind, f"kind mismatch: {kind} != {expected_kind}")
    t0 = time.time()
    if kind == "e57_all_state_bundle_zsqrt3":
        req(set(data.keys()) == {"kind", "m", "K", "tier", "entries"}, "unexpected bundle keys")
        m, K = data["m"], data["K"]
        req(is_int(m) and 1 <= m <= 22 and is_int(K) and K >= 1, "bad bundle m/K")
        if 7 <= m <= 11:
            req(K == 44 // m, f"bundle K={K} != T({m})={44 // m}")
        req(isinstance(data["tier"], str) and isinstance(data["entries"], list), "bad bundle tier/entries")
        bperms = geo["g_bperms"]
        seen_orbs = set()
        tc = Counter(); cc = Counter(); tot_nodes = 0; tot_nG = 0; max_gd = 0
        for ei, ent in enumerate(data["entries"]):
            req(isinstance(ent, dict) and set(ent.keys()) == {"idx", "orbit_size", "proof"},
                f"entry {ei} bad keys")
            idx, sz, proof = ent["idx"], ent["orbit_size"], ent["proof"]
            req(isinstance(idx, list) and len(idx) == m and all(is_int(b) and 0 <= b < 22 for b in idx)
                and idx == sorted(set(idx)), f"entry {ei} bad idx")
            orb = {tuple(sorted(bp[b] for b in idx)) for bp in bperms}
            req(is_int(sz) and sz == len(orb), f"entry {ei} orbit_size {sz} != {len(orb)}")
            canon = min(orb)
            req(canon not in seen_orbs, f"entry {ei} duplicate G432 orbit {idx}")
            seen_orbs.add(canon)
            sgr = [geo["bases"][b] for b in idx]
            st = verify_proof(geo, sgr, K, proof)
            tc[st["type"]] += 1; cc[st["type"]] += sz; tot_nodes += st["nodes"]
            tot_nG += st.get("nG", 0); max_gd = max(max_gd, st.get("max_g_depth", 0))
        return {"kind": kind, "m": m, "K": K, "min_lb": K + 1,
                "orbits": len(data["entries"]), "configs": sum(cc.values()),
                "types": dict(tc), "configs_by_type": dict(cc),
                "total_tree_nodes": tot_nodes, "total_G_splits": tot_nG,
                "max_g_depth": max_gd, "sec": round(time.time() - t0, 3)}

    elif kind == "e57_titov_hybrid_bundle_zsqrt3":
        req(set(data.keys()) == {"kind", "entries"}, "unexpected hybrid bundle keys")
        req(isinstance(data["entries"], list), "entries must be list")
        tgrp = geo["t_group"]
        seen_orbs = set()
        tc = Counter(); cc = Counter(); by_tag = Counter(); tot_nodes = 0; tot_nG = 0; max_gd = 0
        for ei, ent in enumerate(data["entries"]):
            req(isinstance(ent, dict) and set(ent.keys()) == {"tag", "bases", "titov", "orbit_size", "K", "proof"},
                f"hybrid entry {ei} bad keys")
            tag, bt, tt, sz, K, proof = ent["tag"], ent["bases"], ent["titov"], ent["orbit_size"], ent["K"], ent["proof"]
            req(isinstance(tag, str) and is_int(K) and K >= 1, f"hybrid entry {ei} bad tag/K")
            req(isinstance(bt, list) and all(is_int(b) and 0 <= b < 22 for b in bt) and bt == sorted(set(bt)),
                f"hybrid entry {ei} bad bases")
            req(isinstance(tt, list) and all(is_int(t) and 0 <= t < 12 for t in tt) and tt == sorted(set(tt)),
                f"hybrid entry {ei} bad titov")
            hm = len(bt) + len(tt)
            req(hm >= 1, "empty settings")
            if 7 <= hm <= 11:
                req(K == 44 // hm, f"hybrid entry {ei} K={K} != T({hm})={44 // hm}")
            orb = {(tuple(sorted(bp[b] for b in bt)), tuple(sorted(tp[t] for t in tt))) for bp, tp in tgrp}
            req(is_int(sz) and sz == len(orb), f"hybrid entry {ei} orbit_size {sz} != {len(orb)}")
            canon = min(orb)
            req(canon not in seen_orbs, f"hybrid entry {ei} duplicate Stab(Titov-12) orbit")
            seen_orbs.add(canon)
            sgr = [geo["bases"][b] for b in bt] + [geo["titov"][t] for t in tt]
            st = verify_proof(geo, sgr, K, proof)
            tc[st["type"]] += 1; cc[st["type"]] += sz; by_tag[tag] += sz; tot_nodes += st["nodes"]
            tot_nG += st.get("nG", 0); max_gd = max(max_gd, st.get("max_g_depth", 0))
        return {"kind": kind, "orbits": len(data["entries"]), "configs": sum(cc.values()),
                "types": dict(tc), "configs_by_tag": dict(by_tag),
                "total_tree_nodes": tot_nodes, "total_G_splits": tot_nG,
                "max_g_depth": max_gd, "sec": round(time.time() - t0, 3)}
    else:
        raise ValueError(f"unknown bundle kind: {kind}")


def run_selftest(geo, sample_empty, sample_clique, sample_tree, sample_voronoi):
    """Comprehensive hostile + boundary negative controls covering every proof type."""
    muts = []
    # Exact Sylvester boundary checks (must all reject singular PSD matrices)
    for nm, mat in [
        ("pd_m1_zero", [0, 1, 1, 0, 0, 0, 0, 0, 0]),
        ("pd_m2_zero_real", [1, 1, 1, 1, 0, 0, 0, 0, 0]),
        ("pd_m2_zero_cplx", [2, 2, 1, 1, 1, 0, 0, 0, 0]),
        ("pd_det_zero_diag", [1, 1, 0, 0, 0, 0, 0, 0, 0]),
        ("pd_det_zero_cplx", [4, 2, 2, 2, 0, 1, 1, 0, 0]),
    ]:
        if is_strictly_pd(mat):
            raise AssertionError(f"BOUNDARY FAILED: {nm}")
    assert is_strictly_pd([4, 2, 3, 2, 0, 1, 1, 0, 0])
    n_ok = 5

    if sample_empty is not None:
        sgr, K, pr = sample_empty
        p1 = copy.deepcopy(pr); p1["cuts"][0][1][0] -= 10**9; muts.append(("empty_cut_not_psd", sgr, K, p1))
        p2 = copy.deepcopy(pr); p2["cuts"][0][1][0] += 10**12; muts.append(("empty_M_not_pd", sgr, K, p2))
        p3 = copy.deepcopy(pr); p3["cuts"][0][1][0] = True; muts.append(("empty_bool_in_H", sgr, K, p3))
        p4 = copy.deepcopy(pr); p4["cuts"][0][1][0] = 1.0; muts.append(("empty_float_in_H", sgr, K, p4))
        p5 = copy.deepcopy(pr); p5["cuts"] = None; muts.append(("empty_none_cuts", sgr, K, p5))
        p6 = copy.deepcopy(pr); p6["extra"] = 1; muts.append(("empty_extra_key", sgr, K, p6))
        p7 = copy.deepcopy(pr); p7["cuts"] = [[p7["cuts"][0][0], [0]*9]]; muts.append(("empty_zero_H", sgr, K, p7))

    if sample_clique is not None:
        sgr, K, pr = sample_clique
        p1 = copy.deepcopy(pr); p1["words"][1] = list(p1["words"][0]); muts.append(("clq_dup_word", sgr, K, p1))
        p2 = copy.deepcopy(pr); p2["pairs"].pop(); muts.append(("clq_missing_pair", sgr, K, p2))
        p3 = copy.deepcopy(pr); p3["pairs"][0][2][0] -= 10**12; muts.append(("clq_pair_H_bad", sgr, K, p3))
        p4 = copy.deepcopy(pr); p4["pairs"][0][2][0] += 10**15; muts.append(("clq_pair_M_bad", sgr, K, p4))
        p5 = copy.deepcopy(pr); p5["K"] = K + 1; muts.append(("clq_wrong_K", sgr, K, p5))
        for p in pr["pairs"]:
            if p[3]:
                p6 = copy.deepcopy(pr)
                idx_p = pr["pairs"].index(p)
                p6["pairs"][idx_p][3][0][1] = 0; muts.append(("clq_zero_coeff", sgr, K, p6))
                p7 = copy.deepcopy(pr)
                p7["pairs"][idx_p][3].append(list(p7["pairs"][idx_p][3][0])); muts.append(("clq_dup_cut", sgr, K, p7))
                break

    if sample_tree is not None:
        sgr, K, pr = sample_tree
        p1 = copy.deepcopy(pr); p1["tree"] = ["P", 0]; muts.append(("tree_root_P", sgr, K, p1))
        p2 = copy.deepcopy(pr); p2["words"][1] = list(p2["words"][0]); muts.append(("tree_dup_word", sgr, K, p2))
        if pr["tree"][0] == "B":
            p3 = copy.deepcopy(pr); p3["tree"][2].pop(); muts.append(("tree_drop_child", sgr, K, p3))
        p4 = copy.deepcopy(pr); p4["prunes"].append([[0], [[-1, -1, 0, 0, 0, 0, 0, 0, 0]], []])
        muts.append(("tree_unreferenced_prune", sgr, K, p4))
        def _swap_first_P(nd, new_p):
            if nd[0] == "P": return new_p
            if nd[0] == "F": return ["F", nd[1], nd[2], _swap_first_P(nd[3], new_p)]
            if nd[0] == "G": return ["G", nd[1], _swap_first_P(nd[2], new_p), nd[3]]
            return ["B", nd[1], [_swap_first_P(nd[2][0], new_p)] + nd[2][1:]]
        p4b = copy.deepcopy(pr)
        p4b["prunes"][0] = [[0], [[-1, -1, 0, 0, 0, 0, 0, 0, 0]], []]
        p4b["tree"] = _swap_first_P(p4b["tree"], ["P", 0])
        muts.append(("tree_det_zero_prune", sgr, K, p4b))
        p5 = copy.deepcopy(pr)
        p5["prunes"][0] = [[0], [[-2, -2, -1, -1, -1, 0, 0, 0, 0]], []]
        p5["tree"] = _swap_first_P(p5["tree"], ["P", 0])
        muts.append(("tree_m2_zero_prune", sgr, K, p5))
        p6 = copy.deepcopy(pr); p6["prunes"][0][1][0][0] = False; muts.append(("tree_bool_H", sgr, K, p6))
        p7 = copy.deepcopy(pr); p7["sym_cuts"] = None; muts.append(("tree_none_sym", sgr, K, p7))
        # Non-injective matching test: 2-bin prune cannot match 1 bin
        req(not match_subseteq([3, 3], (1,)), "non-injective match accepted")
        req(not match_subseteq([1, 1], (1, 2)), "non-injective match 2 accepted")
        n_ok += 2
        if pr["tree"][0] == "B" and len(pr["tree"][2]) == 1 and pr["tree"][2][0][0] == "B":
            p8 = copy.deepcopy(pr); bn = p8["tree"][2][0]
            p8["tree"][2][0] = ["F", bn[1], 0, bn[2][0]]
            muts.append(("tree_forged_F", sgr, K, p8))
        p9 = copy.deepcopy(pr); p9["type"] = "bogus"; muts.append(("tree_bad_type", sgr, K, p9))

    if sample_voronoi is not None:
        sgr, K, pr = sample_voronoi
        p1 = copy.deepcopy(pr); p1["sym_cuts"][0][1] += 1; muts.append(("vor_bad_div", sgr, K, p1))
        p2 = copy.deepcopy(pr); p2["sym_cuts"][0][2][0] += 1; muts.append(("vor_bad_H", sgr, K, p2))
        # Find a g_idx NOT preserving sgr
        sset = {frozenset(s) for s in sgr}
        bad_g = next(gi for gi, rp in enumerate(geo["g_rperms"])
                     if not all(frozenset(rp[r] for r in s) in sset for s in sgr))
        p3 = copy.deepcopy(pr); p3["sym_cuts"][0][0] = bad_g; muts.append(("vor_non_stab_g", sgr, K, p3))
        p4 = copy.deepcopy(pr); del p4["voronoi_F"]; muts.append(("vor_missing_F", sgr, K, p4))

    # Dedicated exact G-split positive sanity + 18 hostile G-split / empty-mask / K-target controls
    syn_sgr = [geo["bases"][b] for b in range(8)]
    syn_w = [[0] * 8]
    # Note L = [1, -1, 0, ...] with global cut H_cut = [0, 0, 0,...]? Use empty mask mk=0 via direct H_left/H_right:
    # For positive control: empty mask [] is valid with Tr(L G)>=0 on left: L=[1,-1,0,...], need M = -H_base - L PD.
    # Use cut-free negative test on valid G-split: left uses L=[1,1,1,...], right uses -L=[-1,-1,-1,...] -> right is empty!
    syn_g_base = {
        "type": "tree", "K": 5, "words": syn_w,
        "cuts": [[syn_w[0], [1, 1, 1, 0, 0, 0, 0, 0, 0]]],  # valid cut: I_3 is PSD on all planes
        "prunes": [
            [[], [], []],  # M_base = 0; on right branch with -L = [-1,-1,-1,0...], M = -(-L) = I_3 > 0!
        ],
        "tree": ["G", [1, 1, 1, 0, 0, 0, 0, 0, 0], ["P", 0, [[0, 1]]], ["P", 0, [[0, 1]]]],
    }
    # Left branch of syn_g_base has M = -L = -I_3 (NOT PD) -> MUST reject!
    muts.append(("gsplit_wrong_sign_left", syn_sgr, 5, copy.deepcopy(syn_g_base)))
    # Now build valid positive control: L = [1, 1, 1, ...], right uses -L -> M = I_3 > 0; left needs another G-split with -I_3!
    # Even better: test opposite-sign pair explicitly: G(L=[1,1,1,...], G(L2=[-1,-1,-1,...], P_empty(g1), P_empty(g0+g1)), P_empty(g0))
    # Left of L1 has +I, left of L2 has -I -> M = -(-I) = I > 0; right of L2 has +I (invalid!). Wait: real tautology:
    # To test both branches pass cleanly, branch L=[2,-1,-1,0...] with H_cut not needed if empty_mask:
    # Actually at root (no word constraint), no valid proof can close W(syn_sgr) since I/3 in W(syn_sgr)!
    # That's a GOOD sanity check — soundness means NO G-split closes a nonempty W without real word prunes!
    # So build a sound positive G-split using `sample_tree` if present: wrap sample_tree inside G([1,-1,0,...], T, T)!
    if sample_tree is not None:
        tsgr, tK, tpr = sample_tree
        def _shift_g_up(nd):
            tg = nd[0]
            if tg == "P":
                return (["P", nd[1], [[gi + 1, gc] for gi, gc in nd[2]]] if len(nd) == 3 else list(nd))
            if tg == "G":
                return ["G", list(nd[1]), _shift_g_up(nd[2]), _shift_g_up(nd[3])]
            if tg == "F":
                return ["F", nd[1], nd[2], _shift_g_up(nd[3])]
            return ["B", nd[1], [_shift_g_up(ch) for ch in nd[2]]]
        sh_tree = _shift_g_up(tpr["tree"])
        pg_ok = copy.deepcopy(tpr)
        pg_ok["tree"] = ["G", [1, -1, 0, 0, 0, 0, 0, 0, 0], copy.deepcopy(sh_tree), copy.deepcopy(sh_tree)]
        st_ok = verify_proof(geo, tsgr, tK, pg_ok)
        req(st_ok["nG"] >= 1 and st_ok["max_g_depth"] >= 1, "positive G-split sanity failed")
        # Also test positive opposite-sign gp usage with tiny margin! Add L=[1,-1,0,...] subtracted on left, added on right:
        # Left uses [-L] added to base_M -> wait: base_M - gc*(+L) > 0; construct prune with base_M = [2,0,1,...] ->
        # on left (+L=[1,-1,0,...]) M = [1,1,1,...] > 0; on right (-L=[-1,1,0,...]) M = [3,-1,1,...] NOT PD!
        # Using mk=0? Just mutate syn_g_base for every hostile G-split violation:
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
        pb_len = copy.deepcopy(pg_ok); pb_len["tree"] = ["G", [1, -1, 0, 0, 0, 0, 0, 0, 0], pg_ok["tree"][2]]
        muts.append(("gsplit_missing_right", tsgr, tK, pb_len))
        pb_len5 = copy.deepcopy(pg_ok); pb_len5["tree"].append(pg_ok["tree"][2])
        muts.append(("gsplit_extra_child", tsgr, tK, pb_len5))
        # Empty right child closed via right=-L where L=[1,1,1,...] (valid on right!), then flip L -> [-1,-1,-1,...] (invalid on right!)
        pr_right_ok = copy.deepcopy(tpr)
        eid = len(pr_right_ok["prunes"])
        pr_right_ok["prunes"].append([[], [], []])
        pr_right_ok["tree"] = ["G", [1, 1, 1, 0, 0, 0, 0, 0, 0], copy.deepcopy(sh_tree), ["P", eid, [[0, 1]]]]
        verify_proof(geo, tsgr, tK, pr_right_ok)  # POSITIVE: right has -L = -I -> M = I > 0!
        pr_right_flip = copy.deepcopy(pr_right_ok)
        pr_right_flip["tree"][1] = [-1, -1, -1, 0, 0, 0, 0, 0, 0]
        muts.append(("gsplit_wrong_sign_right", tsgr, tK, pr_right_flip))
        # Positive left empty branch: L = [-1,-1,-1,...], left has +L = -I -> M = I > 0!
        pr_left_ok = copy.deepcopy(tpr)
        pr_left_ok["prunes"].append([[], [], []])
        pr_left_ok["tree"] = ["G", [-1, -1, -1, 0, 0, 0, 0, 0, 0], ["P", eid, [[0, 1]]], copy.deepcopy(sh_tree)]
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
            pb = copy.deepcopy(pr_right_ok)
            pb["tree"][3] = ["P", eid, bad_gp]
            muts.append((nm, tsgr, tK, pb))
        pb_root_gp = copy.deepcopy(pr_right_ok)
        pb_root_gp["tree"] = ["P", eid, [[0, 1]]]
        muts.append(("gsplit_gp_at_root", tsgr, tK, pb_root_gp))
        pb_em_hs = copy.deepcopy(pr_right_ok)
        pb_em_hs["prunes"][eid] = [[], [[-1, -1, -1, 0, 0, 0, 0, 0, 0]], []]
        muts.append(("gsplit_empty_mask_Hs_mismatch", tsgr, tK, pb_em_hs))
        pb_em_nopd = copy.deepcopy(pr_right_ok)
        pb_em_nopd["tree"][1] = [1, 0, 0, 0, 0, 0, 0, 0, 0]
        muts.append(("gsplit_empty_mask_not_pd", tsgr, tK, pb_em_nopd))

    # Bundle-level K != T(m) check
    for bad_m, bad_K in [(8, 6), (9, 5), (10, 5), (11, 5), (7, 7)]:
        try:
            verify_bundle(geo, {"kind": "e57_all_state_bundle_zsqrt3", "m": bad_m, "K": bad_K, "tier": "t", "entries": []})
        except ValueError:
            n_ok += 1
            continue
        raise AssertionError(f"NEGATIVE CONTROL FAILED: accepted m={bad_m}, K={bad_K}")

    for nm, sgr, K, bad in muts:
        try:
            verify_proof(geo, sgr, K, bad)
        except ValueError:
            n_ok += 1
            continue
        raise AssertionError(f"NEGATIVE CONTROL FAILED: accepted '{nm}'")
    return n_ok


def main():
    if not __debug__:
        raise SystemExit("Run with assertions enabled (omit -O).")
    args = sys.argv[1:]
    do_st = "--selftest" in args
    paths = [a for a in args if a != "--selftest"]
    req(len(paths) >= 1, "supply at least one bundle path")
    t_g = time.time()
    geo = build_global_geometry()
    print(f"GEOM OK: 57 rays, 22 bases, 489 lines, 12 Titov POVMs (exact I_3), G432=432, Stab(T12)=108 ({time.time()-t_g:.2f}s)")

    s_emp = s_clq = s_tree = s_vor = None
    for p in paths:
        data = load_json_any(p)
        res = verify_bundle(geo, data)
        print(f"OK {Path(p).name}: {json.dumps(res)}")
        if do_st:
            for ent in data["entries"]:
                pr = ent["proof"]
                if data["kind"] == "e57_all_state_bundle_zsqrt3":
                    sgr = [geo["bases"][b] for b in ent["idx"]]; K = data["K"]
                else:
                    sgr = [geo["bases"][b] for b in ent["bases"]] + [geo["titov"][t] for t in ent["titov"]]; K = ent["K"]
                if pr["type"] == "empty_W" and s_emp is None:
                    s_emp = (sgr, K, pr)
                elif pr["type"] == "clique" and s_clq is None:
                    s_clq = (sgr, K, pr)
                elif pr["type"] == "tree" and s_tree is None:
                    s_tree = (sgr, K, pr)
                if "sym_cuts" in pr and s_vor is None:
                    s_vor = (sgr, K, pr)
    if do_st:
        n_rej = run_selftest(geo, s_emp, s_clq, s_tree, s_vor)
        print(f"SELFTEST OK: {n_rej}/{n_rej} hostile & boundary negative controls rejected.")


if __name__ == "__main__":
    main()
