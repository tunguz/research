#!/usr/bin/env python3
"""Standalone exact verifier (Python 3.9+ standard library ONLY, ZERO repo or
third-party imports, pure exact integer arithmetic in Z[sqrt(2)] and Z, zero
floats) for Round 8 real-algebraic all-state certificate bundles over Q(sqrt(2))
(including pure-Z sets such as Conway-Kochen-31 and real2 as b = 0 special cases).

Mathematical soundness over ALL COMPLEX two-qutrit states and ALL finite complex
opposing POVMs:
  Let party A measure m fixed real rank-one orthonormal bases (or weighted rank-one
  POVMs) S_0, ..., S_{m-1} with rays in Z[sqrt(2)]^3 \\ {0}; exact completeness
  sum_o w_{x,o} (r_{x,o} r_{x,o}^T) / ||r_{x,o}||^2 = I_3 is verified in exact
  Q(sqrt(2)) arithmetic using integer rationalization (a + b sqrt(2))^{-1} =
  (a - b sqrt(2)) / (a^2 - 2 b^2).
  For ANY shared complex two-qutrit state rho >= 0 (pure or mixed, any Schmidt
  rank <= 3, including rank-deficient marginals) and ANY K arbitrary finite
  complex opposing POVMs {E_{y,b}}, set steered operators
    F_{y,b} = Tr_B((I x E_{y,b}) rho) >= 0,   sum_b F_{y,b} = rho_A =: G >= 0,
  with Tr(G) = 1. Taking entrywise real parts
    R_{y,b} = (F_{y,b} + overline{F_{y,b}}) / 2 = Re(F_{y,b})
  yields real symmetric PSD operators summing to G_R = Re(rho_A) >= 0 (Tr G_R = 1).
  For every real ray a in R^3, since Im(F_{y,b}) is real skew-symmetric,
    a^T F_{y,b} a = a^T R_{y,b} a = 0.
  Hence ruling out K real symmetric PSD covers of all real symmetric G_R >= 0
  (Tr G_R = 1) proves NO zero-error game exists over ALL complex states and ALL
  arbitrary finite complex POVMs.

  Dual witnesses H are encoded as pure integer 6-tuples [h00, h11, h22, h01, h02, h12]
  in Z^6 (representing symmetric 3x3 real integer matrices). Quadratic and bilinear
  forms u^T H u, u^T H v are evaluated exactly in Z[sqrt(2)] with exact integer
  Pell-safe sign predicates (zero floats). Strict positive definiteness of
  M = -(sum H_t + sum c_k L_k + sum g_q S_q) in Z^6 is verified by exact integer
  Sylvester principal minors (m00 > 0, det2 > 0, det3 > 0).

  Supports proof types `empty_W`, `clique`, and `tree` (B/F/P and arbitrary-depth
  tautological Hermitian/symmetric halfspace splits `["G", L_z6, left, right]`
  with nonzero L_z6 in Z^6 and exact opposite sign -L_z6 on `right`, empty-mask
  P leaves, and strict rejection of unreferenced prunes). Enforces explicit
  K == floor(44 / m) for 4 <= m <= 11 (proving min >= K + 1, m*(K + 1) >= 45).

Run with assertions enabled (omit -O and unset PYTHONOPTIMIZE):
  python3 -B verify_zsqrt2_r8.py [--selftest] certs/flagships_zsqrt2_r8.json.gz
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

Z0 = (0, 0)


def req(cond, msg):
    if not cond:
        raise ValueError(msg)


def is_int(x):
    return type(x) is int  # strictly excludes bool, float, None


def is_z6(h):
    return isinstance(h, list) and len(h) == 6 and all(is_int(x) for x in h)


def is_z2_elem(x):
    return isinstance(x, list) and len(x) == 2 and is_int(x[0]) and is_int(x[1])


def is_z2_vec(v):
    return isinstance(v, list) and len(v) == 3 and all(is_z2_elem(c) for c in v)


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


# ---- Exact Z[sqrt(2)] arithmetic: (a, b) <-> a + b * sqrt(2) ----
def z2_add(x, y):
    return (x[0] + y[0], x[1] + y[1])


def z2_sub(x, y):
    return (x[0] - y[0], x[1] - y[1])


def z2_mul(x, y):
    return (x[0] * y[0] + 2 * x[1] * y[1], x[0] * y[1] + x[1] * y[0])


def z2_ge0(x):
    """Exact a + b * sqrt(2) >= 0 (pure arbitrary-precision integers)."""
    a, b = x
    if a >= 0:
        return True if b >= 0 else (a * a >= 2 * b * b)
    return False if b <= 0 else (2 * b * b >= a * a)


def z2_gt0(x):
    """Exact a + b * sqrt(2) > 0 (since sqrt(2) is irrational, a^2 != 2*b^2 for nonzero)."""
    a, b = x
    if a == 0 and b == 0:
        return False
    if a >= 0:
        return True if b >= 0 else (a * a > 2 * b * b)
    return False if b <= 0 else (2 * b * b > a * a)


def z2_inv_frac(x):
    """Exact (a + b sqrt(2))^{-1} as (Fraction, Fraction) in Q(sqrt(2))."""
    a, b = x
    denom = a * a - 2 * b * b
    req(denom != 0, "division by zero in Q(sqrt(2))")
    return (Fraction(a, denom), Fraction(-b, denom))


def v_dot(u, v):
    return z2_add(z2_add(z2_mul(u[0], v[0]), z2_mul(u[1], v[1])), z2_mul(u[2], v[2]))


def v_cross(u, v):
    return (
        z2_sub(z2_mul(u[1], v[2]), z2_mul(u[2], v[1])),
        z2_sub(z2_mul(u[2], v[0]), z2_mul(u[0], v[2])),
        z2_sub(z2_mul(u[0], v[1]), z2_mul(u[1], v[0])),
    )


def v_is_zero(v):
    return v[0] == Z0 and v[1] == Z0 and v[2] == Z0


def v_parallel(u, v):
    return v_is_zero(v_cross(u, v))


def v_gcd_reduce(v):
    g = 0
    for a, b in v:
        g = math.gcd(g, math.gcd(abs(a), abs(b)))
    return tuple((a // g, b // g) for a, b in v) if g > 1 else v


def quad_z2(u, h):
    """Exact (a, b) = u^T H u in Z[sqrt(2)] for H = [h00, h11, h22, h01, h02, h12] in Z^6."""
    u0, u1, u2 = u
    p00 = z2_mul(u0, u0); p11 = z2_mul(u1, u1); p22 = z2_mul(u2, u2)
    p01 = z2_mul(u0, u1); p02 = z2_mul(u0, u2); p12 = z2_mul(u1, u2)
    h0, h1, h2, h3, h4, h5 = h
    return (
        h0*p00[0] + h1*p11[0] + h2*p22[0] + 2*(h3*p01[0] + h4*p02[0] + h5*p12[0]),
        h0*p00[1] + h1*p11[1] + h2*p22[1] + 2*(h3*p01[1] + h4*p02[1] + h5*p12[1]),
    )


def quad_coeffs6(u):
    """Precompute exact 6 Z[sqrt(2)] pairs for fast u^T H u = sum c_k h_k."""
    u0, u1, u2 = u
    p00 = z2_mul(u0, u0); p11 = z2_mul(u1, u1); p22 = z2_mul(u2, u2)
    p01 = z2_mul(u0, u1); p02 = z2_mul(u0, u2); p12 = z2_mul(u1, u2)
    return (
        (p00[0], p11[0], p22[0], 2*p01[0], 2*p02[0], 2*p12[0]),
        (p00[1], p11[1], p22[1], 2*p01[1], 2*p02[1], 2*p12[1]),
    )


def bilin_coeffs6(u, v):
    """Precompute exact 6 Z[sqrt(2)] pairs for fast u^T H v = sum c_k h_k."""
    d0 = z2_mul(u[0], v[0]); d1 = z2_mul(u[1], v[1]); d2 = z2_mul(u[2], v[2])
    s01 = z2_add(z2_mul(u[0], v[1]), z2_mul(u[1], v[0]))
    s02 = z2_add(z2_mul(u[0], v[2]), z2_mul(u[2], v[0]))
    s12 = z2_add(z2_mul(u[1], v[2]), z2_mul(u[2], v[1]))
    return (
        (d0[0], d1[0], d2[0], s01[0], s02[0], s12[0]),
        (d0[1], d1[1], d2[1], s01[1], s02[1], s12[1]),
    )


def dot6_z2(ca, cb, h):
    h0, h1, h2, h3, h4, h5 = h
    return (
        ca[0]*h0 + ca[1]*h1 + ca[2]*h2 + ca[3]*h3 + ca[4]*h4 + ca[5]*h5,
        cb[0]*h0 + cb[1]*h1 + cb[2]*h2 + cb[3]*h3 + cb[4]*h4 + cb[5]*h5,
    )


def psd_plane_z2(pinfo, h):
    qua, qub, qva, qvb, qca, qcb = pinfo
    a = dot6_z2(qua, qub, h)
    if not z2_ge0(a):
        return False
    b = dot6_z2(qva, qvb, h)
    if not z2_ge0(b):
        return False
    c = dot6_z2(qca, qcb, h)
    return z2_ge0(z2_sub(z2_mul(a, b), z2_mul(c, c)))


def is_strictly_pd_sylvester(m):
    """Exact pure-integer Sylvester criterion for real symmetric 3x3 M > 0."""
    m00, m11, m22, m01, m02, m12 = m
    if m00 <= 0:
        return False
    if m00 * m11 - m01 * m01 <= 0:
        return False
    det = (m00 * (m11 * m22 - m12 * m12)
           - m01 * (m01 * m22 - m12 * m02)
           + m02 * (m01 * m12 - m11 * m02))
    return det > 0


def build_local_geometry(settings_raw, weights_raw=None, need_lines=True):
    """Parse & verify exact Q(sqrt(2)) completeness of m rank-one settings.
    Returns (distinct_rays, settings_ridx, lines_q, lines_inc, planes_q)."""
    req(isinstance(settings_raw, list) and len(settings_raw) >= 1, "settings must be nonempty list")
    if weights_raw is not None:
        req(isinstance(weights_raw, list) and len(weights_raw) == len(settings_raw), "weights len mismatch")
    distinct = []
    settings_ridx = []
    for si, s in enumerate(settings_raw):
        req(isinstance(s, list) and len(s) >= 3, f"setting {si} needs >= 3 outcomes")
        vecs = []
        ridxs = []
        for oi, raw in enumerate(s):
            req(is_z2_vec(raw), f"setting {si} outcome {oi} bad Z[sqrt(2)]^3 vec")
            v = v_gcd_reduce(tuple((c[0], c[1]) for c in raw))
            req(not v_is_zero(v), f"setting {si} outcome {oi} zero vector")
            vecs.append(v)
            hit = next((k for k, r in enumerate(distinct) if v_parallel(v, r)), None)
            if hit is None:
                hit = len(distinct)
                distinct.append(v)
            ridxs.append(hit)
        req(len(set(ridxs)) == len(ridxs), f"setting {si} has duplicate parallel outcome rays")
        if weights_raw is None:
            # Must be a 3-outcome orthonormal basis
            req(len(vecs) == 3, f"setting {si} without weights must have 3 outcomes")
            for a, b in ((0, 1), (0, 2), (1, 2)):
                req(v_dot(vecs[a], vecs[b]) == Z0, f"setting {si} not orthogonal ({a},{b})")
            wts = [Fraction(1)] * 3
        else:
            ws = weights_raw[si]
            req(isinstance(ws, list) and len(ws) == len(vecs), f"setting {si} weight count mismatch")
            wts = []
            for oi, wp in enumerate(ws):
                req(isinstance(wp, list) and len(wp) == 2 and is_int(wp[0]) and is_int(wp[1])
                    and wp[0] > 0 and wp[1] > 0, f"setting {si} bad rational weight {oi}")
                wts.append(Fraction(wp[0], wp[1]))
        # Exact completeness check over Q(sqrt(2)): sum w_o (v_o v_o^T) / ||v_o||^2 == I_3
        for r_i in range(3):
            for c_i in range(r_i, 3):
                sa = Fraction(0); sb = Fraction(0)
                for wt, v in zip(wts, vecs):
                    n2 = v_dot(v, v)
                    req(z2_gt0(n2), "nonpositive norm^2")
                    ia, ib = z2_inv_frac(n2)
                    pa, pb = z2_mul(v[r_i], v[c_i])
                    sa += wt * (pa * ia + 2 * pb * ib)
                    sb += wt * (pa * ib + pb * ia)
                req(sa == (1 if r_i == c_i else 0) and sb == 0,
                    f"setting {si} fails exact Q(sqrt(2)) completeness at ({r_i},{c_i})")
        settings_ridx.append(tuple(ridxs))

    nr = len(distinct)
    axes = (((1, 0), Z0, Z0), (Z0, (1, 0), Z0), (Z0, Z0, (1, 0)))
    planes_q = []
    for r in distinct:
        cands = [v_gcd_reduce(v_cross(r, ax)) for ax in axes if not v_is_zero(v_cross(r, ax))]
        u, v = next((a, b) for a, b in itertools.combinations(cands, 2) if not v_parallel(a, b))
        req(v_dot(r, u) == Z0 and v_dot(r, v) == Z0 and not v_parallel(u, v), "bad plane basis")
        qua, qub = quad_coeffs6(u)
        qva, qvb = quad_coeffs6(v)
        qca, qcb = bilin_coeffs6(u, v)
        planes_q.append((qua, qub, qva, qvb, qca, qcb))

    lines_z = []
    lines_q = []
    lines_inc = []
    if need_lines:
        for i in range(nr):
            ri = distinct[i]
            for j in range(i + 1, nr):
                u = v_gcd_reduce(v_cross(ri, distinct[j]))
                req(not v_is_zero(u), "parallel distinct rays")
                if not any(v_parallel(u, p) for p in lines_z):
                    lines_z.append(u)
                    lines_q.append(quad_coeffs6(u))
                    bm = 0
                    for k, rk in enumerate(distinct):
                        if v_dot(u, rk) == Z0:
                            bm |= 1 << k
                    req(bin(bm).count("1") >= 2, "line < 2 incidences")
                    lines_inc.append(bm)
    return distinct, settings_ridx, lines_q, lines_inc, planes_q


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


def check_valid_word(w, settings_ridx):
    req(isinstance(w, list) and len(w) == len(settings_ridx), "bad word len")
    for o, s in zip(w, settings_ridx):
        req(is_int(o) and 0 <= o < len(s), "bad word outcome")


def check_H_on_mask_cached(hi, mk, lines_q, planes_q, nl, nr, h_ok_cache):
    req(is_z6(hi), "H must be 6 ints")
    req(is_int(mk) and 0 <= mk < (1 << (nl + nr)), "mask out of range")
    ht = tuple(hi)
    known = h_ok_cache.get(ht, 0)
    rem = mk & ~known
    if rem == 0:
        return True
    x = rem & ((1 << nl) - 1)
    while x:
        lb = x & -x
        qa, qb = lines_q[lb.bit_length() - 1]
        if not z2_ge0(dot6_z2(qa, qb, hi)):
            return False
        x ^= lb
    x = rem >> nl
    while x:
        lb = x & -x
        if not psd_plane_z2(planes_q[lb.bit_length() - 1], hi):
            return False
        x ^= lb
    h_ok_cache[ht] = known | rem
    return True


def verify_proof(geo, expected_K, proof):
    distinct, settings_ridx, lines_q, lines_inc, planes_q = geo
    nr = len(distinct); nl = len(lines_q)
    req(isinstance(proof, dict) and "type" in proof, "proof must be dict with type")
    ptype = proof["type"]

    if ptype == "empty_W":
        req(set(proof.keys()) == {"type", "cuts"}, f"unexpected empty_W keys: {sorted(proof.keys())}")
        cuts = proof["cuts"]
        req(isinstance(cuts, list) and len(cuts) >= 1, "empty_W requires >= 1 cut")
        M = [0] * 6
        for ci, item in enumerate(cuts):
            req(isinstance(item, list) and len(item) == 2, f"bad cut {ci}")
            w, hi = item
            check_valid_word(w, settings_ridx)
            req(is_z6(hi), f"bad cut H {ci}")
            for o, s in zip(w, settings_ridx):
                req(psd_plane_z2(planes_q[s[o]], hi), f"empty_W cut {ci} not PSD on plane")
            for k in range(6):
                M[k] -= hi[k]
        req(is_strictly_pd_sylvester(M), "empty_W -sum H_j not strictly PD")
        return {"type": "empty_W", "n_cuts": len(cuts), "nodes": 0, "nG": 0, "max_g_depth": 0}

    elif ptype == "clique":
        req(set(proof.keys()) == {"type", "K", "words", "cuts", "pairs"},
            f"unexpected clique keys: {sorted(proof.keys())}")
        K = proof["K"]
        req(is_int(K) and K == expected_K and K >= 1, f"bad clique K={K}")
        words = proof["words"]
        req(isinstance(words, list) and len(words) == K + 1, "clique needs K+1 words")
        seen_w = set(); rmasks = []
        for w in words:
            check_valid_word(w, settings_ridx)
            tw = tuple(w)
            req(tw not in seen_w, "duplicate clique word")
            seen_w.add(tw)
            rm = 0
            for o, s in zip(tw, settings_ridx):
                rm |= 1 << s[o]
            rmasks.append(rm)
        cuts = proof["cuts"]
        req(isinstance(cuts, list), "cuts must be list")
        cut_H = []
        for ci, item in enumerate(cuts):
            req(isinstance(item, list) and len(item) == 2, f"bad cut {ci}")
            w, hi = item
            check_valid_word(w, settings_ridx)
            req(is_z6(hi), f"bad cut H {ci}")
            for o, s in zip(w, settings_ridx):
                req(psd_plane_z2(planes_q[s[o]], hi), f"cut {ci} not PSD on plane")
            cut_H.append(hi)
        pairs = proof["pairs"]
        need_p = (K + 1) * K // 2
        req(isinstance(pairs, list) and len(pairs) == need_p, f"clique needs {need_p} pairs")
        seen_p = set()
        for item in pairs:
            req(isinstance(item, list) and len(item) == 4, "bad clique pair shape")
            i, j, hi, cp = item
            req(is_int(i) and is_int(j) and 0 <= i < j < K + 1 and (i, j) not in seen_p, "bad pair idx")
            seen_p.add((i, j))
            req(is_z6(hi), "bad pair H")
            ri, rj = rmasks[i], rmasks[j]
            for (qa, qb), inc in zip(lines_q, lines_inc):
                if (inc & ri) and (inc & rj):
                    req(z2_ge0(dot6_z2(qa, qb, hi)), f"pair ({i},{j}) line < 0")
            shared = ri & rj
            while shared:
                lb = shared & -shared
                req(psd_plane_z2(planes_q[lb.bit_length() - 1], hi), f"pair ({i},{j}) plane not PSD")
                shared ^= lb
            M = [-hi[k] for k in range(6)]
            req(isinstance(cp, list), "bad pair cuts")
            seen_c = set()
            for pc in cp:
                req(isinstance(pc, list) and len(pc) == 2, "bad cut ref")
                ci, cc = pc
                req(is_int(ci) and 0 <= ci < len(cut_H) and ci not in seen_c, "bad cut idx")
                req(is_int(cc) and cc > 0, "non-positive cut coeff")
                seen_c.add(ci)
                ch = cut_H[ci]
                for k in range(6):
                    M[k] -= cc * ch[k]
            req(is_strictly_pd_sylvester(M), f"pair ({i},{j}) M not strictly PD")
        return {"type": "clique", "n_cuts": len(cuts), "n_pairs": need_p, "nodes": 0, "nG": 0, "max_g_depth": 0}

    elif ptype == "tree":
        req(set(proof.keys()) == {"type", "K", "words", "cuts", "prunes", "tree"},
            f"unexpected tree keys: {sorted(proof.keys())}")
        K = proof["K"]
        req(is_int(K) and K == expected_K and K >= 1, f"bad tree K={K}")
        words = proof["words"]
        req(isinstance(words, list) and len(words) >= 1, "empty words")
        seen_w = set(); w_elig = []
        for w in words:
            check_valid_word(w, settings_ridx)
            tw = tuple(w)
            req(tw not in seen_w, "duplicate test word")
            seen_w.add(tw)
            rm = 0
            for o, s in zip(tw, settings_ridx):
                rm |= 1 << s[o]
            em = rm << nl
            for li, inc in enumerate(lines_inc):
                if inc & rm:
                    em |= 1 << li
            w_elig.append(em)
        cuts = proof["cuts"]
        req(isinstance(cuts, list), "cuts must be list")
        cut_H = []
        for ci, item in enumerate(cuts):
            req(isinstance(item, list) and len(item) == 2, f"bad cut {ci}")
            w, hi = item
            check_valid_word(w, settings_ridx)
            req(is_z6(hi), f"bad cut H {ci}")
            for o, s in zip(w, settings_ridx):
                req(psd_plane_z2(planes_q[s[o]], hi), f"cut {ci} not PSD on plane")
            cut_H.append(hi)
        prunes = proof["prunes"]
        req(isinstance(prunes, list) and len(prunes) >= 1, "empty prunes")
        pmasks = []; base_M = []; base_pd_ok = {}; h_ok_cache = {}
        for pid, p in enumerate(prunes):
            req(isinstance(p, list) and len(p) == 3, f"prune {pid} bad shape")
            masks, Hs, cp = p
            req(isinstance(masks, list) and 0 <= len(masks) <= K, f"prune {pid} bad masks len")
            req(isinstance(Hs, list) and len(Hs) == len(masks), f"prune {pid} Hs mismatch")
            req(isinstance(cp, list), f"prune {pid} bad cuts")
            M = [0] * 6
            for mk, hi in zip(masks, Hs):
                req(check_H_on_mask_cached(hi, mk, lines_q, planes_q, nl, nr, h_ok_cache),
                    f"prune {pid} H not in C(mask)^*")
                for k in range(6):
                    M[k] -= hi[k]
            seen_c = set()
            for pc in cp:
                req(isinstance(pc, list) and len(pc) == 2, f"prune {pid} bad cut pair")
                ci, cc = pc
                req(is_int(ci) and 0 <= ci < len(cut_H) and ci not in seen_c, f"prune {pid} bad cut idx")
                req(is_int(cc) and cc > 0, f"prune {pid} bad cut coeff")
                seen_c.add(ci)
                ch = cut_H[ci]
                for k in range(6):
                    M[k] -= cc * ch[k]
            pmasks.append(masks); base_M.append(M)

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
                pid = node[1]; used_pids.add(pid)
                pm = pmasks[pid]
                if len(pm) >= 1:
                    req(len(bins) >= 1 and match_subseteq(pm, bins), f"P {pid} match fail")
                else:
                    nP_empty += 1
                if len(node) == 2:
                    if pid not in base_pd_ok:
                        req(is_strictly_pd_sylvester(base_M[pid]), f"prune {pid} M not strictly PD")
                        base_pd_ok[pid] = True
                else:
                    gp = node[2]
                    req(isinstance(gp, list) and len(gp) >= 1, f"P {pid} gp must be nonempty list")
                    ng_cur = len(g_stack)
                    M = list(base_M[pid]); seen_g = set()
                    for gitem in gp:
                        req(isinstance(gitem, list) and len(gitem) == 2, f"P {pid} bad gp item")
                        gi, gc = gitem
                        req(is_int(gi) and 0 <= gi < ng_cur and gi not in seen_g, f"P {pid} bad gp idx")
                        req(is_int(gc) and gc > 0, f"P {pid} bad gp coeff")
                        seen_g.add(gi)
                        gh = g_stack[gi]
                        for k in range(6):
                            M[k] -= gc * gh[k]
                    req(is_strictly_pd_sylvester(M), f"P {pid} M with g_cuts not strictly PD")
                    nP_gp += 1
                nP += 1
            elif tag == "G":
                req(len(node) == 4, "bad G node len")
                _, L_z6, left_sub, right_sub = node
                req(is_z6(L_z6) and any(x != 0 for x in L_z6), "G node requires nonzero Z^6 L")
                neg_L = [-x for x in L_z6]
                max_gd = max(max_gd, len(g_stack) + 1)
                stk.append((right_sub, placed, bins, g_stack + (neg_L,)))
                stk.append((left_sub, placed, bins, g_stack + (L_z6,)))
                nG += 1
            elif tag == "F":
                req(len(node) == 4, "bad F node len")
                _, wi, r, sub = node
                req(is_int(wi) and 0 <= wi < nw and not ((placed >> wi) & 1), "bad F word")
                req(is_int(r) and 0 <= r < len(bins), "bad F bin")
                req((bins[r] & ~w_elig[wi]) == 0, "invalid F subset")
                nF += 1; stk.append((sub, placed | (1 << wi), bins, g_stack))
            elif tag == "B":
                req(len(node) == 3 and isinstance(node[2], list), "bad B node")
                _, wi, subs = node
                req(is_int(wi) and 0 <= wi < nw and not ((placed >> wi) & 1), "bad B word")
                nb = len(bins)
                req(len(subs) == nb + (1 if nb < K else 0), "bad B child count")
                ew = w_elig[wi]; np_m = placed | (1 << wi)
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


def verify_bundle(data, global_names=None):
    req(isinstance(data, dict) and set(data.keys()) == {"kind", "entries"},
        "bundle must have exact keys {'kind', 'entries'}")
    req(data["kind"] == "real_zsqrt2_all_state_bundle_r8", f"bad kind: {data['kind']!r}")
    entries = data["entries"]
    req(isinstance(entries, list), "entries must be list")
    t0 = time.time()
    seen_local = set(); tc = Counter()
    tot_nodes = tot_nG = tot_ep = max_gd = 0
    for ei, ent in enumerate(entries):
        base_keys = {"name", "library", "m", "K", "settings_z2", "proof"}
        req(isinstance(ent, dict) and set(ent.keys()) in (base_keys, base_keys | {"weights"}),
            f"entry {ei} bad keys: {sorted(ent.keys()) if isinstance(ent, dict) else type(ent)}")
        nm, lib, m, K = ent["name"], ent["library"], ent["m"], ent["K"]
        req(isinstance(nm, str) and len(nm) >= 1 and isinstance(lib, str) and len(lib) >= 1, "bad name/lib")
        req(nm not in seen_local, f"duplicate entry name within shard: {nm}")
        seen_local.add(nm)
        if global_names is not None:
            req(nm not in global_names, f"duplicate entry name across shards: {nm}")
            global_names.add(nm)
        req(is_int(m) and 4 <= m <= 11 and len(ent["settings_z2"]) == m, f"entry {nm} bad m={m}")
        req(is_int(K) and K == 44 // m, f"entry {nm} K={K} != floor(44/{m})={44 // m}")
        pr = ent["proof"]
        req(isinstance(pr, dict) and "type" in pr, f"entry {nm} bad proof")
        geo = build_local_geometry(ent["settings_z2"], ent.get("weights"), need_lines=(pr["type"] != "empty_W"))
        st = verify_proof(geo, K, pr)
        tc[st["type"]] += 1; tot_nodes += st["nodes"]; tot_nG += st["nG"]
        tot_ep += st.get("nP_empty", 0); max_gd = max(max_gd, st["max_g_depth"])
    return {
        "kind": data["kind"], "entries": len(entries), "types": dict(sorted(tc.items())),
        "total_tree_nodes": tot_nodes, "total_G_splits": tot_nG,
        "total_empty_mask_P": tot_ep, "max_g_depth": max_gd,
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


def run_selftest(sample_empty, sample_clique, sample_tree, sample_entry):
    n_ok = 0
    # 1. Exact Z[sqrt(2)] Pell-equation boundary checks (a^2 - 2 b^2 = +-1)
    for a, b, pos in [
        (3, -2, True), (-3, 2, False),
        (7, -5, False), (-7, 5, True),
        (17, -12, True), (-17, 12, False),
        (41, -29, False), (-41, 29, True),
        (99, -70, True), (-99, 70, False),
        (0, 0, False),
    ]:
        req(z2_gt0((a, b)) is pos, f"Pell gt0 failed: {(a, b)}")
        req(z2_ge0((a, b)) is (pos or (a == 0 and b == 0)), f"Pell ge0 failed: {(a, b)}")
        n_ok += 1

    # 2. Exact Sylvester PD boundary checks
    for nm, mat in [
        ("pd_m1_0", [0, 1, 1, 0, 0, 0]),
        ("pd_m2_0", [1, 1, 1, 1, 0, 0]),
        ("pd_det_0_diag", [1, 1, 0, 0, 0, 0]),
        ("pd_det_0_rank2", [2, 2, 2, 1, 1, 2]),
        ("pd_neg", [-1, 2, 2, 0, 0, 0]),
    ]:
        req(not is_strictly_pd_sylvester(mat), f"PD boundary accepted {nm}")
        n_ok += 1
    req(is_strictly_pd_sylvester([2, 2, 1, 1, 1, 1]), "positive PD sanity failed")

    # 3. Strict JSON parser hardening
    for nm, raw in [
        ("dup_top", '{"a":1,"a":2}'),
        ("dup_nested", '{"a":{"x":1,"x":2}}'),
        ("nan", '{"a":NaN}'),
        ("inf", '{"a":Infinity}'),
        ("ninf", '{"a":-Infinity}'),
    ]:
        try:
            load_json_strict(raw)
        except ValueError:
            n_ok += 1
            continue
        raise AssertionError(f"JSON accepted {nm}")

    # 4. Non-orthogonal / incomplete setting rejection
    id_s = [[[[1, 0], [0, 0], [0, 0]], [[0, 0], [1, 0], [0, 0]], [[0, 0], [0, 0], [1, 0]]]]
    bad_s_nonorth = [[[[1, 0], [0, 0], [0, 0]], [[1, 0], [1, 0], [0, 0]], [[0, 0], [0, 0], [1, 0]]]]
    bad_s_dup = [[[[1, 0], [0, 0], [0, 0]], [[2, 0], [0, 0], [0, 0]], [[0, 0], [0, 0], [1, 0]]]]
    bad_s_zero = [[[[0, 0], [0, 0], [0, 0]], [[0, 0], [1, 0], [0, 0]], [[0, 0], [0, 0], [1, 0]]]]
    for nm, bs, bw in [
        ("nonorth", bad_s_nonorth, None),
        ("dup_ray", bad_s_dup, None),
        ("zero_ray", bad_s_zero, None),
        ("bad_wt", id_s, [[[1, 2], [1, 1], [1, 1]]]),
        ("neg_wt", id_s, [[[-1, 1], [1, 1], [1, 1]]]),
    ]:
        try:
            build_local_geometry(bs, bw)
        except ValueError:
            n_ok += 1
            continue
        raise AssertionError(f"geometry accepted {nm}")

    # Positive check: exact Peres-33 4-outcome POVM over Q(sqrt(2))!
    p4_s = [[[[0, 0], [0, 0], [1, 0]], [[1, 0], [0, 0], [0, 0]], [[1, 0], [0, 1], [0, 0]], [[1, 0], [0, -1], [0, 0]]]]
    p4_w = [[[1, 1], [1, 2], [3, 4], [3, 4]]]
    build_local_geometry(p4_s, p4_w)

    # 5. Proof-level mutations
    syn_geo = build_local_geometry(id_s * 5)
    muts = []
    if sample_empty is not None:
        eg, eK, ep = sample_empty
    else:
        eg, eK, ep = syn_geo, 8, {"type": "empty_W", "cuts": [[[0]*5, [1, 1, 1, 0, 0, 0]]]}
    for nm, fn in [
        ("ew_not_psd", lambda p: p["cuts"][0][1].__setitem__(0, p["cuts"][0][1][0] - 10**9)),
        ("ew_not_pd", lambda p: p["cuts"][0][1].__setitem__(0, p["cuts"][0][1][0] + 10**12)),
        ("ew_bool", lambda p: p["cuts"][0][1].__setitem__(0, True)),
        ("ew_float", lambda p: p["cuts"][0][1].__setitem__(0, 1.0)),
        ("ew_empty", lambda p: p.__setitem__("cuts", [])),
        ("ew_extra", lambda p: p.__setitem__("x", 1)),
    ]:
        q = copy.deepcopy(ep); fn(q); muts.append((nm, eg, eK, q))

    if sample_clique is not None:
        cg, cK, cp = sample_clique
        for nm, fn in [
            ("clq_dup_w", lambda p: p["words"].__setitem__(1, list(p["words"][0]))),
            ("clq_drop_pair", lambda p: p["pairs"].pop()),
            ("clq_bad_H", lambda p: p["pairs"][0][2].__setitem__(0, p["pairs"][0][2][0] - 10**12)),
            ("clq_bad_M", lambda p: p["pairs"][0][2].__setitem__(0, p["pairs"][0][2][0] + 10**15)),
            ("clq_wrong_K", lambda p: p.__setitem__("K", cK + 1)),
        ]:
            q = copy.deepcopy(cp); fn(q); muts.append((nm, cg, cK, q))

    if sample_tree is not None:
        tg, tK, tp = sample_tree
        for nm, fn in [
            ("tr_root_P", lambda p: p.__setitem__("tree", ["P", 0])),
            ("tr_unref_prune", lambda p: p["prunes"].append([[0], [[-1, -1, 0, 0, 0, 0]], []])),
            ("tr_wrong_K", lambda p: p.__setitem__("K", tK + 1)),
            ("tr_extra_key", lambda p: p.__setitem__("extra", 1)),
            ("tr_bad_tag", lambda p: p.__setitem__("tree", ["Z", 0])),
            ("tr_F_nobin", lambda p: p.__setitem__("tree", ["F", 0, 0, ["P", 0]])),
        ]:
            q = copy.deepcopy(tp); fn(q); muts.append((nm, tg, tK, q))
        if len(tp["words"]) >= 2:
            q = copy.deepcopy(tp); q["words"][1] = list(q["words"][0]); muts.append(("tr_dup_w", tg, tK, q))
        ne = next((i for i, x in enumerate(tp["prunes"]) if len(x[1]) >= 1), None)
        if ne is not None:
            q = copy.deepcopy(tp); q["prunes"][ne][1][0][0] = False; muts.append(("tr_bool_H", tg, tK, q))
            q = copy.deepcopy(tp); q["prunes"][ne][1][0][0] = 1.0; muts.append(("tr_float_H", tg, tK, q))
            q = copy.deepcopy(tp); q["prunes"][ne][1][0].pop(); muts.append(("tr_short_H", tg, tK, q))

        # Depth-1 & depth-2 G-split positive sanity + hostile mutations
        sh1 = _shift_g_up(tp["tree"], 1)
        sh2 = _shift_g_up(tp["tree"], 2)
        eid = len(tp["prunes"])
        pr_ok = copy.deepcopy(tp); pr_ok["prunes"].append([[], [], []])
        pr_ok["tree"] = ["G", [1, 1, 1, 0, 0, 0], copy.deepcopy(sh1), ["P", eid, [[0, 1]]]]
        verify_proof(tg, tK, pr_ok)
        pr_d2 = copy.deepcopy(tp); pr_d2["prunes"].append([[], [], []])
        pr_d2["tree"] = [
            "G", [-1, 0, 0, 0, 0, 0],
            ["G", [0, 1, 1, 0, 0, 0], copy.deepcopy(sh2), ["P", eid, [[0, 1], [1, 1]]]],
            copy.deepcopy(sh1),
        ]
        verify_proof(tg, tK, pr_d2)
        for nm, badL in [
            ("g_zero_L", [0]*6), ("g_bool_L", [True, 0, 0, 0, 0, 0]),
            ("g_float_L", [1.0, 0, 0, 0, 0, 0]), ("g_short_L", [1, 1, 1, 0, 0]),
            ("g_flip_R", [-1, -1, -1, 0, 0, 0]), ("g_not_pd", [1, 0, 0, 0, 0, 0]),
        ]:
            q = copy.deepcopy(pr_ok); q["tree"][1] = badL; muts.append((nm, tg, tK, q))
        for nm, badgp in [
            ("g_empty_gp", []), ("g_gi_oob", [[1, 1]]), ("g_gi_neg", [[-1, 1]]),
            ("g_gc_zero", [[0, 0]]), ("g_gc_neg", [[0, -1]]), ("g_gc_bool", [[0, True]]),
            ("g_dup_gi", [[0, 1], [0, 1]]),
        ]:
            q = copy.deepcopy(pr_ok); q["tree"][3] = ["P", eid, badgp]; muts.append((nm, tg, tK, q))
        q = copy.deepcopy(pr_d2); q["tree"][1] = [1, 0, 0, 0, 0, 0]; muts.append(("g_d2_flip_L0", tg, tK, q))
        q = copy.deepcopy(pr_d2); q["tree"][2][1] = [0, -1, -1, 0, 0, 0]; muts.append(("g_d2_flip_L1", tg, tK, q))
        q = copy.deepcopy(pr_d2); q["tree"][3] = ["P", eid, [[0, 1], [1, 1]]]; muts.append(("g_d2_scope_leak", tg, tK, q))

    for nm, g, K, bad in muts:
        try:
            verify_proof(g, K, bad)
        except ValueError:
            n_ok += 1
            continue
        raise AssertionError(f"NEGATIVE CONTROL FAILED: {nm}")

    # 6. Bundle-level K != floor(44/m) & duplicate name controls
    for bm, bK in [(4, 12), (5, 9), (6, 8), (7, 7), (8, 6), (9, 5), (10, 5), (11, 5)]:
        try:
            verify_bundle({"kind": "real_zsqrt2_all_state_bundle_r8", "entries": [{
                "name": "x", "library": "t", "m": bm, "K": bK,
                "settings_z2": id_s * bm, "proof": {"type": "empty_W", "cuts": []},
            }]})
        except ValueError:
            n_ok += 1
            continue
        raise AssertionError(f"accepted m={bm} K={bK}")

    if sample_entry is not None:
        try:
            verify_bundle({"kind": "real_zsqrt2_all_state_bundle_r8",
                           "entries": [copy.deepcopy(sample_entry), copy.deepcopy(sample_entry)]})
        except ValueError:
            n_ok += 1
        else:
            raise AssertionError("accepted duplicate entry name")

    req(not match_subseteq([3, 3], (1,)) and not match_subseteq([1, 1], (1, 2)), "non-injective match")
    n_ok += 2
    return n_ok


def main():
    if not __debug__:
        raise SystemExit("Run with assertions enabled (omit -O and unset PYTHONOPTIMIZE).")
    args = sys.argv[1:]
    do_st = "--selftest" in args
    paths = [a for a in args if a != "--selftest"]
    req(len(paths) >= 1, "supply at least one Round 8 Z[sqrt(2)] bundle path")
    gnames = set()
    s_emp = s_clq = s_tree = s_ent = None
    tot_e = tot_nd = tot_ng = tot_ep = max_gd = 0
    for p in paths:
        data = load_json_any(p)
        res = verify_bundle(data, global_names=gnames)
        print(f"OK {Path(p).name}: {json.dumps(res)}")
        tot_e += res["entries"]; tot_nd += res["total_tree_nodes"]
        tot_ng += res["total_G_splits"]; tot_ep += res["total_empty_mask_P"]
        max_gd = max(max_gd, res["max_g_depth"])
        if do_st:
            for ent in data["entries"]:
                if s_ent is None:
                    s_ent = ent
                pr = ent["proof"]; pt = pr["type"]
                if (pt == "empty_W" and s_emp is None) or (pt == "clique" and s_clq is None) or (pt == "tree" and s_tree is None):
                    geo = build_local_geometry(ent["settings_z2"], ent.get("weights"))
                    if pt == "empty_W": s_emp = (geo, ent["K"], pr)
                    elif pt == "clique": s_clq = (geo, ent["K"], pr)
                    else: s_tree = (geo, ent["K"], pr)
    print(f"TOTAL Z[sqrt(2)] OK: shards={len(paths)} unique_entries={tot_e} "
          f"nodes={tot_nd} G_splits={tot_ng} empty_mask_P={tot_ep} max_g_depth={max_gd}")
    if do_st:
        nr = run_selftest(s_emp, s_clq, s_tree, s_ent)
        print(f"SELFTEST OK: {nr}/{nr} hostile & Pell/Sylvester boundary negative controls rejected.")


if __name__ == "__main__":
    main()
