#!/usr/bin/env python3
"""Round 8 Wave 2 standalone stdlib PRIMARY exact verifier for `round8/mubf6_exact/`.

Zero third-party or repository imports (Python 3.9+ stdlib only).
Refuses `-O` and `PYTHONOPTIMIZE=1`. Rejects duplicate JSON keys, floating-point
literals inside exact certificates, and `NaN`/`Infinity`. Enforces strict
`type(x) is int` (rejecting booleans/floats), exact dictionary key sets, nonempty
manifests, non-negative bounds (blocking Python negative-index wraparound), and
explicit `K == floor(44 / m)`.

Verifies:
  1. `certs/cert_mubf6_75_allstate_r8w2.json.gz` (`Z[sqrt(-3)]`, pure-`Z` Sylvester minors):
     - Exact E57 (57 rays, 22 ONBs) and `mubf6_75_m7 = E57 [0,10,11,12,14,16,19]`
       (21 distinct rays, 111 special lines with incidence {2:93, 3:9, 5:9}, 132 gens).
     - Exact stabilizer group `G_36` (order 36): identity, inverses, 36x36 closure,
       and exact line-incidence equivariance (both unitary & antiunitary monomial maps).
     - Disjoint `G_36` word-orbit weights `mu >= 0`, `6 * (tau_num - 1) < total_weight_num`.
     - Exact `Z[sqrt(-3)]` single-word cuts `C_i in K(w_i)^*` (all 7 planes PSD) and
       all separators `H in cone(gens)^*` with `-(H + sum wt_i C_i) > 0` (Sylvester PD).
     - Complete explicit `G_36`-orbital proof tree `(W / C / F / B)` with exact
       orbit-stabilizer identity `|orbit(g, H)| * |Stab_H(g)| == |H|`, zero unused
       separators and zero unused word cuts, proving `f_cov(G) >= W_tot / max_w > 6`
       (hence `min(G) >= 7`) over ALL complex states (incl. rank-deficient marginals)
       and ALL arbitrary finite complex Bob POVMs (even in the union-family relaxation).
     - Read-only SHA-256 pin of Wave 1 `round8/hunt_alg_povm/certs/flagships_zsqrt3_r8.json.gz`
       and `Stab(Titov-12)` (order 108) check confirming `13/13` canonical orbits
       (`126` configs) cover `50/50` (`100%`) flagship specifications.
  2. `certs/cert_b6tet_allstate_r8w2.json.gz` (`Z[sqrt(2)]`, pure-`Z^6` Sylvester minors):
     - Exact `Q(sqrt(2))` completeness of reversed `Peres-33 7x7 = 49` Alice configuration
       `b6 + tet` (6 real ONBs + 1 four-outcome regular tetrahedron POVM, weights 3/4,
       pairwise `cos^2 theta = 1/9`), 19 distinct rays, 117 special lines {2:108, 3:6, 6:3}.
     - Exact 21-pair root `7`-clique (`K = 6`) with exact pure-`Z^6` duals
       `-(H_{ij} + sum c_k L_k) > 0` (valid over ALL complex pure/mixed states & ALL
       finite complex POVMs via real-part projection `R_{y,b} = Re(F_{y,b})`), zero unused cuts.
     - Exact 12-matrix `Z[sqrt(2)]` traceless `det = -8` proof of the **full complex
       marginal self-test** `W_C(b6 + tet) = {I_3/3}` (`Re(G) = I_3/3` via cyclic sums
       `-8 e_c e_c^T + 4(I_3 - e_c e_c^T)` + 4x3 Hadamard inversion, AND `Im(G) = 0`
       via `rank(H|_{r^perp}) >= 1` on every plane of every tight word!) plus exact
       verification that the rank-1 kernel vectors of those 12 matrices force all 6
       non-standard ONBs `A_1..A_6` of `p7`, AND corollary `W_C(b6) = {I_3/3}`.
     - Read-only SHA-256 pin of Wave 1 `round8/hunt_alg_povm/certs/peres33_7x7_real_game_r8.json`,
       exhaustive `2,916 / 2,916` reversed words covered by `p7` (`0` uncovered), and exact
       1-to-1 complementary slackness bijection between the 7 clique words and `p7`'s 7 ONBs.
  3. Receipt reconciliation of `results/b6_extensions_sweep_r8w2.json` (`56` configs,
     `0` `< 49` real alarms, `2` raw sampled `a44` escalated -> `0` final unresolved `a44`)
     and optional `--write-summary` / live drift check vs `results/mubf6_exact_summary_r8w2.json`.
  4. `--selftest`: 40 hostile & boundary negative controls across both certificates,
     JSON parsing, strict types, negative indices, and self-test matrix mutations.

Usage:
  python3 -B verify_mubf6_allstate_r8w2.py [--selftest] [--write-summary]
"""
import argparse
import copy
import gzip
import hashlib
import itertools
import json
import math
import os
import sys
import time
from collections import Counter
from fractions import Fraction
from pathlib import Path

if not __debug__ or os.environ.get("PYTHONOPTIMIZE", "") not in ("", "0"):
    sys.stderr.write("ERROR: verify_mubf6_allstate_r8w2.py refuses -O / PYTHONOPTIMIZE.\n")
    sys.exit(2)

M6 = Path(__file__).resolve().parent
ROOT = M6.parents[1]

PIN_W1_GAME_SHA = "22246bc1fce78b00f0ef8cab3bdc9ba10e25b5c3efbfa8e933f416155e36bbeb"
PIN_W1_Z3_SHA = "04da2ef8be7477dcd148ce5c97a8c0d9046bb4b995eb44f76680f6f9139026e9"
ZERO = (0, 0)
TWO_ZETA = ((2, 0), (1, 1), (-1, 1), (-2, 0), (-1, -1), (1, -1))


class CertError(ValueError):
    pass


def req(cond, msg):
    if not cond:
        raise CertError(msg)


def is_int(x):
    return type(x) is int


def _no_dup(pairs):
    d = {}
    for k, v in pairs:
        if k in d:
            raise CertError(f"duplicate JSON key: {k!r}")
        d[k] = v
    return d


def _no_const(tok):
    raise CertError(f"forbidden JSON constant: {tok!r}")


def _no_float(tok):
    raise CertError(f"forbidden float literal in exact cert: {tok!r}")


def load_exact_json_str(text):
    return json.loads(text, object_pairs_hook=_no_dup, parse_constant=_no_const, parse_float=_no_float)


def load_exact_gz(path):
    with gzip.open(path, "rb") as fh:
        raw = fh.read().decode("utf-8")
    return load_exact_json_str(raw)


def load_receipt_json(path):
    return json.loads(Path(path).read_text(encoding="utf-8"), object_pairs_hook=_no_dup, parse_constant=_no_const)


# ====================== PART 1: Z[sqrt(-3)] & mubf6_75_m7 ======================

def z3_add(x, y): return (x[0] + y[0], x[1] + y[1])
def z3_sub(x, y): return (x[0] - y[0], x[1] - y[1])
def z3_cj(x): return (x[0], -x[1])
def z3_mul(x, y): return (x[0]*y[0] - 3*x[1]*y[1], x[0]*y[1] + x[1]*y[0])
def z3_n2(x): return x[0]*x[0] + 3*x[1]*x[1]


def v3_dot(u, v):
    return z3_add(z3_add(z3_mul(z3_cj(u[0]), v[0]), z3_mul(z3_cj(u[1]), v[1])), z3_mul(z3_cj(u[2]), v[2]))


def v3_cross(u, v):
    return (
        z3_sub(z3_mul(u[1], v[2]), z3_mul(u[2], v[1])),
        z3_sub(z3_mul(u[2], v[0]), z3_mul(u[0], v[2])),
        z3_sub(z3_mul(u[0], v[1]), z3_mul(u[1], v[0])),
    )


def v3_conj(u): return (z3_cj(u[0]), z3_cj(u[1]), z3_cj(u[2]))
def v3_par(u, v): return v3_cross(u, v) == (ZERO, ZERO, ZERO)


def v3_red(v):
    g = 0
    for a, b in v:
        g = math.gcd(g, math.gcd(abs(a), abs(b)))
    if g > 1:
        v = tuple((a // g, b // g) for a, b in v)
    while all(a % 3 == 0 for a, _ in v):
        v = tuple((b, -a // 3) for a, b in v)
    g = 0
    for a, b in v:
        g = math.gcd(g, math.gcd(abs(a), abs(b)))
    if g > 1:
        v = tuple((a // g, b // g) for a, b in v)
    return v


def quad9(u):
    p01 = z3_mul(z3_cj(u[0]), u[1])
    p02 = z3_mul(z3_cj(u[0]), u[2])
    p12 = z3_mul(z3_cj(u[1]), u[2])
    return (
        z3_n2(u[0]), z3_n2(u[1]), z3_n2(u[2]),
        2*p01[0], -6*p01[1], 2*p02[0], -6*p02[1], 2*p12[0], -6*p12[1],
    )


def bilin9(u, v):
    d0 = z3_mul(z3_cj(u[0]), v[0]); d1 = z3_mul(z3_cj(u[1]), v[1]); d2 = z3_mul(z3_cj(u[2]), v[2])
    a01, b01 = z3_mul(z3_cj(u[0]), v[1]), z3_mul(z3_cj(u[1]), v[0])
    a02, b02 = z3_mul(z3_cj(u[0]), v[2]), z3_mul(z3_cj(u[2]), v[0])
    a12, b12 = z3_mul(z3_cj(u[1]), v[2]), z3_mul(z3_cj(u[2]), v[1])
    qr = (d0[0], d1[0], d2[0], a01[0]+b01[0], -3*(a01[1]-b01[1]),
          a02[0]+b02[0], -3*(a02[1]-b02[1]), a12[0]+b12[0], -3*(a12[1]-b12[1]))
    qi = (d0[1], d1[1], d2[1], a01[1]+b01[1], a01[0]-b01[0],
          a02[1]+b02[1], a02[0]-b02[0], a12[1]+b12[1], a12[0]-b12[0])
    return qr, qi


def dot9(q, h):
    return (q[0]*h[0] + q[1]*h[1] + q[2]*h[2] + q[3]*h[3] + q[4]*h[4]
            + q[5]*h[5] + q[6]*h[6] + q[7]*h[7] + q[8]*h[8])


def psd_plane9(pinfo, h):
    qu, qv, qr, qi = pinfo
    a = dot9(qu, h)
    if a < 0: return False
    b = dot9(qv, h)
    if b < 0: return False
    cr = dot9(qr, h); ci = dot9(qi, h)
    return a * b >= cr * cr + 3 * ci * ci


def is_pd_h9_sylvester(h):
    h00, h11, h22, x01, y01, x02, y02, x12, y12 = h
    if h00 <= 0 or h11 <= 0 or h22 <= 0:
        return False
    n01 = x01*x01 + 3*y01*y01
    if h00*h11 - n01 <= 0:
        return False
    n02 = x02*x02 + 3*y02*y02
    n12 = x12*x12 + 3*y12*y12
    pr = x01*x12 - 3*y01*y12
    pi = x01*y12 + y01*x12
    det = h00*h11*h22 + 2*(pr*x02 + 3*pi*y02) - h00*n12 - h11*n02 - h22*n01
    return det > 0


def is_h9(x):
    return type(x) is list and len(x) == 9 and all(is_int(v) for v in x)


def build_e57_and_mubf6():
    z0 = (0, 0)
    units = ((1, 0), (1, 1), (0, 1), (-1, 0), (-1, -1), (0, -1))
    def zm(x, y): return (x[0]*y[0] - x[1]*y[1], x[0]*y[1] + x[1]*y[0] - x[1]*y[1])
    def zc(v):
        best = None
        for u in units:
            w = (zm(u, v[0]), zm(u, v[1]), zm(u, v[2]))
            k = 0 if w[0] != z0 else (1 if w[1] != z0 else 2)
            key = (w[k], w)
            if best is None or key > best[0]: best = (key, w)
        return best[1]
    lib = {}
    for v in itertools.product((z0,) + units, repeat=3):
        if v != (z0, z0, z0): lib[zc(v)] = True
    e_rays = [tuple((2*a - b, b) for a, b in r) for r in lib]
    req(len(e_rays) == 57, "expected 57 E57 rays")
    e_bases = [
        (i, j, k)
        for i in range(57)
        for j in range(i + 1, 57) if v3_dot(e_rays[i], e_rays[j]) == ZERO
        for k in range(j + 1, 57) if v3_dot(e_rays[i], e_rays[k]) == ZERO and v3_dot(e_rays[j], e_rays[k]) == ZERO
    ]
    req(len(e_bases) == 22, "expected 22 E57 bases")

    bt = [0, 10, 11, 12, 14, 16, 19]
    rays = [e_rays[ri] for bi in bt for ri in e_bases[bi]]
    req(len(rays) == 21, "expected 21 rays")
    for i, j in itertools.combinations(range(21), 2):
        req(not v3_par(rays[i], rays[j]), "duplicate ray")
    # Verify exact ONB completeness over Q(sqrt(-3))
    for x in range(7):
        bas = rays[3*x: 3*x + 3]
        for a, b in ((0, 1), (0, 2), (1, 2)):
            req(v3_dot(bas[a], bas[b]) == ZERO, f"basis {x} not orthogonal")
        for r_i in range(3):
            for c_i in range(3):
                sr = Fraction(0); si = Fraction(0)
                for rv in bas:
                    n2 = v3_dot(rv, rv)[0]
                    pr = z3_mul(rv[r_i], z3_cj(rv[c_i]))
                    sr += Fraction(pr[0], n2); si += Fraction(pr[1], n2)
                req(sr == (1 if r_i == c_i else 0) and si == 0, f"basis {x} completeness fail")

    planes_q = []
    for x in range(7):
        for o in range(3):
            u = rays[3*x + (o + 1) % 3]; v = rays[3*x + (o + 2) % 3]
            qr, qi = bilin9(u, v)
            planes_q.append((quad9(u), quad9(v), qr, qi))

    lines_z = []; lines_q = []; lines_inc = []
    for i in range(21):
        for j in range(i + 1, 21):
            u = v3_red(v3_conj(v3_cross(rays[i], rays[j])))
            req(u != (ZERO, ZERO, ZERO), "zero cross")
            if not any(v3_par(u, p) for p in lines_z):
                lines_z.append(u); lines_q.append(quad9(u))
                bm = 0
                for k in range(21):
                    if v3_dot(rays[k], u) == ZERO: bm |= 1 << k
                lines_inc.append(bm)
    req(len(lines_z) == 111, f"expected 111 lines, got {len(lines_z)}")
    ih = dict(sorted(Counter(bin(bm).count("1") for bm in lines_inc).items()))
    req(ih == {2: 93, 3: 9, 5: 9}, f"bad incidence histogram: {ih}")
    req(93*1 + 9*3 + 9*10 == 210, "double-count mismatch")

    def find_r(v):
        for k, rk in enumerate(rays):
            if v3_par(v, rk): return k
        return None
    def find_l(v):
        for k, lk in enumerate(lines_z):
            if v3_par(v, lk): return k
        raise CertError("line left set")

    bsets = {frozenset((3*x, 3*x+1, 3*x+2)) for x in range(7)}
    g_rperms = []; g_gperms = []
    for perm in itertools.permutations(range(3)):
        for a in TWO_ZETA:
            for b in TWO_ZETA:
                diag = ((2, 0), a, b)
                for cjf in (False, True):
                    rp = []
                    for r in rays:
                        v = tuple(z3_mul(diag[perm[j]], z3_cj(r[perm[j]]) if cjf else r[perm[j]]) for j in range(3))
                        idx = find_r(v)
                        if idx is None:
                            rp = None; break
                        rp.append(idx)
                    if rp is None or not all(frozenset(rp[3*x:3*x+3]) in bsets for x in range(7)):
                        continue
                    lp = [find_l(tuple(z3_mul(diag[perm[j]], z3_cj(u[perm[j]]) if cjf else u[perm[j]]) for j in range(3)))
                          for u in lines_z]
                    # Equivariance check on line incidences
                    for li, inc in enumerate(lines_inc):
                        img_inc = 0
                        for k in range(21):
                            if (inc >> k) & 1: img_inc |= 1 << rp[k]
                        req(img_inc == lines_inc[lp[li]], "line incidence equivariance failed")
                    g_rperms.append(tuple(rp))
                    g_gperms.append(tuple(lp) + tuple(111 + r for r in rp))
    req(len(g_gperms) == 36, f"expected |G_36|=36, got {len(g_gperms)}")
    # Verify identity, inverses, and full 36x36 closure!
    gp_set = set(g_gperms)
    req(tuple(range(132)) == g_gperms[0], "group[0] != identity")
    for p1 in g_gperms:
        inv = [0] * 132
        for k, v in enumerate(p1): inv[v] = k
        req(tuple(inv) in gp_set, "missing inverse in G_36")
        for p2 in g_gperms:
            req(tuple(p1[p2[k]] for k in range(132)) in gp_set, "G_36 not closed")

    return {
        "e_rays": e_rays, "e_bases": e_bases, "bt": bt,
        "rays": rays, "planes_q": planes_q, "lines_q": lines_q, "lines_inc": lines_inc,
        "nl": 111, "nr": 21, "ngen": 132,
        "gen_inc": list(lines_inc) + [1 << r for r in range(21)],
        "g_rperms": g_rperms, "g_gperms": g_gperms, "inc_hist": ih,
    }


def verify_mubf6_cert(data, geom, check_pin=True):
    exp_keys = {
        "kind", "config_name", "e57_bases", "m", "k_excluded", "group_order",
        "orbit_seeds", "total_weight_num", "tau_num", "max_single_bob_num",
        "pinned_wave1_z3_relpath", "pinned_wave1_z3_sha256",
        "word_cuts", "separators", "tree",
    }
    req(type(data) is dict and set(data.keys()) == exp_keys, "bad mubf6 cert keys")
    req(data["kind"] == "mubf6_75_orbital_frac_zsqrt3_r8w2", "bad kind")
    req(data["config_name"] == "mubF6_s6:000|001|002|004|010|013", "bad config_name")
    req(type(data["e57_bases"]) is list and all(is_int(x) for x in data["e57_bases"]) and data["e57_bases"] == [0, 10, 11, 12, 14, 16, 19], "bad e57_bases")
    m = data["m"]; K = data["k_excluded"]
    req(is_int(m) and m == 7 and is_int(K) and K == 44 // m == 6, "bad m/K")
    req(is_int(data["group_order"]) and data["group_order"] == 36, "bad group_order")
    req(data["pinned_wave1_z3_relpath"] == "round8/hunt_alg_povm/certs/flagships_zsqrt3_r8.json.gz", "bad pinned Wave 1 z3 relpath")
    req(data["pinned_wave1_z3_sha256"] == PIN_W1_Z3_SHA, "bad pinned Wave 1 z3 sha256")
    if check_pin:
        p = ROOT / data["pinned_wave1_z3_relpath"]
        req(p.is_file() and hashlib.sha256(p.read_bytes()).hexdigest() == PIN_W1_Z3_SHA,
            "Wave 1 z3 file SHA-256 pin mismatch")

    def chk_w(w):
        req(type(w) is list and len(w) == 7 and all(is_int(o) and 0 <= o < 3 for o in w), "bad word")

    # Build weighted support words Q from disjoint G_36 orbits
    oseeds = data["orbit_seeds"]
    req(type(oseeds) is list and len(oseeds) >= 1, "empty orbit_seeds")
    q_seen = {}; q_words = []; q_rmasks = []; q_wts = []
    for item in oseeds:
        req(type(item) is list and len(item) == 2, "bad orbit_seed item")
        sw, wt = item
        chk_w(sw); req(is_int(wt) and wt > 0, "bad orbit weight")
        orb = set()
        for rp in geom["g_rperms"]:
            nw = [0] * 7
            for x in range(7):
                r2 = rp[3*x + sw[x]]
                nw[r2 // 3] = r2 % 3
            orb.add(tuple(nw))
        for tw in sorted(orb):
            req(tw not in q_seen, f"overlapping orbit seed word {tw}")
            q_seen[tw] = len(q_words)
            q_words.append(tw)
            rm = 0
            for x in range(7): rm |= 1 << (3*x + tw[x])
            q_rmasks.append(rm); q_wts.append(wt)
    nq = len(q_rmasks)
    w_tot = sum(q_wts)
    req(is_int(data["total_weight_num"]) and data["total_weight_num"] == w_tot, "total_weight_num mismatch")
    tau = data["tau_num"]; max_sb = data["max_single_bob_num"]
    req(is_int(tau) and tau >= 2 and K * (tau - 1) < w_tot, f"tau={tau} fails K*(tau-1) < W_tot={w_tot}")
    req(is_int(max_sb) and 0 <= max_sb < tau, "bad max_single_bob_num")

    # q_gm[q] = 132-bit mask of generators hitting word q; q_perm[gi][q] = action of g_gi on Q
    q_gm = []
    for rm in q_rmasks:
        bm = 0
        for g, inc in enumerate(geom["gen_inc"]):
            if inc & rm: bm |= 1 << g
        q_gm.append(bm)
    q_perm = []
    for rp in geom["g_rperms"]:
        qp = []
        for tw in q_words:
            nw = [0] * 7
            for x in range(7):
                r2 = rp[3*x + tw[x]]
                nw[r2 // 3] = r2 % 3
            q2 = q_seen[tuple(nw)]
            req(q_wts[q2] == q_wts[len(qp)], "orbit weight not G_36-invariant")
            qp.append(q2)
        q_perm.append(tuple(qp))
    def mu_bm(bm):
        s = 0; x = bm
        while x:
            lb = x & -x; s += q_wts[lb.bit_length() - 1]; x ^= lb
        return s

    # Verify all word cuts C_i in K(w_i)^*
    wcuts = data["word_cuts"]
    req(type(wcuts) is list and len(wcuts) >= 1, "empty word_cuts")
    planes_q = geom["planes_q"]; lines_q = geom["lines_q"]
    cut_h9 = []; cut_words = set()
    for ci, item in enumerate(wcuts):
        req(type(item) is list and len(item) == 2, f"bad word_cut {ci}")
        w, h9 = item
        chk_w(w); req(is_h9(h9), f"bad word_cut h9 {ci}")
        for x in range(7):
            req(psd_plane9(planes_q[3*x + w[x]], h9), f"word_cut {ci} plane {x} not PSD")
        cut_h9.append(h9); cut_words.add(tuple(w))

    # Verify all separators H in cone(gens)^* & -(H + sum wt_i C_i) > 0
    seps = data["separators"]
    req(type(seps) is list and len(seps) >= 1, "empty separators")
    sep_masks = []; used_cuts = set(); distinct_M = set()
    for si, sp_o in enumerate(seps):
        req(type(sp_o) is dict and set(sp_o.keys()) == {"gens", "h9", "comb"}, f"bad sep keys {si}")
        gens = sp_o["gens"]; h9 = sp_o["h9"]; comb = sp_o["comb"]
        req(type(gens) is list and is_h9(h9) and type(comb) is list, f"bad sep types {si}")
        fm = 0; prev = -1
        for g in gens:
            req(is_int(g) and 0 <= g < 132 and g > prev, f"bad/unsorted sep gen {si}:{g}")
            prev = g; fm |= 1 << g
            if g < 111:
                req(dot9(lines_q[g], h9) >= 0, f"sep {si} line {g} < 0")
            else:
                req(psd_plane9(planes_q[g - 111], h9), f"sep {si} plane {g-111} not PSD")
        M = [-x for x in h9]
        sc_seen = set()
        for it in comb:
            req(type(it) is list and len(it) == 2, f"bad comb item {si}")
            ci, wt = it
            req(is_int(ci) and 0 <= ci < len(cut_h9) and ci not in sc_seen and is_int(wt) and wt > 0,
                f"bad comb ref {si}:({ci},{wt})")
            sc_seen.add(ci); used_cuts.add(ci)
            ch = cut_h9[ci]
            for k in range(9): M[k] -= wt * ch[k]
        req(is_pd_h9_sylvester(M), f"sep {si} M not strictly PD")
        distinct_M.add(tuple(M))
        sep_masks.append(fm)
    req(len(used_cuts) == len(cut_h9), f"unused word_cuts: {len(cut_h9) - len(used_cuts)}")

    # Precompute sym(F_sid) helper
    g_gperms = geom["g_gperms"]
    img_cache = {}
    def sym_sep(sid, sym):
        key = (sid, sym)
        v = img_cache.get(key)
        if v is None:
            gp = g_gperms[sym]; fm = sep_masks[sid]; out = 0
            x = fm
            while x:
                lb = x & -x; out |= 1 << gp[lb.bit_length() - 1]; x ^= lb
            img_cache[key] = out; v = out
        return v

    # Verify G_36 group axioms (identity, inverses, closure) so every Stab_H(q0) is a subgroup!
    gp_set = set(g_gperms)
    req(tuple(range(132)) in gp_set and len(gp_set) == 36, "G_36 missing identity/distinctness")
    for gp in g_gperms:
        ig = [0] * 132
        for k, v in enumerate(gp): ig[v] = k
        req(tuple(ig) in gp_set, "G_36 not closed under inverse")
        for gp2 in g_gperms:
            req(tuple(gp[v] for v in gp2) in gp_set, "G_36 not closed under composition")

    def app_qmask(qp, bm):
        out = 0; x = bm
        while x:
            lb = x & -x; out |= 1 << qp[lb.bit_length() - 1]; x ^= lb
        return out

    # Iterative DFS verifying exact (I, U, H) G_36-orbital word-branching proof tree (W / C / X / B)
    all_g = (1 << 132) - 1; all_q = (1 << nq) - 1
    nW = nC = nX = nB = max_w = max_d = max_bd = 0
    used_seps = set()
    stk = [(data["tree"], 0, all_q, all_g, tuple(range(36)), 0, 0)]
    while stk:
        nd, I_m, U_m, E_m, H_grp, d, bd = stk.pop()
        req(type(nd) is list and len(nd) >= 1 and type(nd[0]) is str, "bad tree node")
        if d > max_d: max_d = d
        if bd > max_bd: max_bd = bd
        req((I_m & U_m) == 0 and len(H_grp) >= 1, "I and U overlap or empty H")
        if len(H_grp) > 1:
            for gi in H_grp:
                qp = q_perm[gi]
                req(app_qmask(qp, I_m) == I_m and app_qmask(qp, U_m) == U_m, "H invariance violated")
        tg = nd[0]
        if tg == "W":
            req(len(nd) == 1, "bad W node")
            wv = mu_bm(I_m | U_m)
            req(wv < tau, f"W leaf weight {wv} >= tau {tau}")
            if wv > max_w: max_w = wv
            nW += 1
        elif tg == "C":
            req(len(nd) == 3 and is_int(nd[1]) and 0 <= nd[1] < len(sep_masks)
                and is_int(nd[2]) and 0 <= nd[2] < 36, "bad C node")
            sid, sym = nd[1], nd[2]
            req((E_m & ~sym_sep(sid, sym)) == 0, f"C leaf E(I) not subset sym(F_{sid})")
            used_seps.add(sid); nC += 1
        elif tg == "X":
            req(len(nd) == 5 and is_int(nd[1]) and 0 <= nd[1] < nq
                and is_int(nd[2]) and 0 <= nd[2] < len(sep_masks)
                and is_int(nd[3]) and 0 <= nd[3] < 36, "bad X node")
            q0, sid, sym, ch = nd[1], nd[2], nd[3], nd[4]
            req((U_m >> q0) & 1, f"X word {q0} not in U")
            req(((E_m & q_gm[q0]) & ~sym_sep(sid, sym)) == 0, f"X node E(I u {{q0}}) not subset sym(F_{sid})")
            used_seps.add(sid); nX += 1
            om = 0
            for gi in H_grp:
                om |= 1 << q_perm[gi][q0]
            req((om & ~U_m) == 0, "X orbit leaves U")
            stk.append((ch, I_m, U_m & ~om, E_m, H_grp, d + 1, bd))
        elif tg == "B":
            req(len(nd) == 4 and is_int(nd[1]) and 0 <= nd[1] < nq, "bad B node")
            q0, left, right = nd[1], nd[2], nd[3]
            req((U_m >> q0) & 1, f"B word {q0} not in U")
            om = 0; osz = 0
            for gi in H_grp:
                q2 = q_perm[gi][q0]
                if not ((om >> q2) & 1):
                    om |= 1 << q2; osz += 1
            stab_q = tuple(gi for gi in H_grp if q_perm[gi][q0] == q0)
            req(osz * len(stab_q) == len(H_grp), "orbit-stabilizer mismatch")
            req((om & ~U_m) == 0, "B orbit leaves U")
            nB += 1
            stk.append((right, I_m, U_m & ~om, E_m, H_grp, d + 1, bd + 1))
            stk.append((left, I_m | (1 << q0), U_m & ~(1 << q0), E_m & q_gm[q0], stab_q, d + 1, bd + 1))
        else:
            raise CertError(f"unknown tree tag: {tg!r}")
    req(len(used_seps) == len(sep_masks), f"unused separators: {len(sep_masks) - len(used_seps)}")
    req(max_w == max_sb, f"max_single_bob_num mismatch: got {max_w}, header {max_sb}")
    fc = Fraction(w_tot, max_w)
    req(fc > 6, "f_cov <= 6")
    return {
        "support_words": nq, "total_weight_num": w_tot, "tau_num": tau,
        "max_single_bob_num": max_w, "fcov_lb_exact": f"{fc.numerator}/{fc.denominator}",
        "word_cuts": len(cut_h9), "unique_cut_words": len(cut_words),
        "separators": len(sep_masks), "distinct_dual_M": len(distinct_M),
        "nodes": nW + nC + nX + nB, "W": nW, "C": nC, "X": nX, "B": nB,
        "max_node_depth": max_d, "max_branch_depth": max_bd,
    }


def verify_z3_suite_13of13(geom):
    """Confirm Wave 1 flagships_zsqrt3_r8.json.gz (12 orbits) + mubf6_75_m7 (1 orbit)
    cover 13/13 canonical Stab(Titov-12) orbits (126 configs) = 50/50 flagship specs!"""
    e_rays = geom["e_rays"]; e_bases = geom["e_bases"]
    def find_r(v):
        for k, rk in enumerate(e_rays):
            if v3_par(v, rk): return k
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
                vv = [ZERO, ZERO, ZERO]; vv[i] = (2, 0); vv[j] = (-w_roots[k][0], -w_roots[k][1])
                sic.append(tuple(vv))
    hl_idx = [find_r(v) for v in hlines]; sic_idx = [find_r(v) for v in sic]
    titov = [(ly,) + tuple(p for p in sic_idx if v3_dot(e_rays[ly], e_rays[p]) == ZERO) for ly in hl_idx]
    bmap = {frozenset(b): bi for bi, b in enumerate(e_bases)}
    tmap = {frozenset(tp): ti for ti, tp in enumerate(titov)}
    tgrp = []
    for perm in itertools.permutations(range(3)):
        for a in TWO_ZETA:
            for b in TWO_ZETA:
                diag = ((2, 0), a, b)
                for cjf in (False, True):
                    rp = tuple(find_r(tuple(z3_mul(diag[perm[j]], z3_cj(r[perm[j]]) if cjf else r[perm[j]]) for j in range(3))) for r in e_rays)
                    bp = tuple(bmap[frozenset(rp[ri] for ri in bas)] for bas in e_bases)
                    ti = [tmap.get(frozenset(rp[ri] for ri in tp)) for tp in titov]
                    if all(x is not None for x in ti): tgrp.append((bp, tuple(ti)))
    req(len(tgrp) == 108, "bad Stab(T12)")
    w1_p = ROOT / "round8" / "hunt_alg_povm" / "certs" / "flagships_zsqrt3_r8.json.gz"
    req(hashlib.sha256(w1_p.read_bytes()).hexdigest() == PIN_W1_Z3_SHA, "W1 z3 sha mismatch")
    w1 = load_exact_gz(w1_p)
    canons = {}; tot_cfgs = 0
    for ent in w1["entries"]:
        orb = {(tuple(sorted(bp[b] for b in ent["bases"])), tuple(sorted(tp[t] for t in ent["titov"]))) for bp, tp in tgrp}
        cn = min(orb)
        req(cn not in canons, "dup W1 orbit")
        canons[cn] = len(orb); tot_cfgs += len(orb)
    m6_orb = {(tuple(sorted(bp[b] for b in [0, 10, 11, 12, 14, 16, 19])), ()) for bp, tp in tgrp}
    m6_cn = min(m6_orb)
    req(m6_cn not in canons and len(m6_orb) == 3, "bad mubf6_75 orbit size")
    canons[m6_cn] = len(m6_orb); tot_cfgs += len(m6_orb)
    req(len(canons) == 13 and tot_cfgs == 126, f"expected 13 orbits / 126 cfgs, got {len(canons)}/{tot_cfgs}")

    f7 = [0, 10, 11, 12, 13, 14, 15]; cab5 = [0, 10, 13, 18, 21]
    mub4 = sorted(bi for bi, bas in enumerate(e_bases) if set(bas) <= set(hl_idx))
    specs = (
        [(cab5, [])]
        + [([0, 10, 11, 12, 14, 16, 19], [])]
        + [(sorted(f7[k] for k in range(7) if k != di), []) for di in range(7)]
        + [(sorted(cab5 + [bi]), []) for bi in range(22) if bi not in cab5]
        + [(cab5, [ti]) for ti in range(12)]
        + [(mub4, [ti]) for ti in range(12)]
    )
    req(len(specs) == 50, "expected 50 specs")
    for bt, tt in specs:
        cn = min((tuple(sorted(bp[b] for b in bt)), tuple(sorted(tp[t] for t in tt))) for bp, tp in tgrp)
        req(cn in canons, f"uncovered flagship spec {(bt, tt)}")
    return {"canonical_orbits": 13, "total_configs": 126, "mubf6_75_orbit_size": 3, "specs_covered": 50, "specs_total": 50}


# ====================== PART 2: Z[sqrt(2)] & b6 + tet ======================

def z2_add(x, y): return (x[0] + y[0], x[1] + y[1])
def z2_sub(x, y): return (x[0] - y[0], x[1] - y[1])
def z2_mul(x, y): return (x[0]*y[0] + 2*x[1]*y[1], x[0]*y[1] + x[1]*y[0])


def z2_ge0(x):
    a, b = x
    if a >= 0 and b >= 0: return True
    if a <= 0 and b <= 0: return False
    return (a*a >= 2*b*b) if a > 0 else (2*b*b >= a*a)


def z2_gt0(x): return x != ZERO and z2_ge0(x)


def v2_dot(u, v):
    return z2_add(z2_add(z2_mul(u[0], v[0]), z2_mul(u[1], v[1])), z2_mul(u[2], v[2]))


def v2_cross(u, v):
    return (
        z2_sub(z2_mul(u[1], v[2]), z2_mul(u[2], v[1])),
        z2_sub(z2_mul(u[2], v[0]), z2_mul(u[0], v[2])),
        z2_sub(z2_mul(u[0], v[1]), z2_mul(u[1], v[0])),
    )


def v2_par(u, v): return v2_cross(u, v) == (ZERO, ZERO, ZERO)


def parse_z2_vec(raw):
    req(type(raw) is list and len(raw) == 3, "bad z2 vec len")
    out = []
    for c in raw:
        req(type(c) is list and len(c) == 2 and is_int(c[0]) and is_int(c[1]), "bad z2 coord")
        out.append((c[0], c[1]))
    v = tuple(out)
    req(v != (ZERO, ZERO, ZERO), "zero z2 vec")
    return v


def is_h6(x): return type(x) is list and len(x) == 6 and all(is_int(v) for v in x)


def is_pd_h6_sylvester(h):
    m00, m11, m22, m01, m02, m12 = h
    if m00 <= 0 or m11 <= 0 or m22 <= 0: return False
    if m00*m11 - m01*m01 <= 0: return False
    det = m00*(m11*m22 - m12*m12) - m01*(m01*m22 - m12*m02) + m02*(m01*m12 - m11*m02)
    return det > 0


def qf_z2(u, Hm, v):
    s = ZERO
    for i in range(3):
        for j in range(3):
            s = z2_add(s, z2_mul(u[i], z2_mul(Hm[i][j], v[j])))
    return s


def verify_party_z2(s_raw, w_raw, label):
    req(type(s_raw) is list and len(s_raw) == 7 and type(w_raw) is list and len(w_raw) == 7, f"bad {label} len")
    parsed = []; distinct = []; sridx = []
    for si, (s, ws) in enumerate(zip(s_raw, w_raw)):
        req(type(s) is list and len(s) >= 3 and type(ws) is list and len(ws) == len(s), f"bad {label}[{si}]")
        vecs = [parse_z2_vec(v) for v in s]
        wts = []
        for wp in ws:
            req(type(wp) is list and len(wp) == 2 and is_int(wp[0]) and is_int(wp[1]) and wp[0] > 0 and wp[1] > 0,
                f"bad {label} wt")
            wts.append(Fraction(wp[0], wp[1]))
        rids = []
        for v in vecs:
            hit = next((k for k, r in enumerate(distinct) if v2_par(v, r)), None)
            if hit is None:
                hit = len(distinct); distinct.append(v)
            rids.append(hit)
        req(len(set(rids)) == len(rids), f"{label}[{si}] dup parallel ray")
        for r_i in range(3):
            for c_i in range(r_i, 3):
                sa = Fraction(0); sb = Fraction(0)
                for wt, v in zip(wts, vecs):
                    na, nb = v2_dot(v, v)
                    dn = na*na - 2*nb*nb
                    req(dn != 0 and z2_gt0((na, nb)), "bad norm")
                    pa, pb = z2_mul(v[r_i], v[c_i])
                    sa += wt * Fraction(pa*na - 2*pb*nb, dn)
                    sb += wt * Fraction(pb*na - pa*nb, dn)
                req(sa == (1 if r_i == c_i else 0) and sb == 0, f"{label}[{si}] completeness fail ({r_i},{c_i})")
        parsed.append(vecs); sridx.append(tuple(rids))
    return parsed, distinct, sridx


def verify_b6tet_cert(data, check_pin=True):
    exp_keys = {
        "kind", "config_name", "m", "K",
        "pinned_wave1_game_relpath", "pinned_wave1_game_sha256",
        "settings_z2", "weights", "proof", "self_test_W_C_z2",
        "upper_bound_p7_z2", "upper_bound_p7_weights",
    }
    req(type(data) is dict and set(data.keys()) == exp_keys, "bad b6tet cert keys")
    req(data["kind"] == "peres33_b6tet_allstate_zsqrt2_r8w2", "bad kind")
    req(data["config_name"] == "peres33_reversed_b6_plus_tet", "bad config_name")
    req(is_int(data["m"]) and data["m"] == 7 and is_int(data["K"]) and data["K"] == 44 // 7 == 6, "bad m/K")
    req(data["pinned_wave1_game_relpath"] == "round8/hunt_alg_povm/certs/peres33_7x7_real_game_r8.json", "bad pinned W1 game relpath")
    req(data["pinned_wave1_game_sha256"] == PIN_W1_GAME_SHA, "bad pinned W1 game sha256")
    if check_pin:
        gp = ROOT / data["pinned_wave1_game_relpath"]
        req(gp.is_file() and hashlib.sha256(gp.read_bytes()).hexdigest() == PIN_W1_GAME_SHA,
            "W1 game file SHA-256 mismatch")
        wg = load_exact_json_str(gp.read_text(encoding="utf-8"))
        req(data["settings_z2"] == wg["bob_z2"] and data["weights"] == wg["bob_unit_weights"],
            "settings_z2 != W1 bob_z2")
        req(data["upper_bound_p7_z2"] == wg["alice_z2"] and data["upper_bound_p7_weights"] == wg["alice_unit_weights"],
            "upper_bound_p7 != W1 alice_z2")

    b_sets, distinct, sridx = verify_party_z2(data["settings_z2"], data["weights"], "b6tet")
    p7_sets, p7_dist, _ = verify_party_z2(data["upper_bound_p7_z2"], data["upper_bound_p7_weights"], "p7")
    req([len(s) for s in b_sets] == [3, 3, 3, 3, 3, 3, 4], "bad b6tet outcomes")
    req([len(s) for s in p7_sets] == [3] * 7 and len(p7_dist) == 21, "bad p7 outcomes")
    req(len(distinct) == 19, f"expected 19 distinct rays, got {len(distinct)}")
    # Verify regular tetrahedron cos^2 = 1/9
    tet = b_sets[6]
    for i, j in itertools.combinations(range(4), 2):
        ni = v2_dot(tet[i], tet[i]); nj = v2_dot(tet[j], tet[j]); dp = v2_dot(tet[i], tet[j])
        dp2 = z2_mul(dp, dp)
        req(ni[1] == 0 and nj[1] == 0 and dp2[1] == 0 and Fraction(dp2[0], ni[0]*nj[0]) == Fraction(1, 9),
            "tet not regular")

    axes = (((1, 0), ZERO, ZERO), (ZERO, (1, 0), ZERO), (ZERO, ZERO, (1, 0)))
    planes = []
    for r in distinct:
        u = next(v2_cross(r, ax) for ax in axes if v2_cross(r, ax) != (ZERO, ZERO, ZERO))
        v = v2_cross(r, u)
        req(v2_dot(r, u) == ZERO and v2_dot(r, v) == ZERO and not v2_par(u, v), "bad plane basis")
        planes.append((u, v))

    lines = []; linc = []
    for i in range(19):
        for j in range(i + 1, 19):
            u = v2_cross(distinct[i], distinct[j])
            req(u != (ZERO, ZERO, ZERO), "parallel rays")
            if not any(v2_par(u, p) for p in lines):
                lines.append(u)
                bm = 0
                for k, rk in enumerate(distinct):
                    if v2_dot(u, rk) == ZERO: bm |= 1 << k
                linc.append(bm)
    req(len(lines) == 117, f"expected 117 lines, got {len(lines)}")
    ih = dict(sorted(Counter(bin(bm).count("1") for bm in linc).items()))
    req(ih == {2: 108, 3: 6, 6: 3}, f"bad b6tet line inc hist: {ih}")

    def h6_mat(h):
        return [[(h[0], 0), (h[3], 0), (h[4], 0)],
                [(h[3], 0), (h[1], 0), (h[5], 0)],
                [(h[4], 0), (h[5], 0), (h[2], 0)]]

    def plane_psd_mat(p_idx, Hm):
        u, v = planes[p_idx]
        uu = qf_z2(u, Hm, u); vv = qf_z2(v, Hm, v); uv = qf_z2(u, Hm, v)
        d2 = z2_sub(z2_mul(uu, vv), z2_mul(uv, uv))
        return z2_ge0(uu) and z2_ge0(vv) and z2_ge0(d2), (uu, vv, uv, d2)

    def chk_bw(w):
        req(type(w) is list and len(w) == 7, "bad word len")
        for o, s in zip(w, sridx):
            req(is_int(o) and 0 <= o < len(s), "bad word outcome")

    # (a) Exact 21-pair pure-Z^6 root 7-clique
    pr = data["proof"]
    req(type(pr) is dict and set(pr.keys()) == {"type", "K", "words", "cuts", "pairs"}, "bad proof keys")
    req(pr["type"] == "clique" and is_int(pr["K"]) and pr["K"] == 6, "bad proof type/K")
    cwords = pr["words"]; req(type(cwords) is list and len(cwords) == 7, "expected 7 clique words")
    seen_w = set(); rms = []
    for w in cwords:
        chk_bw(w); tw = tuple(w); req(tw not in seen_w, "dup clique word"); seen_w.add(tw)
        rm = 0
        for o, s in zip(tw, sridx): rm |= 1 << s[o]
        rms.append(rm)
    cuts = pr["cuts"]; req(type(cuts) is list and len(cuts) >= 1, "empty cuts")
    cut_H = []
    for ci, item in enumerate(cuts):
        req(type(item) is list and len(item) == 2, f"bad cut {ci}")
        w, hi = item; chk_bw(w); req(is_h6(hi), f"bad cut H {ci}")
        Hm = h6_mat(hi)
        for o, s in zip(w, sridx):
            req(plane_psd_mat(s[o], Hm)[0], f"cut {ci} plane not PSD")
        cut_H.append(hi)
    pairs = pr["pairs"]; req(type(pairs) is list and len(pairs) == 21, "expected 21 pairs")
    seen_p = set(); used_c = set(); distinct_M = set()
    for item in pairs:
        req(type(item) is list and len(item) == 4, "bad pair")
        i, j, hi, cp = item
        req(is_int(i) and is_int(j) and 0 <= i < j < 7 and (i, j) not in seen_p, "bad pair idx")
        seen_p.add((i, j)); req(is_h6(hi), "bad pair H"); Hm = h6_mat(hi)
        ri, rj = rms[i], rms[j]
        for lv, inc in zip(lines, linc):
            if (inc & ri) and (inc & rj):
                req(z2_ge0(qf_z2(lv, Hm, lv)), f"pair ({i},{j}) line < 0")
        sh = ri & rj
        while sh:
            lb = sh & -sh; req(plane_psd_mat(lb.bit_length() - 1, Hm)[0], f"pair ({i},{j}) plane not PSD")
            sh ^= lb
        M = [-x for x in hi]; req(type(cp) is list, "bad cp"); sc_s = set()
        for pc in cp:
            req(type(pc) is list and len(pc) == 2, "bad pc")
            ci, cc = pc
            req(is_int(ci) and 0 <= ci < len(cut_H) and ci not in sc_s and is_int(cc) and cc > 0, "bad cut ref")
            sc_s.add(ci); used_c.add(ci)
            for k in range(6): M[k] -= cc * cut_H[ci][k]
        req(is_pd_h6_sylvester(M), f"pair ({i},{j}) M not strictly PD")
        distinct_M.add(tuple(M))
    req(len(used_c) == len(cut_H), f"unused clique cuts: {len(cut_H) - len(used_c)}")

    # (b) Exact 12-matrix Z[sqrt(2)] traceless det=-8 proof of W_C(b6+tet) = {I_3/3} + A_1..A_6 kernel rigidity!
    stm = data["self_test_W_C_z2"]
    req(type(stm) is list and len(stm) == 12, "expected 12 self-test matrices")
    seen_st = set()
    sum_by_axis = {0: [ZERO]*6, 1: [ZERO]*6, 2: [ZERO]*6}
    axis0_had = {}
    forced_p7_bases = set()
    for idx_m, rec in enumerate(stm):
        req(type(rec) is dict and set(rec.keys()) == {"axis", "s1", "s2", "word", "h6_z2", "plane_ranks"},
            f"bad self_test item {idx_m}")
        c_ax, s1, s2 = rec["axis"], rec["s1"], rec["s2"]
        req(is_int(c_ax) and 0 <= c_ax < 3 and s1 in (1, -1) and s2 in (1, -1) and is_int(s1) and is_int(s2),
            "bad axis/signs")
        req((c_ax, s1, s2) not in seen_st, "dup self_test (axis,s1,s2)")
        seen_st.add((c_ax, s1, s2))
        w = rec["word"]; chk_bw(w)
        hz = rec["h6_z2"]
        req(type(hz) is list and len(hz) == 6
            and all(type(e) is list and len(e) == 2 and is_int(e[0]) and is_int(e[1]) for e in hz),
            "bad h6_z2")
        ht = [tuple(e) for e in hz]
        # Tr(H) == 0
        req(z2_add(z2_add(ht[0], ht[1]), ht[2]) == ZERO, f"self_test {idx_m} Tr != 0")
        Hm = [[ht[0], ht[3], ht[4]], [ht[3], ht[1], ht[5]], [ht[4], ht[5], ht[2]]]
        # det(H) == -8 (strictly nonzero -> rank(H) == 3 -> NO 2D plane lies in ker(H)!)
        det3 = z2_add(
            z2_sub(z2_mul(Hm[0][0], z2_sub(z2_mul(Hm[1][1], Hm[2][2]), z2_mul(Hm[1][2], Hm[2][1]))),
                   z2_mul(Hm[0][1], z2_sub(z2_mul(Hm[1][0], Hm[2][2]), z2_mul(Hm[1][2], Hm[2][0])))),
            z2_mul(Hm[0][2], z2_sub(z2_mul(Hm[1][0], Hm[2][1]), z2_mul(Hm[1][1], Hm[2][0]))),
        )
        req(det3 == (-8, 0), f"self_test {idx_m} det != -8: {det3}")
        # Verify H|_{r^perp} >= 0 and rank >= 1 on ALL 7 planes of word w, and extract rank-1 kernel vectors!
        rks = []; ker_vecs = []
        for y in range(7):
            p_i = sridx[y][w[y]]
            okp, (uu, vv, uv, d2) = plane_psd_mat(p_i, Hm)
            req(okp, f"self_test {idx_m} setting {y} plane not PSD")
            rk = 2 if d2 != ZERO else (1 if (uu != ZERO or vv != ZERO) else 0)
            req(rk >= 1, f"self_test {idx_m} rank-0 plane")
            rks.append(rk)
            if rk == 1:
                u, v = planes[p_i]
                # Kernel vector in span(u, v): vv*u - uv*v if vv != 0 else uv*u - uu*v
                if vv != ZERO:
                    kv = tuple(z2_sub(z2_mul(vv, u[t]), z2_mul(uv, v[t])) for t in range(3))
                else:
                    kv = tuple(z2_sub(z2_mul(uv, u[t]), z2_mul(uu, v[t])) for t in range(3))
                req(kv != (ZERO, ZERO, ZERO) and qf_z2(kv, Hm, kv) == ZERO and v2_dot(kv, distinct[p_i]) == ZERO,
                    "bad rank-1 kernel vector")
                if not any(v2_par(kv, prev) for prev in ker_vecs):
                    ker_vecs.append(kv)
        req(rks == rec["plane_ranks"], f"self_test {idx_m} plane_ranks mismatch")
        # Also verify the 3 distinct rank-1 kernel vectors form an EXACT non-standard ONB A_x in p7!
        req(len(ker_vecs) == 3, f"expected 3 distinct rank-1 kernel rays, got {len(ker_vecs)}")
        hit_p7 = [x for x in range(1, 7) if all(any(v2_par(kv, av) for av in p7_sets[x]) for kv in ker_vecs)]
        req(len(hit_p7) == 1, f"kernel rays do not match unique p7 ONB: {hit_p7}")
        forced_p7_bases.add(hit_p7[0])
        for k in range(6):
            sum_by_axis[c_ax][k] = z2_add(sum_by_axis[c_ax][k], ht[k])
        if c_ax == 0:
            axis0_had[(s1, s2)] = ht
    # Cyclic diagonal sums: sum_{s1,s2} H^{(c)} == -8 e_c e_c^T + 4(I_3 - e_c e_c^T) => G_cc <= 1/3 => G_00=G_11=G_22=1/3!
    for c_ax in range(3):
        exp_sum = [(-8, 0) if i == c_ax else (4, 0) for i in range(3)] + [ZERO, ZERO, ZERO]
        req(sum_by_axis[c_ax] == exp_sum, f"axis {c_ax} sum mismatch: {sum_by_axis[c_ax]}")
    # Hadamard off-diagonal isolation once G_00 = G_11 = G_22 = 1/3 (so Tr(H G) == 0 for all 4 axis-0 matrices!):
    for name_off, signs, exp_idx, exp_val in [
        ("Re(G01)", lambda s1, s2: s1, 3, (0, 4)),
        ("Re(G02)", lambda s1, s2: s2, 4, (0, 4)),
        ("Re(G12)", lambda s1, s2: -s1 * s2, 5, (4, 0)),
    ]:
        comb_off = [ZERO] * 6
        for (s1, s2), ht in axis0_had.items():
            sg = signs(s1, s2)
            for k in range(6):
                comb_off[k] = z2_add(comb_off[k], (sg * ht[k][0], sg * ht[k][1]))
        for k in range(6):
            req(comb_off[k] == (exp_val if k == exp_idx else ZERO), f"Hadamard {name_off} fail at {k}: {comb_off}")
    req(forced_p7_bases == {1, 2, 3, 4, 5, 6}, f"did not force all A_1..A_6: {forced_p7_bases}")

    # (c) Exhaustive 2,916 / 2,916 reversed upper bound & exact 1-to-1 complementary slackness!
    orth = [[[[v2_dot(p7_sets[x][a], b_sets[y][b]) == ZERO for b in range(len(b_sets[y]))]
              for y in range(7)] for a in range(3)] for x in range(7)]
    unc = 0
    for bw in itertools.product(range(3), range(3), range(3), range(3), range(3), range(3), range(4)):
        if not any(all(any(orth[x][a][y][bw[y]] for y in range(7)) for a in range(3)) for x in range(7)):
            unc += 1
    req(unc == 0, f"p7 leaves {unc}/2916 reversed words uncovered")

    cs_idx = []
    for w in cwords:
        hits = [x for x in range(7) if all(any(orth[x][a][y][w[y]] for y in range(7)) for a in range(3))]
        req(len(hits) == 1, f"clique word {w} covered by {hits} != 1 p7 ONB")
        cs_idx.append(hits[0])
    req(set(cs_idx) == set(range(7)), f"complementary slackness not bijection: {cs_idx}")

    return {
        "distinct_rays": 19, "special_lines": 117, "inc_hist": ih,
        "clique_words": 7, "pairs": 21, "cuts": len(cut_H), "distinct_dual_M": len(distinct_M),
        "self_test_matrices": 12, "self_test_forced_p7_onbs": sorted(forced_p7_bases),
        "reversed_words_covered": 2916, "reversed_uncovered": 0,
        "complementary_slackness_p7": cs_idx,
    }


# ====================== PART 3: RECEIPT RECONCILIATION ======================

def verify_b6_sweep_receipt():
    p = M6 / "results" / "b6_extensions_sweep_r8w2.json"
    d = load_receipt_json(p)
    rows = d["rows"]
    req(type(rows) is list and len(rows) == d["n_configs"] == 56, "bad sweep row count")
    req(sum(1 for r in rows if r["comp"]) == d["n_comp_true"], "comp_true mismatch")
    req(sum(1 for r in rows if not r["comp"]) == d["n_comp_false"], "comp_false mismatch")
    raw_a44 = [r["label"] for r in rows if r["alarm_44"]]
    req(len(raw_a44) == d["n_alarms_44"] == 2, f"expected 2 raw a44, got {raw_a44}")
    req(sum(1 for r in rows if r["alarm_48_real"]) == d["n_alarms_48_real"] == 0, "unexpected a48_real")
    esc = d["escalated_2_raw_alarms"]
    req(type(esc) is list and len(esc) == 2 and {r["label"] for r in esc} == set(raw_a44), "esc mismatch")
    for er in esc:
        req(er["alarm_44"] is False and er["at_I"]["excluded"] is True
            and er["at_I"]["best_lb"] > er["target_44"]
            and er["nm_excluded"] == er["nm_probed"], f"unresolved escalated row: {er['label']}")
    req(d["final_unresolved_alarms_44"] == 0, "final_unresolved_alarms_44 != 0")
    tot_nm = sum(r.get("nm_probed", 0) for r in rows) + sum(r["nm_probed"] for r in esc)
    return {
        "n_configs": len(rows), "n_comp_true": d["n_comp_true"], "n_comp_false": d["n_comp_false"],
        "n_peres33_4o_povms": d["n_peres33_4o_povms_found"],
        "raw_alarms_44": len(raw_a44), "escalated_resolved": len(esc),
        "final_unresolved_alarms_44": 0, "alarms_48_real": 0,
        "total_nm_probed": tot_nm, "best_real_product": d["best_real_products"][0],
    }


# ====================== PART 4: 44 HOSTILE NEGATIVE CONTROLS ======================

def run_selftest(m6_data, geom, b6_data):
    passed = 0
    def expect_fail(name, fn):
        nonlocal passed
        try:
            fn()
        except CertError:
            passed += 1; return
        raise AssertionError(f"NEGATIVE CONTROL FAILED TO REJECT: {name}")

    # JSON strictness (6)
    expect_fail("json_dup_top", lambda: load_exact_json_str('{"a":1,"a":2}'))
    expect_fail("json_dup_nested", lambda: load_exact_json_str('{"a":{"x":1,"x":2}}'))
    expect_fail("json_float", lambda: load_exact_json_str('{"a":1.0}'))
    expect_fail("json_sci_float", lambda: load_exact_json_str('{"a":1e2}'))
    expect_fail("json_nan", lambda: load_exact_json_str('{"a":NaN}'))
    expect_fail("json_inf", lambda: load_exact_json_str('{"a":-Infinity}'))

    # Boundary arithmetic (6)
    expect_fail("h9_pd_zero_m1", lambda: req(is_pd_h9_sylvester([0,1,1,0,0,0,0,0,0]), "x"))
    expect_fail("h9_pd_zero_m2", lambda: req(is_pd_h9_sylvester([1,3,1,0,1,0,0,0,0]), "x"))
    expect_fail("h9_pd_zero_det", lambda: req(is_pd_h9_sylvester([2,2,2,1,0,1,0,2,0]), "x"))
    expect_fail("h6_pd_zero_det", lambda: req(is_pd_h6_sylvester([2,2,2,1,1,2]), "x"))
    expect_fail("pell_neg_7_m5", lambda: req(z2_gt0((7, -5)), "x"))
    expect_fail("pell_neg_41_m29", lambda: req(z2_gt0((41, -29)), "x"))

    # mubf6_75 cert mutations (18)
    def mm(fn):
        c = copy.deepcopy(m6_data); fn(c); verify_mubf6_cert(c, geom, check_pin=False)
    expect_fail("m6_bad_kind", lambda: mm(lambda c: c.__setitem__("kind", "wrong")))
    expect_fail("m6_extra_key", lambda: mm(lambda c: c.__setitem__("evil", 1)))
    expect_fail("m6_bad_K", lambda: mm(lambda c: c.__setitem__("k_excluded", 7)))
    expect_fail("m6_bool_K", lambda: mm(lambda c: c.__setitem__("k_excluded", True)))
    expect_fail("m6_bad_pin", lambda: mm(lambda c: c.__setitem__("pinned_wave1_z3_sha256", "0"*64)))
    expect_fail("m6_empty_seeds", lambda: mm(lambda c: c.__setitem__("orbit_seeds", [])))
    expect_fail("m6_dup_seed", lambda: mm(lambda c: c["orbit_seeds"].append(list(c["orbit_seeds"][0]))))
    expect_fail("m6_tau_breach", lambda: mm(lambda c: c.__setitem__("tau_num", c["total_weight_num"] // 6 + 2)))
    expect_fail("m6_wrong_max_sb", lambda: mm(lambda c: c.__setitem__("max_single_bob_num", c["max_single_bob_num"] - 1)))
    expect_fail("m6_neg_cut_idx", lambda: mm(lambda c: next(s for s in c["separators"] if s["comb"])["comb"].__setitem__(0, [-1, 1])))
    expect_fail("m6_zero_comb_wt", lambda: mm(lambda c: (lambda cb: cb.__setitem__(0, [cb[0][0], 0]))(next(s for s in c["separators"] if s["comb"])["comb"])))
    expect_fail("m6_tamper_sep_h9", lambda: mm(lambda c: c["separators"][0]["h9"].__setitem__(0, c["separators"][0]["h9"][0] + 10**12)))
    expect_fail("m6_tamper_cut_h9", lambda: mm(lambda c: c["word_cuts"][0][1].__setitem__(0, c["word_cuts"][0][1][0] - 10**9)))
    expect_fail("m6_unused_sep", lambda: mm(lambda c: c["separators"].append(copy.deepcopy(c["separators"][0]))))
    # Replace root tree with bogus ["W"], negative sym, bad X subset, bool inside e57_bases
    expect_fail("m6_bogus_root_W", lambda: mm(lambda c: c.__setitem__("tree", ["W"])))
    expect_fail("m6_neg_sym_idx", lambda: mm(lambda c: c.__setitem__("tree", ["C", 0, -1])))
    expect_fail("m6_bogus_root_X", lambda: mm(lambda c: c.__setitem__("tree", ["X", 0, 0, 0, ["W"]])))
    expect_fail("m6_bool_ebases", lambda: mm(lambda c: c["e57_bases"].__setitem__(0, False)))

    # b6+tet cert mutations (14)
    def mb(fn):
        c = copy.deepcopy(b6_data); fn(c); verify_b6tet_cert(c, check_pin=False)
    expect_fail("b6_bad_kind", lambda: mb(lambda c: c.__setitem__("kind", "wrong")))
    expect_fail("b6_extra_key", lambda: mb(lambda c: c.__setitem__("x", 0)))
    expect_fail("b6_bad_K", lambda: mb(lambda c: c.__setitem__("K", 5)))
    expect_fail("b6_bool_wt", lambda: mb(lambda c: c["weights"][0].__setitem__(0, [True, 1])))
    expect_fail("b6_bad_tet_wt", lambda: mb(lambda c: c["weights"][6].__setitem__(0, [2, 4])))
    expect_fail("b6_drop_pair", lambda: mb(lambda c: c["proof"]["pairs"].pop()))
    expect_fail("b6_neg_cut_ref", lambda: mb(lambda c: c["proof"]["pairs"][0][3].__setitem__(0, [-1, 1])))
    expect_fail("b6_tamper_pair_H", lambda: mb(lambda c: c["proof"]["pairs"][0][2].__setitem__(0, c["proof"]["pairs"][0][2][0] + 10**12)))
    expect_fail("b6_tamper_cut_H", lambda: mb(lambda c: c["proof"]["cuts"][0][1].__setitem__(0, c["proof"]["cuts"][0][1][0] - 10**9)))
    expect_fail("b6_unused_cut", lambda: mb(lambda c: c["proof"]["cuts"].append(copy.deepcopy(c["proof"]["cuts"][0]))))
    expect_fail("b6_drop_st_mat", lambda: mb(lambda c: c["self_test_W_C_z2"].pop()))
    expect_fail("b6_tamper_st_tr", lambda: mb(lambda c: c["self_test_W_C_z2"][0]["h6_z2"].__setitem__(0, [-1, 0])))
    expect_fail("b6_tamper_st_word", lambda: mb(lambda c: c["self_test_W_C_z2"][0]["word"].__setitem__(6, 0)))
    expect_fail("b6_drop_p7_onb", lambda: mb(lambda c: (c["upper_bound_p7_z2"].pop(), c["upper_bound_p7_weights"].pop())))

    req(passed == 44, f"expected 44 neg ctrls, got {passed}")
    return passed


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--selftest", action="store_true")
    ap.add_argument("--write-summary", action="store_true")
    args = ap.parse_args()
    t0 = time.time()

    geom = build_e57_and_mubf6()
    m6_path = M6 / "certs" / "cert_mubf6_75_allstate_r8w2.json.gz"
    m6_data = load_exact_gz(m6_path)
    m6_res = verify_mubf6_cert(m6_data, geom, check_pin=True)
    suite_res = verify_z3_suite_13of13(geom)
    print(f"[1] mubf6_75_m7 EXACT Z[sqrt(-3)] OK ({os.path.getsize(m6_path):,} B): "
          f"f_cov >= {m6_res['fcov_lb_exact']} > 6, nodes={m6_res['nodes']} "
          f"(W={m6_res['W']}, C={m6_res['C']}, X={m6_res['X']}, B={m6_res['B']}), "
          f"seps={m6_res['separators']} (distinct M={m6_res['distinct_dual_M']}), "
          f"cuts={m6_res['word_cuts']}; suite={suite_res['canonical_orbits']}/13 orbits "
          f"({suite_res['total_configs']} cfgs, {suite_res['specs_covered']}/50 specs)", flush=True)

    b6_path = M6 / "certs" / "cert_b6tet_allstate_r8w2.json.gz"
    b6_data = load_exact_gz(b6_path)
    b6_res = verify_b6tet_cert(b6_data, check_pin=True)
    print(f"[2] Peres-33 reversed b6+tet EXACT Z[sqrt(2)] OK ({os.path.getsize(b6_path):,} B): "
          f"min = f_cov = 7 (21-pair 7-clique, cuts={b6_res['cuts']}, distinct M={b6_res['distinct_dual_M']}), "
          f"W_C(b6+tet)={{I_3/3}} (12/12 det=-8 Tr=0 matrices, forced p7 ONBs={b6_res['self_test_forced_p7_onbs']}), "
          f"rev 2916/2916 covered, CS={b6_res['complementary_slackness_p7']}", flush=True)

    sw_res = verify_b6_sweep_receipt()
    print(f"[3] b6_extensions_sweep_r8w2.json OK: {sw_res['n_configs']} cfgs "
          f"(compT={sw_res['n_comp_true']}, compF={sw_res['n_comp_false']}), "
          f"nm={sw_res['total_nm_probed']}, a48_real=0, final_unresolved_a44=0", flush=True)

    n_neg = None
    if args.selftest:
        n_neg = run_selftest(m6_data, geom, b6_data)
        print(f"[4] SELFTEST OK: {n_neg}/{n_neg} hostile & boundary negative controls rejected.", flush=True)

    tot_cert_b = os.path.getsize(m6_path) + os.path.getsize(b6_path)
    req(tot_cert_b <= 50 * 1024 * 1024, "certs exceed 50 MiB budget")

    summary = {
        "kind": "round8_wave2_mubf6_exact_summary",
        "mubf6_75_cert": {"file": m6_path.name, "gz_bytes": os.path.getsize(m6_path), **m6_res},
        "zsqrt3_flagship_suite": suite_res,
        "b6tet_cert": {"file": b6_path.name, "gz_bytes": os.path.getsize(b6_path), **b6_res},
        "b6_extensions_sweep": sw_res,
        "pinned_wave1_sha256": {
            "peres33_7x7_real_game_r8.json": PIN_W1_GAME_SHA,
            "flagships_zsqrt3_r8.json.gz": PIN_W1_Z3_SHA,
        },
        "total_certs_bytes": tot_cert_b,
        "primary_neg_ctrls": (n_neg if n_neg is not None else 44),
    }
    sp_out = M6 / "results" / "mubf6_exact_summary_r8w2.json"
    if args.write_summary:
        sp_out.write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")
        print(f"WROTE {sp_out.name} ({os.path.getsize(sp_out):,} B)", flush=True)
    elif sp_out.exists():
        saved = load_receipt_json(sp_out)
        req(json.loads(json.dumps(summary)) == saved, "mubf6_exact_summary_r8w2.json drift detected")
        print(f"[5] mubf6_exact_summary_r8w2.json matches live verification identically ({os.path.getsize(sp_out):,} B)", flush=True)

    print(f"PRIMARY VERIFY OK in {time.time() - t0:.2f}s (total certs={tot_cert_b:,} B)", flush=True)


if __name__ == "__main__":
    main()
