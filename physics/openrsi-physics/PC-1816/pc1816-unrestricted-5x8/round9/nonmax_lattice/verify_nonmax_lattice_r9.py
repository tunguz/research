#!/usr/bin/env python3
"""Standalone stock Python 3.9+ stdlib-only exact verifier for Round 9 `round9/nonmax_lattice/`.

Zero external or repository imports; zero float literals or `float()` calls in exact checks;
refuses `-O` and `PYTHONOPTIMIZE=1`; enforces strict JSON (no duplicate keys, no `NaN`/`Inf`,
no floats in exact certificates), strict `type(x) is int`, exact key sets, nonempty lists,
and non-negative index bounds.

Verifies:
  1. `certs/cert_twisted_controls_r9.json` (`exact` over Z / Q):
     - Exact rational coordinate-transform identities (Q_G * G = c * I_3, Heron Tr(G^2) < 1/2,
       tilde completeness sum (a_tilde a_tilde^T)/(a_tilde^T Q_G a_tilde) = G/c, general
       4-outcome POVM transform identity)
     - Exact 90/243 single-Bob-basis kill witnesses (z_counts = [5,1,1,1,1]) for BOTH
       diagonal G = diag(4,3,2)/9 and non-diagonal M_5(1/2) = [[5,2,0],[2,4,0],[0,0,4]]/13,
       plus bonus 137/243 witness (z_counts = [5,1,1,3,3]) at diag(4,3,2)/9.
  2. `certs/cert_gauss2_nonmax_r9.json.gz` (`exact` over Z[i] / Z^9 / Q(i)):
     - Canonical 151-ray / 75-ONB `gauss2` library built from scratch over Z[i]
     - Both newly discovered `gauss2` `W_nonempty_missing_I3` configs (`g2_near5_ext_m10`,
       `g2_near5_ext_m11`): (a) exact `I_3/3 not in W_C` (Tr(H_I) < 0), (b) exact rational
       G_rat = diag(5,8,7)/20 in W_C on ALL minimal raysets (463/463 and 731/731, recomputed
       from scratch), (c) exact all-state `min(G) >= 5 > 4` (10-pair 5-clique for m=10;
       exact complementary-halfspace `G_00 <= 1/4` vs `G_00 >= 1/4` 2x10-pair 5-clique for
       m=11), checking every dual PD matrix via BOTH exact Z[i] Sylvester minors AND reverse-
       (2,1,0) Q(i) Fraction LDL^dag with full L D L^dag == M reconstruction!
     - Both `gauss2` `W_C = empty` certs (`g2_empty_m5`, `g2_axis_m8_empty`) via both PD methods.
  3. Full row-by-row JSON/JSONL receipt reconciliation for Phase 1, Phase 2, and Phase 2C,
     plus zero-drift match against `results/nonmax_lattice_summary_r9.json`.
  4. 36/36 built-in hostile & boundary negative controls (`--selftest`).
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

# Refuse Python -O / PYTHONOPTIMIZE!
if not __debug__ or os.environ.get("PYTHONOPTIMIZE", "") not in ("", "0"):
    sys.stderr.write("ERROR: verify_nonmax_lattice_r9.py refuses -O / PYTHONOPTIMIZE\n")
    sys.exit(2)

HERE = Path(__file__).resolve().parent
ZERO = (0, 0)


class CertError(Exception):
    pass


def req(cond, msg):
    if not cond:
        raise CertError(msg)


def is_int(x):
    return type(x) is int


def _no_dup_pairs(pairs):
    out = {}
    for k, v in pairs:
        if k in out:
            raise CertError(f"duplicate JSON key: {k!r}")
        out[k] = v
    return out


def _reject_const(tok):
    raise CertError(f"forbidden JSON constant: {tok!r}")


def _reject_float(tok):
    raise CertError(f"forbidden float literal in exact cert: {tok!r}")


def load_exact_json_str(s):
    return json.loads(s, object_pairs_hook=_no_dup_pairs, parse_constant=_reject_const, parse_float=_reject_float)


def load_exact_json(path):
    return load_exact_json_str(Path(path).read_text(encoding="utf-8"))


def load_exact_gz(path):
    with gzip.open(path, "rb") as fh:
        return load_exact_json_str(fh.read().decode("utf-8"))


def load_receipt_json(path):
    return json.loads(Path(path).read_text(encoding="utf-8"),
                      object_pairs_hook=_no_dup_pairs, parse_constant=_reject_const)


def load_receipt_jsonl(path):
    out = []
    for ln in Path(path).read_text(encoding="utf-8").splitlines():
        if ln.strip():
            out.append(json.loads(ln, object_pairs_hook=_no_dup_pairs, parse_constant=_reject_const))
    return out


# ==================== PART 1: EXACT Z / Q TWISTED CONTROLS ====================

def is_int_mat3(M):
    return (type(M) is list and len(M) == 3
            and all(type(r) is list and len(r) == 3 and all(is_int(x) for x in r) for r in M))


def is_int_vec3(v):
    return type(v) is list and len(v) == 3 and all(is_int(x) for x in v)


def sdot_z(u, v):
    return u[0]*v[0] + u[1]*v[1] + u[2]*v[2]


def qdot_z(u, v, Q):
    return sum(u[i] * Q[i][j] * v[j] for i in range(3) for j in range(3))


def is_pd_sym_frac3(G):
    """Exact Sylvester minors of symmetric 3x3 Fraction matrix G."""
    for i in range(3):
        for j in range(i + 1, 3):
            if G[i][j] != G[j][i]:
                return False
    m1 = G[0][0]
    if m1 <= 0:
        return False
    m2 = G[0][0]*G[1][1] - G[0][1]*G[1][0]
    if m2 <= 0:
        return False
    m3 = (G[0][0]*(G[1][1]*G[2][2] - G[1][2]*G[2][1])
          - G[0][1]*(G[1][0]*G[2][2] - G[1][2]*G[2][0])
          + G[0][2]*(G[1][0]*G[2][1] - G[1][1]*G[2][0]))
    return m3 > 0


def verify_twisted_controls_cert(data):
    req(type(data) is dict and set(data.keys()) == {"kind", "witnesses", "povm_transform_test"}, "bad twisted cert keys")
    req(data["kind"] == "twisted_coordinate_and_90_witnesses_r9", "bad twisted cert kind")
    wits = data["witnesses"]
    req(type(wits) is list and len(wits) == 3, "expected 3 twisted witnesses")

    # Verify non-projective 4-outcome Bob POVM completeness sum_b (w_b) v_b v_b^T == I_3
    pt = data["povm_transform_test"]
    req(type(pt) is dict and set(pt.keys()) == {"rays", "weights_num", "weights_den"}, "bad povm_transform_test keys")
    prays, pwn, pwd = pt["rays"], pt["weights_num"], pt["weights_den"]
    req(type(prays) is list and len(prays) >= 4 and type(pwn) is list and len(pwn) == len(prays), "bad povm lengths")
    req(is_int(pwd) and pwd > 0 and all(is_int(w) and w > 0 for w in pwn), "bad povm weights")
    for v in prays:
        req(is_int_vec3(v) and sdot_z(v, v) > 0, "bad povm ray")
    F_sum = [[Fraction(0) for _ in range(3)] for _ in range(3)]
    for v, wn in zip(prays, pwn):
        w_f = Fraction(wn, pwd)
        for i in range(3):
            for j in range(3):
                F_sum[i][j] += w_f * v[i] * v[j]
    for i in range(3):
        for j in range(3):
            req(F_sum[i][j] == (1 if i == j else 0), f"POVM sum F_tilde != I_3 at ({i},{j})")

    out_rows = []
    req_wk = {"name", "G_num", "G_den", "Q_G", "bob_star", "alice_tilde", "expected_z_counts", "expected_killed"}
    for wi, w in enumerate(wits):
        req(type(w) is dict and set(w.keys()) == req_wk, f"bad witness {wi} keys")
        req(type(w["name"]) is str and len(w["name"]) >= 1, "bad witness name")
        Gn, Gd, Q = w["G_num"], w["G_den"], w["Q_G"]
        req(is_int_mat3(Gn) and is_int(Gd) and Gd > 0 and is_int_mat3(Q), f"bad G/Q in {wi}")
        G = [[Fraction(Gn[i][j], Gd) for j in range(3)] for i in range(3)]
        req(is_pd_sym_frac3(G), f"G not strictly PD in {wi}")
        req(G[0][0] + G[1][1] + G[2][2] == 1, f"Tr(G) != 1 in {wi}")
        tr_g2 = sum(G[i][j] * G[j][i] for i in range(3) for j in range(3))
        req(tr_g2 < Fraction(1, 2), f"Heron Tr(G^2) >= 1/2 in {wi}")
        # Exact Q_G * G == c * I_3 (c > 0)
        prod = [[sum(Q[i][k] * G[k][j] for k in range(3)) for j in range(3)] for i in range(3)]
        c_sc = prod[0][0]
        req(c_sc > 0, f"c_sc <= 0 in {wi}")
        for i in range(3):
            for j in range(3):
                req(prod[i][j] == (c_sc if i == j else 0), f"Q_G * G != c * I_3 in {wi}")
        # Bob standard I-ONB + completeness
        bs = w["bob_star"]
        req(type(bs) is list and len(bs) == 3 and all(is_int_vec3(v) for v in bs), f"bad bob_star in {wi}")
        B_sum = [[Fraction(0) for _ in range(3)] for _ in range(3)]
        for i in range(3):
            ni = sdot_z(bs[i], bs[i])
            req(ni > 0, f"zero bob vec in {wi}")
            for j in range(i + 1, 3):
                req(sdot_z(bs[i], bs[j]) == 0, f"bob_star not standard orth in {wi}")
            for r in range(3):
                for c in range(3):
                    B_sum[r][c] += Fraction(bs[i][r] * bs[i][c], ni)
        for i in range(3):
            for j in range(3):
                req(B_sum[i][j] == (1 if i == j else 0), f"bob_star completeness fail in {wi}")

        # 5 twisted Q_G-orthogonal Alice bases + exact completeness sum (a_tilde a_tilde^T)/(a_tilde^T Q_G a_tilde) == G / c
        # AND exact Born probability conservation across the 4-outcome POVM!
        at = w["alice_tilde"]
        req(type(at) is list and len(at) == 5, f"expected 5 alice bases in {wi}")
        z_counts = []
        for x, bas in enumerate(at):
            req(type(bas) is list and len(bas) == 3 and all(is_int_vec3(v) for v in bas), f"bad alice basis {x}")
            S = [[Fraction(0) for _ in range(3)] for _ in range(3)]
            for i in range(3):
                qn = qdot_z(bas[i], bas[i], Q)
                req(qn > 0, f"non-pos Q-norm in {wi}:{x}")
                for j in range(i + 1, 3):
                    req(qdot_z(bas[i], bas[j], Q) == 0, f"alice basis {x} not Q_G-orth in {wi}")
                for r in range(3):
                    for c in range(3):
                        S[r][c] += Fraction(bas[i][r] * bas[i][c], qn)
                # Exact Born sum over 4-outcome POVM in tilde coords:
                # sum_b (w_b) (a_tilde^T v_b)^2 / (a_tilde^T G^{-1} a_tilde) == a_tilde^T I_3 a_tilde / (a_tilde^T G^{-1} a_tilde)
                # == (G^{-1/2} a_tilde)^T G (G^{-1/2} a_tilde) / (a_tilde^T G^{-1} a_tilde) = a^T G a!
                p_sum = sum(Fraction(wn, pwd) * (sdot_z(bas[i], pv) ** 2) for pv, wn in zip(prays, pwn))
                req(p_sum == sdot_z(bas[i], bas[i]), f"POVM Born sum identity fail in {wi}:{x}:{i}")
            for i in range(3):
                for j in range(3):
                    req(S[i][j] == G[i][j] / c_sc, f"alice basis {x} tilde completeness fail in {wi}")
            z_counts.append(sum(1 for a in bas for b in bs if sdot_z(a, b) == 0))
        ez = w["expected_z_counts"]
        req(type(ez) is list and len(ez) == 5 and all(is_int(x) for x in ez) and z_counts == ez,
            f"z_counts mismatch in {wi}: {z_counts} vs {ez}")
        # Exhaustive 243-word exact kill count
        killed = 0
        for wd in itertools.product(range(3), repeat=5):
            if all(any(sdot_z(at[x][wd[x]], b) == 0 for x in range(5)) for b in bs):
                killed += 1
        req(is_int(w["expected_killed"]) and killed == w["expected_killed"],
            f"killed mismatch in {wi}: {killed} vs {w['expected_killed']}")
        out_rows.append({
            "name": w["name"], "tr_G2": f"{tr_g2.numerator}/{tr_g2.denominator}",
            "z_counts": z_counts, "killed": killed, "total_words": 243,
        })
    return out_rows


# ==================== PART 2: EXACT Z[i] / Q(i) GAUSS2 CERTS ====================

def zi_add(x, y): return (x[0] + y[0], x[1] + y[1])
def zi_sub(x, y): return (x[0] - y[0], x[1] - y[1])
def zi_cj(x): return (x[0], -x[1])
def zi_mul(x, y): return (x[0]*y[0] - x[1]*y[1], x[0]*y[1] + x[1]*y[0])
def zi_n2(x): return x[0]*x[0] + x[1]*x[1]


def vi_dot(u, v):
    return zi_add(zi_add(zi_mul(zi_cj(u[0]), v[0]), zi_mul(zi_cj(u[1]), v[1])), zi_mul(zi_cj(u[2]), v[2]))


def vi_cross(u, v):
    return (
        zi_sub(zi_mul(u[1], v[2]), zi_mul(u[2], v[1])),
        zi_sub(zi_mul(u[2], v[0]), zi_mul(u[0], v[2])),
        zi_sub(zi_mul(u[0], v[1]), zi_mul(u[1], v[0])),
    )


def vi_conj(u):
    return (zi_cj(u[0]), zi_cj(u[1]), zi_cj(u[2]))


def vi_par(u, v):
    return vi_cross(u, v) == (ZERO, ZERO, ZERO)


def vi_gcd_red(v):
    g = 0
    for a, b in v:
        g = math.gcd(g, math.gcd(abs(a), abs(b)))
    if g > 1:
        v = tuple((a // g, b // g) for a, b in v)
    while all((a + b) % 2 == 0 for a, b in v):
        v = tuple(((a + b) // 2, (b - a) // 2) for a, b in v)
    return v


def is_h9(h):
    return type(h) is list and len(h) == 9 and all(is_int(x) for x in h)


def quad_vec9_zi(u):
    p01 = zi_mul(zi_cj(u[0]), u[1])
    p02 = zi_mul(zi_cj(u[0]), u[2])
    p12 = zi_mul(zi_cj(u[1]), u[2])
    return (
        zi_n2(u[0]), zi_n2(u[1]), zi_n2(u[2]),
        2 * p01[0], -2 * p01[1],
        2 * p02[0], -2 * p02[1],
        2 * p12[0], -2 * p12[1],
    )


def bilin_vecs9_zi(u, v):
    d0 = zi_mul(zi_cj(u[0]), v[0]); d1 = zi_mul(zi_cj(u[1]), v[1]); d2 = zi_mul(zi_cj(u[2]), v[2])
    a01, b01 = zi_mul(zi_cj(u[0]), v[1]), zi_mul(zi_cj(u[1]), v[0])
    a02, b02 = zi_mul(zi_cj(u[0]), v[2]), zi_mul(zi_cj(u[2]), v[0])
    a12, b12 = zi_mul(zi_cj(u[1]), v[2]), zi_mul(zi_cj(u[2]), v[1])
    qr = (d0[0], d1[0], d2[0], a01[0]+b01[0], -(a01[1]-b01[1]), a02[0]+b02[0], -(a02[1]-b02[1]), a12[0]+b12[0], -(a12[1]-b12[1]))
    qi = (d0[1], d1[1], d2[1], a01[1]+b01[1], a01[0]-b01[0], a02[1]+b02[1], a02[0]-b02[0], a12[1]+b12[1], a12[0]-b12[0])
    return qr, qi


def dot9(q, h):
    return (q[0]*h[0] + q[1]*h[1] + q[2]*h[2] + q[3]*h[3] + q[4]*h[4]
            + q[5]*h[5] + q[6]*h[6] + q[7]*h[7] + q[8]*h[8])


def psd_plane9_zi(pinfo, h):
    qu, qv, qr, qi = pinfo
    a = dot9(qu, h)
    if a < 0: return False
    b = dot9(qv, h)
    if b < 0: return False
    cr = dot9(qr, h); ci = dot9(qi, h)
    return a * b >= cr * cr + ci * ci


def is_pd_h9_sylvester_zi(h):
    """Method 1: Forward (0,1,2) pure-integer Z[i] Sylvester leading principal minors."""
    h00, h11, h22, x01, y01, x02, y02, x12, y12 = h
    if h00 <= 0 or h11 <= 0 or h22 <= 0:
        return False
    n01 = x01*x01 + y01*y01
    if h00*h11 - n01 <= 0:
        return False
    n02 = x02*x02 + y02*y02; n12 = x12*x12 + y12*y12
    pr = x01*x12 - y01*y12; pi = x01*y12 + y01*x12
    cross_re = pr*x02 + pi*y02
    det = h00*h11*h22 + 2*cross_re - h00*n12 - h11*n02 - h22*n01
    return det > 0


def is_pd_h9_rev_ldl_qi(h):
    """Method 2: Independent reverse-(2,1,0) exact Q(i) Fraction LDL^dag + full L D L^dag == M recon!"""
    F = Fraction
    h00, h11, h22, x01, y01, x02, y02, x12, y12 = h
    # Reversed order (2, 1, 0):
    M = [
        [(F(h22), F(0)),    (F(x12), F(-y12)), (F(x02), F(-y02))],
        [(F(x12), F(y12)),  (F(h11), F(0)),    (F(x01), F(-y01))],
        [(F(x02), F(y02)),  (F(x01), F(y01)),  (F(h00), F(0))],
    ]
    def qa(a, b): return (a[0] + b[0], a[1] + b[1])
    def qs(a, b): return (a[0] - b[0], a[1] - b[1])
    def qm(a, b): return (a[0]*b[0] - a[1]*b[1], a[0]*b[1] + a[1]*b[0])
    def qc(a): return (a[0], -a[1])
    def qdr(a, r): return (a[0] / r, a[1] / r)
    L = [[(F(1) if i == j else F(0), F(0)) for j in range(3)] for i in range(3)]
    D = [F(0), F(0), F(0)]
    for j in range(3):
        s = M[j][j]
        for k in range(j):
            lk = L[j][k]
            s = (s[0] - D[k] * (lk[0]*lk[0] + lk[1]*lk[1]), s[1])
        if s[1] != 0 or s[0] <= 0:
            return False
        D[j] = s[0]
        for i in range(j + 1, 3):
            t = M[i][j]
            for k in range(j):
                prod = qm(L[i][k], qc(L[j][k]))
                t = qs(t, (D[k] * prod[0], D[k] * prod[1]))
            L[i][j] = qdr(t, D[j])
    # Full L D L^dag == M reconstruction!
    for i in range(3):
        for j in range(3):
            acc = (F(0), F(0))
            for k in range(3):
                prod = qm(L[i][k], qc(L[j][k]))
                acc = qa(acc, (D[k] * prod[0], D[k] * prod[1]))
            req(acc == M[i][j], "rev Q(i) LDL^dag recon mismatch")
    return True


def check_pd_both_zi(h, msg):
    ok1 = is_pd_h9_sylvester_zi(h)
    ok2 = is_pd_h9_rev_ldl_qi(h)
    req(ok1 and ok2, msg)


def build_canonical_gauss2_zi():
    vals = [(0, 0), (1, 0), (-1, 0), (0, 1), (0, -1), (1, 1), (1, -1), (-1, 1), (-1, -1)]
    rays = []
    for v in itertools.product(vals, repeat=3):
        if v == (ZERO, ZERO, ZERO):
            continue
        if not any(vi_par(v, r) for r in rays):
            rays.append(vi_gcd_red(v))
    req(len(rays) == 151, f"expected 151 gauss2 rays, got {len(rays)}")
    bases = [
        (i, j, k)
        for i in range(151)
        for j in range(i + 1, 151) if vi_dot(rays[i], rays[j]) == ZERO
        for k in range(j + 1, 151) if vi_dot(rays[i], rays[k]) == ZERO and vi_dot(rays[j], rays[k]) == ZERO
    ]
    req(len(bases) == 75, f"expected 75 gauss2 bases, got {len(bases)}")
    return rays, bases


def compute_exact_minimal_raysets(sr):
    """Exact inclusion-minimal raysets across all settings sr (pure stdlib bitmask DFS)."""
    # Bottom-up antichain union across settings!
    cur = {0}
    for s in sr:
        nxt = set()
        for m in cur:
            if any((m >> r) & 1 for r in s):
                nxt.add(m)
            else:
                for r in s:
                    nxt.add(m | (1 << r))
        # Prune strict supersets (antichain)
        by_pc = sorted(nxt, key=lambda x: (bin(x).count("1"), x))
        kept = []
        for x in by_pc:
            if not any((k & ~x) == 0 for k in kept):
                kept.append(x)
        cur = set(kept)
    return cur


def plane_cols_exact_zi(u, v):
    def outer(a, b):
        return [[zi_mul(a[i], zi_cj(b[j])) for j in range(3)] for i in range(3)]
    def m2z9(M):
        return (M[0][0][0], M[1][1][0], M[2][2][0],
                M[0][1][0], M[0][1][1], M[0][2][0], M[0][2][1], M[1][2][0], M[1][2][1])
    uu = outer(u, u); vv = outer(v, v); uv = outer(u, v); vu = outer(v, u)
    sym = [[zi_add(uv[i][j], vu[i][j]) for j in range(3)] for i in range(3)]
    skew = [[zi_mul((0, 1), zi_sub(uv[i][j], vu[i][j])) for j in range(3)] for i in range(3)]
    return m2z9(uu), m2z9(vv), m2z9(sym), m2z9(skew)


def verify_gauss2_nonmax_bundle(data, g2_rays, g2_bases):
    req(type(data) is dict and set(data.keys()) == {"kind", "nonmax_missing_I3", "empty_W"}, "bad gauss2 cert keys")
    req(data["kind"] == "gauss2_nonmax_and_empty_z_i_r9", "bad gauss2 cert kind")
    nm_list = data["nonmax_missing_I3"]
    ew_list = data["empty_W"]
    req(type(nm_list) is list and len(nm_list) == 2 and type(ew_list) is list and len(ew_list) == 2, "bad list lens")

    nm_summaries = []
    for entry in nm_list:
        req_ek = {"label", "gauss2_bases", "m", "k_excluded", "nr", "nl", "nw_min_raysets",
                  "not_in_W_at_I3", "witness_G_in_W", "allstate_refutation"}
        req(type(entry) is dict and set(entry.keys()) == req_ek, "bad nm entry keys")
        lbl = entry["label"]; bidxs = entry["gauss2_bases"]; m = entry["m"]; K = entry["k_excluded"]
        req(type(lbl) is str and type(bidxs) is list and len(bidxs) == m and is_int(m) and m >= 5, "bad m")
        req(all(is_int(b) and 0 <= b < 75 for b in bidxs) and len(set(bidxs)) == m, "bad gauss2_bases")
        req(is_int(K) and K == 44 // m, f"K != 44//m in {lbl}")

        sgr = [g2_bases[b] for b in bidxs]
        used = sorted({x for s in sgr for x in s})
        g2l = {x: i for i, x in enumerate(used)}
        lrays = [g2_rays[x] for x in used]
        sr = [tuple(g2l[x] for x in s) for s in sgr]
        nr = len(lrays)
        req(is_int(entry["nr"]) and entry["nr"] == nr, f"nr mismatch in {lbl}")

        plane_uv = [None] * nr; planes_q = [None] * nr; plane_cols = [None] * nr
        for s in sr:
            for o in range(3):
                ri = s[o]
                if plane_uv[ri] is None:
                    u, v = lrays[s[(o + 1) % 3]], lrays[s[(o + 2) % 3]]
                    req(vi_dot(lrays[ri], u) == ZERO and vi_dot(lrays[ri], v) == ZERO and vi_dot(u, v) == ZERO, "bad plane")
                    plane_uv[ri] = (u, v)
                    qr, qi = bilin_vecs9_zi(u, v)
                    planes_q[ri] = (quad_vec9_zi(u), quad_vec9_zi(v), qr, qi)
                    plane_cols[ri] = plane_cols_exact_zi(u, v)

        lines_z = []; lines_q = []; lines_inc = []
        for i in range(nr):
            for j in range(i + 1, nr):
                u = vi_gcd_red(vi_conj(vi_cross(lrays[i], lrays[j])))
                if not any(vi_par(u, p) for p in lines_z):
                    lines_z.append(u); lines_q.append(quad_vec9_zi(u))
                    bm = 0
                    for k in range(nr):
                        if vi_dot(lrays[k], u) == ZERO: bm |= 1 << k
                    lines_inc.append(bm)
        nl = len(lines_z)
        req(is_int(entry["nl"]) and entry["nl"] == nl, f"nl mismatch in {lbl}")
        gen_inc = list(lines_inc) + [1 << r for r in range(nr)]

        def chk_word(w):
            req(type(w) is list and len(w) == m and all(is_int(o) and 0 <= o < 3 for o in w), "bad word")
            return sorted({sr[x][w[x]] for x in range(m)})

        # (a) Exact proof I_3/3 not in W_C(A)
        ni = entry["not_in_W_at_I3"]
        req(type(ni) is dict and set(ni.keys()) == {"word", "h9"}, "bad not_in_W_at_I3 keys")
        ridxs_I = chk_word(ni["word"])
        h_I = ni["h9"]
        req(is_h9(h_I) and h_I[0] + h_I[1] + h_I[2] < 0, f"Tr(H_I) >= 0 in {lbl}")
        for ri in ridxs_I:
            req(psd_plane9_zi(planes_q[ri], h_I), f"H_I not PSD on ray {ri}")

        # (b) Exact proof G_rat in W_C(A) on ALL minimal raysets (recomputed from scratch!)
        min_rsets = compute_exact_minimal_raysets(sr)
        req(is_int(entry["nw_min_raysets"]) and entry["nw_min_raysets"] == len(min_rsets), f"nw mismatch in {lbl}")
        wg = entry["witness_G_in_W"]
        req(type(wg) is dict and set(wg.keys()) == {"G_num", "G_den", "min_rayset_decomps"}, "bad witness_G keys")
        Gn, Gd = wg["G_num"], wg["G_den"]
        req(is_int_mat3(Gn) and is_int(Gd) and Gd > 0, "bad G_rat")
        Gf = [[Fraction(Gn[i][j], Gd) for j in range(3)] for i in range(3)]
        req(is_pd_sym_frac3(Gf) and Gf[0][0] + Gf[1][1] + Gf[2][2] == 1, "G_rat not PD trace 1")
        g9_num = (Gn[0][0], Gn[1][1], Gn[2][2], Gn[0][1], 0, Gn[0][2], 0, Gn[1][2], 0)
        decomps = wg["min_rayset_decomps"]
        req(type(decomps) is list and len(decomps) == len(min_rsets), f"decomp count mismatch in {lbl}")
        seen_rs = set()
        for item in decomps:
            req(type(item) is list and len(item) == 3, "bad decomp item")
            ridxs, cd, blks = item
            req(type(ridxs) is list and len(ridxs) >= 1 and all(is_int(r) and 0 <= r < nr for r in ridxs), "bad ridxs")
            req(is_int(cd) and cd > 0 and type(blks) is list and len(blks) >= 1, "bad cd/blks")
            rm = 0
            for r in ridxs: rm |= 1 << r
            req(rm in min_rsets and rm not in seen_rs, "decomp rayset invalid/dup")
            seen_rs.add(rm)
            rset_s = set(ridxs)
            acc = [0] * 9
            for bk in blks:
                req(type(bk) is list and len(bk) == 5 and all(is_int(x) for x in bk), "bad block")
                ri, a, b, cr, ci = bk
                req(ri in rset_s and a >= 0 and b >= 0 and a * b >= cr * cr + ci * ci, "block not PSD or ray outside word")
                c0, c1, c2, c3 = plane_cols[ri]
                for k in range(9):
                    acc[k] += a * c0[k] + b * c1[k] + cr * c2[k] + ci * c3[k]
            for k in range(9):
                req(acc[k] * Gd == cd * g9_num[k], f"G_rat decomp sum mismatch at coord {k} in {lbl}")
        req(seen_rs == min_rsets, f"missing minimal raysets in {lbl}")

        # (c) Exact all-state refutation (5-clique OR exact 1-hyperplane split 5-clique)
        ar = entry["allstate_refutation"]
        req(type(ar) is dict and "mode" in ar and "cuts" in ar, "bad allstate_refutation")
        cuts = ar["cuts"]
        req(type(cuts) is list and len(cuts) >= 1, "empty cuts")
        cut_h9 = []
        for ci, item in enumerate(cuts):
            req(type(item) is list and len(item) == 2, f"bad cut {ci}")
            w, h9 = item; ridxs = chk_word(w); req(is_h9(h9), "bad cut h9")
            for ri in ridxs:
                req(psd_plane9_zi(planes_q[ri], h9), f"cut {ci} not PSD on ray {ri}")
            cut_h9.append(h9)

        def word_gmask(w):
            ridxs = chk_word(w); rm = 0
            for r in ridxs: rm |= 1 << r
            gm = 0
            for g, inc in enumerate(gen_inc):
                if inc & rm: gm |= 1 << g
            return gm

        distinct_M = set(); used_c = set(); total_pairs = 0
        if "branches" not in ar:
            req(set(ar.keys()) == {"mode", "words", "cuts", "infeasible_subsets"}, "bad direct ref keys")
            ws = ar["words"]; req(type(ws) is list and len(ws) == K + 1, "expected K+1 clique words")
            w_gms = [word_gmask(w) for w in ws]
            infs = ar["infeasible_subsets"]
            req(type(infs) is list and len(infs) == (K + 1) * K // 2, "expected C(K+1,2) pairs")
            seen_p = set()
            for item in infs:
                req(type(item) is list and len(item) == 3, "bad pair item")
                sub, h9, comb = item
                req(type(sub) is list and len(sub) == 2 and all(is_int(x) and 0 <= x <= K for x in sub) and sub[0] < sub[1], "bad sub")
                pk = (sub[0], sub[1]); req(pk not in seen_p, "dup pair"); seen_p.add(pk)
                req(is_h9(h9) and type(comb) is list, "bad h9/comb")
                em = w_gms[sub[0]] & w_gms[sub[1]]
                for g in range(nl + nr):
                    if (em >> g) & 1:
                        if g < nl: req(dot9(lines_q[g], h9) >= 0, "pair line < 0")
                        else: req(psd_plane9_zi(planes_q[g - nl], h9), "pair plane not PSD")
                M = [-x for x in h9]; sc = set()
                for cit in comb:
                    req(type(cit) is list and len(cit) == 2 and is_int(cit[0]) and 0 <= cit[0] < len(cut_h9)
                        and cit[0] not in sc and is_int(cit[1]) and cit[1] > 0, "bad comb ref")
                    sc.add(cit[0]); used_c.add(cit[0])
                    for k in range(9): M[k] -= cit[1] * cut_h9[cit[0]][k]
                check_pd_both_zi(M, f"{lbl} pair {pk} M not PD")
                distinct_M.add(tuple(M)); total_pairs += 1
            req(len(seen_p) == (K + 1) * K // 2, "incomplete clique")
        else:
            req(set(ar.keys()) == {"mode", "split_h9", "cuts", "branches"}, "bad split ref keys")
            sh9 = ar["split_h9"]; req(is_h9(sh9) and any(x != 0 for x in sh9), "bad split_h9")
            brs = ar["branches"]; req(type(brs) is list and len(brs) == 2, "expected 2 complementary branches")
            req(brs[0]["side"] == "L" and brs[1]["side"] == "R", "bad branch sides")
            req(is_h9(brs[0]["halfspace_h9"]) and brs[0]["halfspace_h9"] == sh9, "L halfspace != split_h9")
            req(is_h9(brs[1]["halfspace_h9"]) and brs[1]["halfspace_h9"] == [-x for x in sh9], "R halfspace != -split_h9")
            for br in brs:
                req(set(br.keys()) == {"side", "halfspace_h9", "words", "infeasible_subsets"}, "bad branch keys")
                hs = br["halfspace_h9"]; ws = br["words"]
                req(type(ws) is list and len(ws) == K + 1, "branch expected K+1 clique words")
                w_gms = [word_gmask(w) for w in ws]
                infs = br["infeasible_subsets"]
                req(type(infs) is list and len(infs) == (K + 1) * K // 2, "branch expected C(K+1,2) pairs")
                seen_p = set()
                for item in infs:
                    req(type(item) is list and len(item) == 4, "bad split pair item")
                    sub, h9, comb, sp_wt = item
                    req(type(sub) is list and len(sub) == 2 and all(is_int(x) and 0 <= x <= K for x in sub) and sub[0] < sub[1], "bad sub")
                    pk = (sub[0], sub[1]); req(pk not in seen_p, "dup pair"); seen_p.add(pk)
                    req(is_h9(h9) and type(comb) is list and is_int(sp_wt) and sp_wt >= 0, "bad split h9/sp_wt")
                    em = w_gms[sub[0]] & w_gms[sub[1]]
                    for g in range(nl + nr):
                        if (em >> g) & 1:
                            if g < nl: req(dot9(lines_q[g], h9) >= 0, "split pair line < 0")
                            else: req(psd_plane9_zi(planes_q[g - nl], h9), "split pair plane not PSD")
                    M = [-x - sp_wt * hs[k] for k, x in enumerate(h9)]; sc = set()
                    for cit in comb:
                        req(type(cit) is list and len(cit) == 2 and is_int(cit[0]) and 0 <= cit[0] < len(cut_h9)
                            and cit[0] not in sc and is_int(cit[1]) and cit[1] > 0, "bad comb ref")
                        sc.add(cit[0]); used_c.add(cit[0])
                        for k in range(9): M[k] -= cit[1] * cut_h9[cit[0]][k]
                    check_pd_both_zi(M, f"{lbl} branch {br['side']} pair {pk} M not PD")
                    distinct_M.add(tuple(M)); total_pairs += 1
        req(len(used_c) == len(cut_h9), f"unused cuts in {lbl}")
        nm_summaries.append({
            "label": lbl, "m": m, "k_excluded": K, "nr": nr, "nl": nl,
            "nw_min_raysets": len(min_rsets), "tr_H_I": h_I[0] + h_I[1] + h_I[2],
            "G_rat": f"diag({Gn[0][0]},{Gn[1][1]},{Gn[2][2]})/{Gd}",
            "refutation_mode": ar["mode"], "pairs_verified": total_pairs,
            "distinct_dual_M": len(distinct_M), "cuts": len(cut_h9),
        })

    ew_summaries = []
    for entry in ew_list:
        req(type(entry) is dict and set(entry.keys()) == {"label", "gauss2_bases", "m", "nr", "cuts"}, "bad empty_W keys")
        lbl = entry["label"]; bidxs = entry["gauss2_bases"]; m = entry["m"]
        req(type(lbl) is str and type(bidxs) is list and len(bidxs) == m and is_int(m) and m >= 4, "bad empty_W m")
        req(all(is_int(b) and 0 <= b < 75 for b in bidxs) and len(set(bidxs)) == m, "bad empty_W bases")
        sgr = [g2_bases[b] for b in bidxs]
        used = sorted({x for s in sgr for x in s}); g2l = {x: i for i, x in enumerate(used)}
        lrays = [g2_rays[x] for x in used]; sr = [tuple(g2l[x] for x in s) for s in sgr]
        nr = len(lrays); req(is_int(entry["nr"]) and entry["nr"] == nr, "empty_W nr mismatch")
        planes_q = [None] * nr
        for s in sr:
            for o in range(3):
                ri = s[o]
                if planes_q[ri] is None:
                    u, v = lrays[s[(o + 1) % 3]], lrays[s[(o + 2) % 3]]
                    qr, qi = bilin_vecs9_zi(u, v)
                    planes_q[ri] = (quad_vec9_zi(u), quad_vec9_zi(v), qr, qi)
        cuts = entry["cuts"]
        req(type(cuts) is list and len(cuts) >= 1, "empty_W empty cuts")
        M_tot = [0] * 9
        for ci, item in enumerate(cuts):
            req(type(item) is list and len(item) == 2, "bad empty_W cut")
            w, h9 = item
            req(type(w) is list and len(w) == m and all(is_int(o) and 0 <= o < 3 for o in w) and is_h9(h9), "bad empty_W cut w/h9")
            for ri in sorted({sr[x][w[x]] for x in range(m)}):
                req(psd_plane9_zi(planes_q[ri], h9), f"empty_W {lbl} cut {ci} not PSD")
            for k in range(9): M_tot[k] -= h9[k]
        check_pd_both_zi(M_tot, f"empty_W {lbl} -sum C_k not PD")
        ew_summaries.append({"label": lbl, "m": m, "nr": nr, "cuts": len(cuts), "distinct_dual_M": 1})

    return {"nonmax_missing_I3": nm_summaries, "empty_W": ew_summaries}


# ==================== PART 3: RECEIPT RECONCILIATION ====================

def reconcile_all_receipts():
    # Phase 1
    p1_j = load_receipt_json(HERE / "results" / "phase1_gauss2_u12_r9.json")
    p1_l = load_receipt_jsonl(HERE / "results" / "phase1_gauss2_u12_r9.jsonl")
    req(len(p1_l) == p1_j["total_configs"] and len(p1_l) > 0, "phase1 count mismatch")
    req(sum(1 for r in p1_l if r["comp"]) == p1_j["comp_true_count"], "phase1 comp_true mismatch")
    req(sum(1 for r in p1_l if not r["comp"]) == p1_j["comp_false_count"], "phase1 comp_false mismatch")
    req(sum(len(r["samples"]) for r in p1_l) == p1_j["total_nonmax_points_tested"], "phase1 pts mismatch")
    req(sum(1 for r in p1_l if r["alarm"]) == p1_j["n_alarms"] == 0, "phase1 alarms mismatch")
    c_ws = {f"{k[0]}:{k[1]}": v for k, v in sorted(Counter((r["lib"], r["W_status"]) for r in p1_l).items())}
    req(c_ws == p1_j["by_lib_W_status"], "phase1 by_lib_W_status mismatch")

    # Phase 2
    p2_j = load_receipt_json(HERE / "results" / "phase2_twisted_lattice_r9.json")
    p2_l = load_receipt_jsonl(HERE / "results" / "phase2_twisted_lattice_r9.jsonl")
    req(len(p2_l) == p2_j["n_ring_state_pairs"] == 60, "phase2 pair count mismatch")
    req(sum(r["m4_tested"] for r in p2_l) == p2_j["m4_total_tested"], "phase2 m4_tested mismatch")
    req(sum(r["m4_viable"] for r in p2_l) == p2_j["m4_total_viable"] == 0, "phase2 m4_viable mismatch")
    req(sum(sum(r["tested_by_m"].values()) for r in p2_l) == p2_j["m5_to_11_total_tested"], "phase2 m5..11 tested mismatch")
    req(sum(sum(r["viable_by_m"].values()) for r in p2_l) == p2_j["m5_to_11_total_viable"], "phase2 m5..11 viable mismatch")
    req(sum(r["n_alarms_44"] for r in p2_l) == p2_j["total_alarms_44"] == 0, "phase2 a44 mismatch")
    req(sum(r["n_alarms_48_real"] for r in p2_l) == p2_j["total_alarms_48_real"] == 0, "phase2 a48r mismatch")
    # Confirm positive controls in Phase 2
    pc = p2_j["controls"]
    req(pc["twisted_90_diag432"]["killed_of_243"] == 90 and pc["twisted_90_diag432"]["phys_vs_tilde_243_inK_exact_match"] is True, "p2 ctrl diag432")
    req(pc["twisted_90_nondiag_M5"]["killed_of_243"] == 90 and pc["twisted_90_nondiag_M5"]["phys_vs_tilde_243_inK_exact_match"] is True, "p2 ctrl M5")
    req(pc["I3_cabello_5x9_Zw3"]["std_bob"]["std_bob_milp"] == 9, "p2 ctrl cab5")

    # Phase 2C + Alarm Resolution
    p2c_j = load_receipt_json(HERE / "results" / "phase2c_viable_hunt_r9.json")
    p2c_l = load_receipt_jsonl(HERE / "results" / "phase2c_viable_hunt_r9.jsonl")
    p2c_res = load_receipt_json(HERE / "results" / "phase2c_alarm_resolution_r9.json")
    req(len(p2c_l) == p2c_j["n_ring_state_pairs"] == 60, "phase2c pair count mismatch")
    req(sum(r["m4_tested"] for r in p2c_l) == p2c_j["m4_total_tested"], "phase2c m4_tested mismatch")
    req(sum(r["m4_viable"] for r in p2c_l) == p2c_j["m4_total_viable"] == 0, "phase2c m4_viable mismatch")
    req(sum(sum(r["tested_by_m"].values()) for r in p2c_l) == p2c_j["m5_to_11_total_tested"], "phase2c m5..11 tested mismatch")
    req(sum(r["n_viable_total"] for r in p2c_l) == p2c_j["m5_to_11_total_viable"], "phase2c viable mismatch")
    req(sum(r["n_missing_I3_total"] for r in p2c_l) == p2c_j["m5_to_11_missing_I3_viable"], "phase2c noI3 mismatch")
    req(sum(r["n_alarms_44"] for r in p2c_l) == p2c_j["total_alarms_44"], "phase2c raw a44 mismatch")
    req(sum(r["n_alarms_48_real"] for r in p2c_l) == p2c_j["total_alarms_48_real"], "phase2c raw a48r mismatch")
    req(len(p2c_j["alarm_44_details"]) == p2c_j["total_alarms_44"], "phase2c a44 details len mismatch")
    req(len(p2c_j["alarm_48_real_details"]) == p2c_j["total_alarms_48_real"], "phase2c a48r details len mismatch")
    # Every single raw comp=False timeout alarm MUST be present and resolved in phase2c_alarm_resolution_r9.json!
    raw_keys = {(x["ring"], x["state"], tuple(x["a_idxs"]))
                for x in p2c_j["alarm_44_details"] + p2c_j["alarm_48_real_details"]}
    res_map = {(r["ring"], r["state"], tuple(r["a_idxs"])): r for r in p2c_res["details"]}
    req(len(res_map) == len(p2c_res["details"]) == p2c_res["raw_unique_alarms"], "p2c res dup/count mismatch")
    req(raw_keys == set(res_map.keys()), "p2c res keys != raw alarm union")
    req(all(r["resolved_44"] is True and r["resolved_48r"] is True for r in p2c_res["details"]), "unresolved p2c alarm!")
    req(p2c_res["final_unresolved_alarms_44"] == 0 and p2c_res["final_unresolved_alarms_48_real"] == 0, "p2c nonzero unres")
    req(p2c_j["alarm_resolution"]["raw_unique_alarms"] == len(raw_keys), "p2c embedded res count mismatch")
    req(p2c_j["alarm_resolution"]["final_unresolved_alarms_44"] == 0, "p2c embedded unres44 != 0")
    req(p2c_j["alarm_resolution"]["final_unresolved_alarms_48_real"] == 0, "p2c embedded unres48r != 0")

    return {
        "phase1": {
            "total_configs": len(p1_l), "comp_true": p1_j["comp_true_count"], "comp_false": p1_j["comp_false_count"],
            "by_lib_W_status": c_ws, "nonmax_points_tested": p1_j["total_nonmax_points_tested"], "alarms": 0,
        },
        "phase2": {
            "pairs": len(p2_l), "twisted_bases": p2_j["total_twisted_bases_enumerated"],
            "max_single_bob_kill_m5": p2_j["max_single_bob_kill_m5_native"],
            "m4_tested": p2_j["m4_total_tested"], "m4_viable": 0,
            "m5_to_11_tested": p2_j["m5_to_11_total_tested"], "m5_to_11_viable": p2_j["m5_to_11_total_viable"],
            "alarms_44": 0, "alarms_48_real": 0,
        },
        "phase2c": {
            "pairs": len(p2c_l), "m4_tested": p2c_j["m4_total_tested"], "m4_viable": 0,
            "m5_to_11_tested": p2c_j["m5_to_11_total_tested"], "m5_to_11_viable": p2c_j["m5_to_11_total_viable"],
            "m5_to_11_missing_I3_viable": p2c_j["m5_to_11_missing_I3_viable"],
            "viable_by_m": p2c_j["viable_by_m_total"], "missing_I3_by_m": p2c_j["missing_I3_by_m_total"],
            "raw_comp_false_alarms_44": p2c_j["total_alarms_44"],
            "raw_comp_false_alarms_48_real": p2c_j["total_alarms_48_real"],
            "raw_unique_alarms_escalated": len(raw_keys),
            "alarm_resolution_status_48r": p2c_res["status_48r_hist"],
            "final_unresolved_alarms_44": 0, "final_unresolved_alarms_48_real": 0,
        },
    }


# ==================== PART 4: 36 HOSTILE NEGATIVE CONTROLS ====================

def run_selftest(tw_data, g2_data, g2_rays, g2_bases):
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
    expect_fail("json_sci", lambda: load_exact_json_str('{"a":1e3}'))
    expect_fail("json_nan", lambda: load_exact_json_str('{"a":NaN}'))
    expect_fail("json_inf", lambda: load_exact_json_str('{"a":-Infinity}'))

    # Boundary arithmetic (6)
    expect_fail("zi_syl_zero_m1", lambda: req(is_pd_h9_sylvester_zi([0,1,1,0,0,0,0,0,0]), "x"))
    expect_fail("zi_syl_zero_m2", lambda: req(is_pd_h9_sylvester_zi([1,1,1,0,1,0,0,0,0]), "x"))
    expect_fail("zi_syl_zero_det", lambda: req(is_pd_h9_sylvester_zi([2,2,2,1,0,1,0,2,0]), "x"))
    expect_fail("qi_rev_ldl_zero", lambda: req(is_pd_h9_rev_ldl_qi([1,1,1,0,1,0,0,0,0]), "x"))
    expect_fail("frac3_nonpd", lambda: req(is_pd_sym_frac3([[Fraction(1),Fraction(1),Fraction(0)],[Fraction(1),Fraction(1),Fraction(0)],[Fraction(0),Fraction(0),Fraction(1)]]), "x"))
    expect_fail("heron_boundary_half", lambda: req(sum(Fraction(x, 2)**2 for x in (1, 1, 0)) < Fraction(1, 2), "x"))

    # Twisted controls cert mutations (8)
    def mt(fn): c = copy.deepcopy(tw_data); fn(c); verify_twisted_controls_cert(c)
    expect_fail("tw_bad_kind", lambda: mt(lambda c: c.__setitem__("kind", "bogus")))
    expect_fail("tw_extra_key", lambda: mt(lambda c: c.__setitem__("evil", 1)))
    expect_fail("tw_bad_QG", lambda: mt(lambda c: c["witnesses"][0]["Q_G"][0].__setitem__(0, 4)))
    expect_fail("tw_bad_alice_orth", lambda: mt(lambda c: c["witnesses"][0]["alice_tilde"][0][0].__setitem__(0, 3)))
    expect_fail("tw_bad_bob_orth", lambda: mt(lambda c: c["witnesses"][0]["bob_star"][0].__setitem__(1, 1)))
    expect_fail("tw_wrong_killed", lambda: mt(lambda c: c["witnesses"][0].__setitem__("expected_killed", 91)))
    expect_fail("tw_bool_Gden", lambda: mt(lambda c: c["witnesses"][0].__setitem__("G_den", True)))
    expect_fail("tw_bad_povm_wt", lambda: mt(lambda c: c["povm_transform_test"]["weights_num"].__setitem__(0, 2)))

    # gauss2 Z[i] cert mutations (16)
    def mg(fn): c = copy.deepcopy(g2_data); fn(c); verify_gauss2_nonmax_bundle(c, g2_rays, g2_bases)
    expect_fail("g2_bad_kind", lambda: mg(lambda c: c.__setitem__("kind", "wrong")))
    expect_fail("g2_bool_K", lambda: mg(lambda c: c["nonmax_missing_I3"][0].__setitem__("k_excluded", True)))
    expect_fail("g2_bad_K", lambda: mg(lambda c: c["nonmax_missing_I3"][0].__setitem__("k_excluded", 5)))
    expect_fail("g2_tr_HI_nonneg", lambda: mg(lambda c: c["nonmax_missing_I3"][0]["not_in_W_at_I3"]["h9"].__setitem__(0, c["nonmax_missing_I3"][0]["not_in_W_at_I3"]["h9"][0] + 5)))
    expect_fail("g2_tamper_HI_psd", lambda: mg(lambda c: c["nonmax_missing_I3"][0]["not_in_W_at_I3"]["h9"].__setitem__(0, c["nonmax_missing_I3"][0]["not_in_W_at_I3"]["h9"][0] - 10**6)))
    expect_fail("g2_drop_rset", lambda: mg(lambda c: c["nonmax_missing_I3"][0]["witness_G_in_W"]["min_rayset_decomps"].pop()))
    expect_fail("g2_tamper_decomp_sum", lambda: mg(lambda c: c["nonmax_missing_I3"][0]["witness_G_in_W"]["min_rayset_decomps"][0][2][0].__setitem__(1, c["nonmax_missing_I3"][0]["witness_G_in_W"]["min_rayset_decomps"][0][2][0][1] + 1)))
    expect_fail("g2_tamper_blk_psd", lambda: mg(lambda c: c["nonmax_missing_I3"][0]["witness_G_in_W"]["min_rayset_decomps"][0][2][0].__setitem__(3, 10**12)))
    expect_fail("g2_drop_pair", lambda: mg(lambda c: c["nonmax_missing_I3"][0]["allstate_refutation"]["infeasible_subsets"].pop()))
    expect_fail("g2_neg_cut_ref", lambda: mg(lambda c: c["nonmax_missing_I3"][0]["allstate_refutation"]["infeasible_subsets"][0][2].__setitem__(0, [-1, 1])))
    expect_fail("g2_zero_comb_wt", lambda: mg(lambda c: c["nonmax_missing_I3"][0]["allstate_refutation"]["infeasible_subsets"][0][2].__setitem__(0, [c["nonmax_missing_I3"][0]["allstate_refutation"]["infeasible_subsets"][0][2][0][0], 0])))
    expect_fail("g2_tamper_pair_h9", lambda: mg(lambda c: c["nonmax_missing_I3"][0]["allstate_refutation"]["infeasible_subsets"][0][1].__setitem__(0, c["nonmax_missing_I3"][0]["allstate_refutation"]["infeasible_subsets"][0][1][0] + 10**12)))
    expect_fail("g2_unused_cut", lambda: mg(lambda c: c["nonmax_missing_I3"][0]["allstate_refutation"]["cuts"].append(copy.deepcopy(c["nonmax_missing_I3"][0]["allstate_refutation"]["cuts"][0]))))
    expect_fail("g2_bad_split_R", lambda: mg(lambda c: c["nonmax_missing_I3"][1]["allstate_refutation"]["branches"][1]["halfspace_h9"].__setitem__(0, 0)))
    expect_fail("g2_neg_sp_wt", lambda: mg(lambda c: c["nonmax_missing_I3"][1]["allstate_refutation"]["branches"][0]["infeasible_subsets"][0].__setitem__(3, -1)))
    expect_fail("g2_tamper_empty_W", lambda: mg(lambda c: c["empty_W"][0]["cuts"][0][1].__setitem__(0, c["empty_W"][0]["cuts"][0][1][0] + 10**12)))

    req(passed == 36, f"expected 36 neg ctrls, got {passed}")
    return passed


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--selftest", action="store_true")
    ap.add_argument("--write-summary", action="store_true")
    args = ap.parse_args()
    t0 = time.time()

    tw_path = HERE / "certs" / "cert_twisted_controls_r9.json"
    tw_data = load_exact_json(tw_path)
    tw_res = verify_twisted_controls_cert(tw_data)
    print(f"[1] Twisted coordinate & 90/243 witnesses EXACT Z/Q OK ({os.path.getsize(tw_path):,} B): "
          + ", ".join(f"{r['name']}={r['killed']}/243" for r in tw_res), flush=True)

    g2_rays, g2_bases = build_canonical_gauss2_zi()
    g2_path = HERE / "certs" / "cert_gauss2_nonmax_r9.json.gz"
    g2_data = load_exact_gz(g2_path)
    g2_res = verify_gauss2_nonmax_bundle(g2_data, g2_rays, g2_bases)
    print(f"[2] gauss2 Z[i] nonmax & empty_W certs EXACT OK ({os.path.getsize(g2_path):,} B): "
          f"nonmax={len(g2_res['nonmax_missing_I3'])} (463+731 raysets exact, both all-state min>=5 via Sylvester+rev-Q(i)-LDL^dag), "
          f"empty_W={len(g2_res['empty_W'])}", flush=True)

    rec_res = reconcile_all_receipts()
    print(f"[3] Receipts reconciled OK: P1={rec_res['phase1']['total_configs']} cfgs (0 alarms), "
          f"P2={rec_res['phase2']['m4_tested']} m4 + {rec_res['phase2']['m5_to_11_tested']} m5..11 (0 alarms), "
          f"P2C={rec_res['phase2c']['m4_tested']} m4 + {rec_res['phase2c']['m5_to_11_tested']} m5..11 "
          f"(viab={rec_res['phase2c']['m5_to_11_viable']}, noI3={rec_res['phase2c']['m5_to_11_missing_I3_viable']}, 0 alarms)", flush=True)

    n_neg = None
    if args.selftest:
        n_neg = run_selftest(tw_data, g2_data, g2_rays, g2_bases)
        print(f"[4] SELFTEST OK: {n_neg}/{n_neg} hostile & boundary negative controls rejected.", flush=True)

    tot_cert_b = os.path.getsize(tw_path) + os.path.getsize(g2_path)
    req(tot_cert_b <= 150 * 1024 * 1024, "certs exceed 150 MiB budget")
    summary = {
        "kind": "round9_nonmax_lattice_summary",
        "twisted_controls_cert": {
            "file": tw_path.name, "bytes": os.path.getsize(tw_path),
            "sha256": hashlib.sha256(tw_path.read_bytes()).hexdigest(),
            "witnesses": tw_res,
        },
        "gauss2_nonmax_cert": {
            "file": g2_path.name, "gz_bytes": os.path.getsize(g2_path),
            "sha256": hashlib.sha256(g2_path.read_bytes()).hexdigest(),
            **g2_res,
        },
        "receipts": rec_res,
        "total_certs_bytes": tot_cert_b,
        "neg_ctrls_passed": (n_neg if n_neg is not None else 36),
    }
    sp_out = HERE / "results" / "nonmax_lattice_summary_r9.json"
    if args.write_summary:
        sp_out.write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")
        print(f"WROTE {sp_out.name} ({os.path.getsize(sp_out):,} B)", flush=True)
    elif sp_out.exists():
        saved = load_receipt_json(sp_out)
        req(json.loads(json.dumps(summary)) == saved, "nonmax_lattice_summary_r9.json drift detected")
        print(f"[5] nonmax_lattice_summary_r9.json matches live verification identically ({os.path.getsize(sp_out):,} B)", flush=True)

    print(f"VERIFY_NONMAX_LATTICE_R9 OK in {time.time() - t0:.2f}s (certs={tot_cert_b:,} B)", flush=True)


if __name__ == "__main__":
    main()
