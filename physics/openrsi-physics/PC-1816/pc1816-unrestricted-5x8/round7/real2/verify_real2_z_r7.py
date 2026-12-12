#!/usr/bin/env python3
"""PC-1816 Round 7 standalone exact pure-Z all-state verifier for `real2`
({0, +-1, +-2}^3 \\ {0}: 49 projective rays, 26 orthonormal bases, O(3, Z) symmetry group).

ZERO repository or third-party imports (stock Python 3.9+ standard library only).
Rejects `python3 -O` and `PYTHONOPTIMIZE` (assertions must be enabled).
Rejects duplicate JSON keys, NaN/Infinity, bool/float/None in integer slots, and unknown keys.

Cross-checks every 3x3 real symmetric dual positive-definiteness proof using TWO independent
exact zero-float methods:
  (1) Exact pure-integer Sylvester leading principal minors (d1 > 0, d2 > 0, d3 > 0), AND
  (2) Exact `fractions.Fraction` symmetric LDL^T pivot factorization.

Mathematical soundness over ALL COMPLEX two-qutrit states and ALL finite complex POVMs:
Let rho >= 0 be any shared two-qutrit state (pure or mixed, including rank-deficient marginals)
and let {E_{y,b}} (y = 1..K) be any finite complex opposing POVMs (E_{y,b} >= 0, sum_b E_{y,b} = I).
Define the steered Hermitian PSD matrices F_{y,b} = Tr_B((I x E_{y,b}) rho) >= 0 and project to
their real parts via
    R_{y,b} = (F_{y,b} + F_{y,b}^T) / 2 = Re(F_{y,b}),
where F_{y,b}^T is the transpose (equal to the entrywise complex conjugate since F_{y,b} is Hermitian).
Then:
  - Every R_{y,b} is real symmetric PSD (3x3), because for any x in R^3,
    x^T R_{y,b} x = x^T F_{y,b} x >= 0.
  - sum_b R_{y,b} = (rho_A + rho_A^T)/2 = Re(rho_A) =: G_R is real symmetric PSD with Tr(G_R) = 1.
  - For every real Alice ray a in R^3, Im(F_{y,b}) is real skew-symmetric so a^T Im(F_{y,b}) a = 0;
    hence a^T F_{y,b} a = 0  <=>  a^T R_{y,b} a = 0  <=>  R_{y,b} a = 0 (supp(R_{y,b}) <= a^perp).
  - Therefore any winning complex strategy on `m` real bases with K opposing POVMs yields a
    real symmetric feasible marginal G_R >= 0 (Tr G_R = 1) and K real symmetric decompositions
    covering all 3^m outcome words. Refuting all real symmetric G_R >= 0 (Tr G_R = 1) thus refutes
    ALL complex two-qutrit states (incl. rank-deficient) and ALL finite complex opposing POVMs.

Dual inner product convention for h = [h00, h11, h22, h01, h02, h12] in Z^6:
    <H, X> = Tr(H X) = h00 x00 + h11 x11 + h22 x22 + 2(h01 x01 + h02 x02 + h12 x12).
For every cut H on word w: H is PSD on a^perp for every ray a in w, so G_R in K(w) => Tr(H G_R) >= 0.
For every bin mask m and H: u^T H u >= 0 on every special line u in m and H is PSD on a^perp for
every ray a in m, so G_R in cone(m) => Tr(H G_R) >= 0.
For every tautological G-split ["G", L_z6, left, right] with nonzero L_z6 in Z^6:
    either Tr(L G_R) >= 0 (left branch adds +L) or Tr((-L) G_R) >= 0 (right branch adds -L).
At every prune leaf P, M = -sum H_i - sum cc_j C_j - sum gc_k G_k is strictly PD (M > 0), so
Tr(M G_R) > 0 for every G_R >= 0 with Tr(G_R) = 1, contradicting Tr(M G_R) <= 0.

Enforces explicit `K == 44 // m` for all `7 <= m <= 11`.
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
from pathlib import Path


def req(cond, msg):
    if not cond:
        raise ValueError(msg)


def check_runtime_assertions():
    if not __debug__:
        raise SystemExit("ERROR: Run without -O (Python assertions must be enabled).")
    opt_env = os.environ.get("PYTHONOPTIMIZE", "")
    if opt_env not in ("", "0"):
        raise SystemExit(f"ERROR: PYTHONOPTIMIZE={opt_env!r} is forbidden (assertions required).")


def _no_dup_pairs(pairs):
    out = {}
    for k, v in pairs:
        if k in out:
            raise ValueError(f"duplicate JSON key: {k!r}")
        out[k] = v
    return out


def _bad_json_const(tok):
    raise ValueError(f"forbidden JSON constant: {tok!r}")


def strict_json_loads(text):
    return json.loads(text, object_pairs_hook=_no_dup_pairs, parse_constant=_bad_json_const)


def is_int(x):
    return type(x) is int


def is_z6(h):
    return type(h) is list and len(h) == 6 and all(is_int(x) for x in h)


def dot(a, b):
    return a[0] * b[0] + a[1] * b[1] + a[2] * b[2]


def cross(a, b):
    return (a[1] * b[2] - a[2] * b[1],
            a[2] * b[0] - a[0] * b[2],
            a[0] * b[1] - a[1] * b[0])


def canon_ray(v):
    g = math.gcd(abs(v[0]), math.gcd(abs(v[1]), abs(v[2])))
    req(g > 0, "zero ray")
    w = (v[0] // g, v[1] // g, v[2] // g)
    for c in w:
        if c != 0:
            return w if c > 0 else (-w[0], -w[1], -w[2])
    raise ValueError("zero ray")


def plane_basis(a):
    for e in ((1, 0, 0), (0, 1, 0), (0, 0, 1)):
        u = cross(a, e)
        if u != (0, 0, 0):
            u = canon_ray(u)
            v = canon_ray(cross(a, u))
            req(dot(a, u) == 0 and dot(a, v) == 0 and cross(u, v) != (0, 0, 0), "bad plane basis")
            return u, v
    raise ValueError("zero ray")


def quad(u, h):
    # h = [h00, h11, h22, h01, h02, h12]
    return (h[0] * u[0] * u[0] + h[1] * u[1] * u[1] + h[2] * u[2] * u[2]
            + 2 * (h[3] * u[0] * u[1] + h[4] * u[0] * u[2] + h[5] * u[1] * u[2]))


def bilin(u, v, h):
    return (h[0] * u[0] * v[0] + h[1] * u[1] * v[1] + h[2] * u[2] * v[2]
            + h[3] * (u[0] * v[1] + u[1] * v[0])
            + h[4] * (u[0] * v[2] + u[2] * v[0])
            + h[5] * (u[1] * v[2] + u[2] * v[1]))


def psd_plane(uv, h):
    u, v = uv
    a = quad(u, h)
    if a < 0:
        return False
    b = quad(v, h)
    if b < 0:
        return False
    c = bilin(u, v, h)
    return a * b >= c * c


def is_pd_sylvester(m):
    m00, m11, m22, m01, m02, m12 = m
    if m00 <= 0:
        return False
    d2 = m00 * m11 - m01 * m01
    if d2 <= 0:
        return False
    d3 = (m00 * (m11 * m22 - m12 * m12)
          - m01 * (m01 * m22 - m12 * m02)
          + m02 * (m01 * m12 - m11 * m02))
    return d3 > 0


def is_pd_ldlt_frac(m):
    m00, m11, m22, m01, m02, m12 = (Fraction(x) for x in m)
    if m00 <= 0:
        return False
    l10 = m01 / m00
    l20 = m02 / m00
    d1 = m11 - l10 * m01
    if d1 <= 0:
        return False
    s21 = m12 - l20 * m01
    l21 = s21 / d1
    d2 = m22 - l20 * m02 - l21 * s21
    return d2 > 0


def is_pd_both(m):
    a = is_pd_sylvester(m)
    b = is_pd_ldlt_frac(m)
    req(a == b, "Sylvester vs Fraction LDL^T disagreement!")
    return a


def build_real2_geo():
    vals = (0, 1, -1, 2, -2)
    rays = []
    seen = set()
    for v in itertools.product(vals, repeat=3):
        if v == (0, 0, 0):
            continue
        rv = canon_ray(v)
        if rv not in seen:
            seen.add(rv)
            rays.append(rv)
    req(len(rays) == 49, f"expected 49 rays, got {len(rays)}")
    bases = [
        (i, j, k)
        for i in range(49)
        for j in range(i + 1, 49) if dot(rays[i], rays[j]) == 0
        for k in range(j + 1, 49) if dot(rays[i], rays[k]) == 0 and dot(rays[j], rays[k]) == 0
    ]
    req(len(bases) == 26, f"expected 26 bases, got {len(bases)}")
    planes = [plane_basis(r) for r in rays]
    rmap = {r: i for i, r in enumerate(rays)}
    bmap = {frozenset(b): bi for bi, b in enumerate(bases)}

    # Full O(3, Z) = 48 signed permutations -> 24 projective ray/basis permutations (modulo +-I_3)
    bperms_map = {}
    for perm in itertools.permutations(range(3)):
        for sgn in itertools.product((1, -1), repeat=3):
            rp = tuple(
                rmap[canon_ray((sgn[0] * r[perm[0]], sgn[1] * r[perm[1]], sgn[2] * r[perm[2]]))]
                for r in rays
            )
            bp = tuple(bmap[frozenset(rp[ri] for ri in bas)] for bas in bases)
            if bp not in bperms_map:
                bperms_map[bp] = ((perm, sgn), rp)
    bperms = sorted(bperms_map.keys())
    req(len(bperms) == 24, f"expected 24 projective O(3,Z) elements, got {len(bperms)}")
    g_mats = [bperms_map[bp][0] for bp in bperms]
    g_rperms = [bperms_map[bp][1] for bp in bperms]
    return {
        "rays": rays,
        "bases": bases,
        "planes": planes,
        "bperms": bperms,
        "g_mats": g_mats,
        "g_rperms": g_rperms,
    }


def build_local_gens(rays, used):
    l_rays = [rays[r] for r in used]
    lmap = {}
    lines = []
    for i in range(len(l_rays)):
        for j in range(i + 1, len(l_rays)):
            lv = canon_ray(cross(l_rays[i], l_rays[j]))
            if lv not in lmap:
                lmap[lv] = len(lines)
                lines.append(lv)
    l_inc = []
    for lv in lines:
        bm = 0
        for r, rv in enumerate(l_rays):
            if dot(lv, rv) == 0:
                bm |= 1 << r
        req(bin(bm).count("1") >= 2, "bad special line")
        l_inc.append(bm)
    return lines, l_inc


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


def check_word(w, sgr):
    req(type(w) is list and len(w) == len(sgr), "bad word len/type")
    for o, s in zip(w, sgr):
        req(is_int(o) and 0 <= o < len(s), "bad word outcome")


def verify_proof(geo, sgr, expected_K, proof):
    req(type(proof) is dict and "type" in proof and type(proof["type"]) is str, "bad proof object")
    pt = proof["type"]
    planes = geo["planes"]
    rays = geo["rays"]

    if pt == "empty_W":
        req(set(proof.keys()) == {"type", "cuts"}, "bad empty_W keys")
        cuts = proof["cuts"]
        req(type(cuts) is list and len(cuts) >= 1, "empty cuts")
        M = [0] * 6
        for item in cuts:
            req(type(item) is list and len(item) == 2, "bad cut item")
            w, hi = item
            check_word(w, sgr)
            req(is_z6(hi), "bad H6")
            for o, s in zip(w, sgr):
                req(psd_plane(planes[s[o]], hi), "empty_W cut plane fail")
            for k in range(6):
                M[k] -= hi[k]
        req(is_pd_both(M), "empty_W M not PD")
        return {"type": "empty_W", "nodes": 0, "nG": 0, "max_gd": 0}

    elif pt == "clique":
        req(set(proof.keys()) == {"type", "K", "words", "cuts", "pairs"}, "bad clique keys")
        K = proof["K"]
        req(is_int(K) and K == expected_K and K >= 1, "bad K")
        used = sorted({r for s in sgr for r in s})
        g2l = {r: i for i, r in enumerate(used)}
        lines, l_inc = build_local_gens(rays, used)
        words = proof["words"]
        req(type(words) is list and len(words) == K + 1, "bad clique words")
        seen_w = set()
        rmasks = []
        for w in words:
            check_word(w, sgr)
            tw = tuple(w)
            req(tw not in seen_w, "dup word")
            seen_w.add(tw)
            rm = 0
            for o, s in zip(tw, sgr):
                rm |= 1 << g2l[s[o]]
            rmasks.append(rm)
        cuts = proof["cuts"]
        req(type(cuts) is list, "bad cuts")
        cut_H = []
        for item in cuts:
            req(type(item) is list and len(item) == 2, "bad cut item")
            w, hi = item
            check_word(w, sgr)
            req(is_z6(hi), "bad cut H6")
            for o, s in zip(w, sgr):
                req(psd_plane(planes[s[o]], hi), "cut plane fail")
            cut_H.append(hi)
        pairs = proof["pairs"]
        req(type(pairs) is list and len(pairs) == (K + 1) * K // 2, "bad pairs len")
        seen_p = set()
        for pitem in pairs:
            req(type(pitem) is list and len(pitem) == 4, "bad pair item")
            i, j, hi, cp = pitem
            req(is_int(i) and is_int(j) and 0 <= i < j < K + 1 and (i, j) not in seen_p, "bad pair idx")
            seen_p.add((i, j))
            req(is_z6(hi) and type(cp) is list, "bad pair H/cp")
            ri, rj = rmasks[i], rmasks[j]
            for lv, inc in zip(lines, l_inc):
                if (inc & ri) and (inc & rj):
                    req(quad(lv, hi) >= 0, "pair line < 0")
            sh = ri & rj
            while sh:
                lb = sh & -sh
                req(psd_plane(planes[used[lb.bit_length() - 1]], hi), "pair plane fail")
                sh ^= lb
            M = [-x for x in hi]
            sc = set()
            for citem in cp:
                req(type(citem) is list and len(citem) == 2, "bad cp item")
                ci, cc = citem
                req(is_int(ci) and 0 <= ci < len(cut_H) and ci not in sc and is_int(cc) and cc > 0, "bad cp")
                sc.add(ci)
                ch = cut_H[ci]
                for k in range(6):
                    M[k] -= cc * ch[k]
            req(is_pd_both(M), "pair M not PD")
        return {"type": "clique", "nodes": 0, "nG": 0, "max_gd": 0}

    elif pt == "tree":
        req(set(proof.keys()) == {"type", "K", "words", "cuts", "prunes", "tree"}, "bad tree keys")
        K = proof["K"]
        req(is_int(K) and K == expected_K and K >= 1, "bad K")
        used = sorted({r for s in sgr for r in s})
        nr = len(used)
        g2l = {r: i for i, r in enumerate(used)}
        lines, l_inc = build_local_gens(rays, used)
        nl = len(lines)
        l_pl = [planes[r] for r in used]
        words = proof["words"]
        req(type(words) is list and len(words) >= 1, "empty words")
        seen_w = set()
        w_elig = []
        for w in words:
            check_word(w, sgr)
            tw = tuple(w)
            req(tw not in seen_w, "dup word")
            seen_w.add(tw)
            rm = 0
            for o, s in zip(tw, sgr):
                rm |= 1 << g2l[s[o]]
            em = rm << nl
            for li, inc in enumerate(l_inc):
                if inc & rm:
                    em |= 1 << li
            w_elig.append(em)
        cuts = proof["cuts"]
        req(type(cuts) is list, "bad cuts")
        cut_H = []
        for item in cuts:
            req(type(item) is list and len(item) == 2, "bad cut item")
            w, hi = item
            check_word(w, sgr)
            req(is_z6(hi), "bad cut H6")
            for o, s in zip(w, sgr):
                req(psd_plane(planes[s[o]], hi), "cut plane fail")
            cut_H.append(hi)
        prunes = proof["prunes"]
        req(type(prunes) is list and len(prunes) >= 1, "empty prunes")
        pmasks = []
        base_M = []
        base_pd = {}
        mh_ok = set()
        full_r = 1 << (nl + nr)
        for pr in prunes:
            req(type(pr) is list and len(pr) == 3, "bad prune shape")
            masks, Hs, cp = pr
            req(type(masks) is list and 0 <= len(masks) <= K and type(Hs) is list
                and len(Hs) == len(masks) and type(cp) is list, "bad prune fields")
            M = [0] * 6
            for mk, hi in zip(masks, Hs):
                req(is_int(mk) and 0 <= mk < full_r and is_z6(hi), "bad mask/H")
                hk = (mk, tuple(hi))
                if hk not in mh_ok:
                    x = mk & ((1 << nl) - 1)
                    while x:
                        lb = x & -x
                        req(quad(lines[lb.bit_length() - 1], hi) >= 0, "prune line < 0")
                        x ^= lb
                    x = mk >> nl
                    while x:
                        lb = x & -x
                        req(psd_plane(l_pl[lb.bit_length() - 1], hi), "prune plane fail")
                        x ^= lb
                    mh_ok.add(hk)
                for k in range(6):
                    M[k] -= hi[k]
            sc = set()
            for citem in cp:
                req(type(citem) is list and len(citem) == 2, "bad cp item")
                ci, cc = citem
                req(is_int(ci) and 0 <= ci < len(cut_H) and ci not in sc and is_int(cc) and cc > 0, "bad cp")
                sc.add(ci)
                ch = cut_H[ci]
                for k in range(6):
                    M[k] -= cc * ch[k]
            pmasks.append(masks)
            base_M.append(M)

        nw = len(words)
        stk = [(proof["tree"], 0, (), ())]
        cnt = 0
        nG = 0
        max_gd = 0
        used_pids = set()
        while stk:
            node, pl, bins, g_stack = stk.pop()
            req(type(node) is list and len(node) >= 2 and type(node[0]) is str, "bad node")
            cnt += 1
            tg = node[0]
            if len(g_stack) > max_gd:
                max_gd = len(g_stack)
            if tg == "P":
                req(len(node) in (2, 3) and is_int(node[1]) and 0 <= node[1] < len(pmasks), "bad P")
                pid = node[1]
                used_pids.add(pid)
                pm = pmasks[pid]
                if len(pm) >= 1:
                    req(len(bins) >= 1 and match_subseteq(pm, bins), "P match fail")
                if len(node) == 2:
                    if pid not in base_pd:
                        req(is_pd_both(base_M[pid]), "prune M not PD")
                        base_pd[pid] = True
                else:
                    gp = node[2]
                    req(type(gp) is list and len(gp) >= 1, "bad gp")
                    M = list(base_M[pid])
                    sg = set()
                    for gitem in gp:
                        req(type(gitem) is list and len(gitem) == 2, "bad gp item")
                        gi, gc = gitem
                        req(is_int(gi) and 0 <= gi < len(g_stack) and gi not in sg
                            and is_int(gc) and gc > 0, "bad gp ref")
                        sg.add(gi)
                        gh = g_stack[gi]
                        for k in range(6):
                            M[k] -= gc * gh[k]
                    req(is_pd_both(M), "P g_cut M not PD")
            elif tg == "G":
                req(len(node) == 4, "bad G len")
                _, L6, left_s, right_s = node
                req(is_z6(L6) and any(x != 0 for x in L6), "G requires nonzero Z^6 L")
                nG += 1
                stk.append((right_s, pl, bins, g_stack + ([-x for x in L6],)))
                stk.append((left_s, pl, bins, g_stack + (L6,)))
            elif tg == "F":
                req(len(node) == 4, "bad F len")
                _, wi, r, sub = node
                req(is_int(wi) and 0 <= wi < nw and not ((pl >> wi) & 1), "bad F wi")
                req(is_int(r) and 0 <= r < len(bins) and (bins[r] & ~w_elig[wi]) == 0, "bad F subset")
                stk.append((sub, pl | (1 << wi), bins, g_stack))
            elif tg == "B":
                req(len(node) == 3 and type(node[2]) is list, "bad B")
                _, wi, subs = node
                req(is_int(wi) and 0 <= wi < nw and not ((pl >> wi) & 1), "bad B wi")
                nb = len(bins)
                req(len(subs) == nb + (1 if nb < K else 0), "bad B kids")
                ew = w_elig[wi]
                npl = pl | (1 << wi)
                if nb < K:
                    stk.append((subs[nb], npl, bins + (ew,), g_stack))
                for r in range(nb - 1, -1, -1):
                    stk.append((subs[r], npl, bins[:r] + (bins[r] & ew,) + bins[r + 1:], g_stack))
            else:
                raise ValueError(f"bad tag {tg!r}")
        req(len(used_pids) == len(pmasks), "unreferenced prune")
        return {"type": "tree", "nodes": cnt, "nG": nG, "max_gd": max_gd}
    else:
        raise ValueError(f"unknown proof type {pt!r}")


def verify_bundle_data(geo, data, global_seen=None):
    bperms = geo["bperms"]
    req(type(data) is dict and set(data.keys()) == {"kind", "entries"}, "bad real2 bundle keys")
    req(data["kind"] == "real2_all_state_bundle_z6", f"bad kind {data['kind']!r}")
    req(type(data["entries"]) is list and len(data["entries"]) >= 1, "bad/empty entries")
    seen = set() if global_seen is None else global_seen
    tc = Counter()
    tot_cfgs = 0
    tot_nd = 0
    tot_ng = 0
    max_gd = 0
    samples = {"empty_W": None, "clique": None, "tree": None}
    for ei, ent in enumerate(data["entries"]):
        req(type(ent) is dict and set(ent.keys()) == {"tag", "idx", "m", "K", "orbit_size", "proof"},
            f"entry {ei} bad keys")
        tag, idx, m, K, sz, pr = ent["tag"], ent["idx"], ent["m"], ent["K"], ent["orbit_size"], ent["proof"]
        req(type(tag) is str and len(tag) >= 1 and is_int(m) and 7 <= m <= 11 and is_int(K) and K >= 1,
            f"entry {ei} bad header")
        req(K == 44 // m, f"entry {ei} K={K} != 44 // {m} = {44 // m}")
        req(type(idx) is list and len(idx) == m and idx == sorted(set(idx))
            and all(is_int(b) and 0 <= b < 26 for b in idx), f"entry {ei} bad idx")
        orb = {tuple(sorted(bp[b] for b in idx)) for bp in bperms}
        req(is_int(sz) and sz == len(orb), f"entry {ei} O(3,Z) orbit_size {sz} != {len(orb)}")
        co = min(orb)
        req(co not in seen, f"dup real2 orbit {idx}")
        seen.add(co)
        sgr = [geo["bases"][b] for b in idx]
        st = verify_proof(geo, sgr, K, pr)
        tc[st["type"]] += 1
        tot_cfgs += sz
        tot_nd += st["nodes"]
        tot_ng += st["nG"]
        if st["max_gd"] > max_gd:
            max_gd = st["max_gd"]
        if samples[st["type"]] is None:
            samples[st["type"]] = (ent, sgr, K, pr)
    return {
        "orbits": len(data["entries"]),
        "o3z_cfgs": tot_cfgs,
        "types": dict(sorted(tc.items())),
        "nodes": tot_nd,
        "nG": tot_ng,
        "max_gd": max_gd,
        "samples": samples,
    }


def _shift_g_refs(nd, delta=1):
    if nd[0] == "P":
        if len(nd) == 3:
            return ["P", nd[1], [[gi + delta, gc] for gi, gc in nd[2]]]
        return list(nd)
    if nd[0] == "G":
        return ["G", list(nd[1]), _shift_g_refs(nd[2], delta), _shift_g_refs(nd[3], delta)]
    if nd[0] == "F":
        return ["F", nd[1], nd[2], _shift_g_refs(nd[3], delta)]
    return ["B", nd[1], [_shift_g_refs(c, delta) for c in nd[2]]]


def run_selftest(geo, samples):
    n_ok = 0

    def must_fail(name, fn):
        nonlocal n_ok
        try:
            fn()
        except ValueError:
            n_ok += 1
            return
        raise AssertionError(f"HOSTILE NEG CTRL NOT REJECTED: {name}")

    # 1. Exact PD positive + negative controls (Sylvester == Fraction LDL^T)
    req(is_pd_both([2, 2, 2, 1, 0, 0]), "PD matrix rejected")
    for idx_m, mat in enumerate((
        [0, 1, 1, 0, 0, 0],
        [1, 1, 1, 1, 0, 0],
        [1, 1, 0, 0, 0, 0],
        [2, 2, 2, 1, 1, 2],
        [-1, 2, 2, 0, 0, 0],
        [1, 2, 3, 2, 0, 0],
    )):
        req(not is_pd_both(mat), f"non-PD accepted #{idx_m}")
        n_ok += 1

    # 2. Strict JSON parser controls (duplicate keys, NaN, Infinity)
    must_fail("json_dup_key", lambda: strict_json_loads('{"a": 1, "a": 2}'))
    must_fail("json_nan", lambda: strict_json_loads('{"a": NaN}'))
    must_fail("json_inf", lambda: strict_json_loads('{"a": Infinity}'))
    must_fail("json_ninf", lambda: strict_json_loads('{"a": -Infinity}'))

    # 3. Synthetic controls (always active regardless of which proof types exist in bundle)
    syn_idx = list(range(10))
    syn_sgr = [geo["bases"][b] for b in syn_idx]
    must_fail("syn_unknown_type", lambda: verify_proof(geo, syn_sgr, 4, {"type": "magic"}))
    must_fail("syn_non_dict", lambda: verify_proof(geo, syn_sgr, 4, []))
    must_fail("syn_emp_empty", lambda: verify_proof(geo, syn_sgr, 4, {"type": "empty_W", "cuts": []}))
    must_fail("syn_emp_zero", lambda: verify_proof(geo, syn_sgr, 4, {"type": "empty_W", "cuts": [[[0]*10, [0]*6]]}))
    must_fail("syn_emp_bool", lambda: verify_proof(geo, syn_sgr, 4, {"type": "empty_W", "cuts": [[[0]*10, [True, -1, -1, 0, 0, 0]]]}))
    must_fail("syn_emp_float", lambda: verify_proof(geo, syn_sgr, 4, {"type": "empty_W", "cuts": [[[0]*10, [-1.0, -1, -1, 0, 0, 0]]]}))
    must_fail("syn_emp_none", lambda: verify_proof(geo, syn_sgr, 4, {"type": "empty_W", "cuts": None}))
    must_fail("syn_emp_extra_key", lambda: verify_proof(geo, syn_sgr, 4, {"type": "empty_W", "cuts": [[[0]*10, [0]*6]], "extra": 1}))
    must_fail("syn_emp_bad_word_len", lambda: verify_proof(geo, syn_sgr, 4, {"type": "empty_W", "cuts": [[[0]*9, [-1,-1,-1,0,0,0]]]}))
    must_fail("syn_emp_bad_outcome", lambda: verify_proof(geo, syn_sgr, 4, {"type": "empty_W", "cuts": [[[3]+[0]*9, [-1,-1,-1,0,0,0]]]}))
    must_fail("syn_emp_bool_outcome", lambda: verify_proof(geo, syn_sgr, 4, {"type": "empty_W", "cuts": [[[True]+[0]*9, [-1,-1,-1,0,0,0]]]}))
    must_fail("syn_clq_bad_len", lambda: verify_proof(geo, syn_sgr, 4, {"type": "clique", "K": 4, "words": [[0]*10], "cuts": [], "pairs": []}))
    must_fail("syn_clq_bad_K", lambda: verify_proof(geo, syn_sgr, 4, {"type": "clique", "K": 5, "words": [[0]*10]*6, "cuts": [], "pairs": []}))

    # Synthetic G-split negative control (left branch has +I, right has -I; left leaf cannot be PD)
    syn_g_bad = {
        "type": "tree", "K": 4, "words": [[0]*10], "cuts": [],
        "prunes": [[[], [], []]],
        "tree": [
            "G", [1, 1, 1, 0, 0, 0],
            ["G", [1, -1, 0, 0, 0, 0],
             ["P", 0, [[0, 1]]],
             ["P", 0, [[0, 1]]]],
            ["P", 0, [[0, 1]]],
        ],
    }
    must_fail("syn_g_same_sign_both", lambda: verify_proof(geo, syn_sgr, 4, syn_g_bad))
    # Depth-2 valid tautology on -I: left has -I (so M = -(-I) = +I > 0!), right splits on L2=[1,-1,0,0,0,0]
    must_fail("syn_g_zero_L", lambda: verify_proof(geo, syn_sgr, 4, {
        "type": "tree", "K": 4, "words": [[0]*10], "cuts": [], "prunes": [[[], [], []]],
        "tree": ["G", [0]*6, ["P", 0, [[0, 1]]], ["P", 0, [[0, 1]]]],
    }))
    must_fail("syn_g_bool_L", lambda: verify_proof(geo, syn_sgr, 4, {
        "type": "tree", "K": 4, "words": [[0]*10], "cuts": [], "prunes": [[[], [], []]],
        "tree": ["G", [True, 0, 0, 0, 0, 0], ["P", 0, [[0, 1]]], ["P", 0, [[0, 1]]]],
    }))
    must_fail("syn_g_float_L", lambda: verify_proof(geo, syn_sgr, 4, {
        "type": "tree", "K": 4, "words": [[0]*10], "cuts": [], "prunes": [[[], [], []]],
        "tree": ["G", [1.0, 1, 1, 0, 0, 0], ["P", 0, [[0, 1]]], ["P", 0, [[0, 1]]]],
    }))
    must_fail("syn_g_short_L", lambda: verify_proof(geo, syn_sgr, 4, {
        "type": "tree", "K": 4, "words": [[0]*10], "cuts": [], "prunes": [[[], [], []]],
        "tree": ["G", [1, 1, 1, 0, 0], ["P", 0, [[0, 1]]], ["P", 0, [[0, 1]]]],
    }))
    must_fail("syn_g_neg_gc", lambda: verify_proof(geo, syn_sgr, 4, {
        "type": "tree", "K": 4, "words": [[0]*10], "cuts": [], "prunes": [[[], [], []]],
        "tree": ["G", [1, 1, 1, 0, 0, 0], ["P", 0, [[0, -1]]], ["P", 0, [[0, 1]]]],
    }))
    must_fail("syn_g_zero_gc", lambda: verify_proof(geo, syn_sgr, 4, {
        "type": "tree", "K": 4, "words": [[0]*10], "cuts": [], "prunes": [[[], [], []]],
        "tree": ["G", [-1, -1, -1, 0, 0, 0], ["P", 0, [[0, 0]]], ["P", 0, [[0, 1]]]],
    }))
    must_fail("syn_g_dup_gi", lambda: verify_proof(geo, syn_sgr, 4, {
        "type": "tree", "K": 4, "words": [[0]*10], "cuts": [], "prunes": [[[], [], []]],
        "tree": ["G", [-1, -1, -1, 0, 0, 0], ["P", 0, [[0, 1], [0, 1]]], ["P", 0, [[0, 1]]]],
    }))
    must_fail("syn_g_oob_gi", lambda: verify_proof(geo, syn_sgr, 4, {
        "type": "tree", "K": 4, "words": [[0]*10], "cuts": [], "prunes": [[[], [], []]],
        "tree": ["G", [-1, -1, -1, 0, 0, 0], ["P", 0, [[1, 1]]], ["P", 0, [[0, 1]]]],
    }))
    must_fail("syn_g_empty_gp", lambda: verify_proof(geo, syn_sgr, 4, {
        "type": "tree", "K": 4, "words": [[0]*10], "cuts": [], "prunes": [[[], [], []]],
        "tree": ["G", [-1, -1, -1, 0, 0, 0], ["P", 0, []], ["P", 0, [[0, 1]]]],
    }))
    must_fail("syn_g_bad_arity", lambda: verify_proof(geo, syn_sgr, 4, {
        "type": "tree", "K": 4, "words": [[0]*10], "cuts": [], "prunes": [[[], [], []]],
        "tree": ["G", [1, 1, 1, 0, 0, 0], ["P", 0, [[0, 1]]]],
    }))

    # 4. Live-certificate mutations (real verified entries from bundle)
    if samples["empty_W"] is not None:
        _, sgr, K, pr = samples["empty_W"]
        q = copy.deepcopy(pr); q["cuts"][0][1][0] -= 10**9
        must_fail("live_emp_bad_plane", lambda q=q: verify_proof(geo, sgr, K, q))
        q = copy.deepcopy(pr); q["cuts"][0][1][0] += 10**12
        must_fail("live_emp_not_pd", lambda q=q: verify_proof(geo, sgr, K, q))
        q = copy.deepcopy(pr); q["cuts"].pop()
        if q["cuts"]:
            must_fail("live_emp_drop_cut", lambda q=q: verify_proof(geo, sgr, K, q))

    if samples["clique"] is not None:
        _, sgr, K, pr = samples["clique"]
        q = copy.deepcopy(pr); q["words"][1] = list(q["words"][0])
        must_fail("live_clq_dup_word", lambda q=q: verify_proof(geo, sgr, K, q))
        q = copy.deepcopy(pr); q["pairs"].pop()
        must_fail("live_clq_drop_pair", lambda q=q: verify_proof(geo, sgr, K, q))
        q = copy.deepcopy(pr); q["pairs"][0][2][0] += 10**12
        must_fail("live_clq_not_pd", lambda q=q: verify_proof(geo, sgr, K, q))

    if samples["tree"] is not None:
        ent, sgr, K, pr = samples["tree"]
        # Positive wrapped depth-2 G-split test (proves G-split handling works end-to-end)
        qp = copy.deepcopy(pr)
        eid = len(qp["prunes"])
        qp["prunes"].append([[], [], []])
        qp["tree"] = [
            "G", [1, 1, 1, 0, 0, 0],
            ["G", [2, 2, 2, 0, 0, 0], _shift_g_refs(pr["tree"], 2), ["P", eid, [[0, 1], [1, 1]]]],
            ["P", eid, [[0, 1]]],
        ]
        verify_proof(geo, sgr, K, qp)
        # Negative mutations on depth-2 G-split
        qf = copy.deepcopy(qp); qf["tree"][1] = [-1, -1, -1, 0, 0, 0]
        must_fail("live_g_flip_root", lambda q=qf: verify_proof(geo, sgr, K, q))
        qf2 = copy.deepcopy(qp); qf2["tree"][2][1] = [-2, -2, -2, 0, 0, 0]
        must_fail("live_g_flip_inner", lambda q=qf2: verify_proof(geo, sgr, K, q))
        qf3 = copy.deepcopy(qp); qf3["tree"][2][3] = ["P", eid, [[0, 2], [1, 1]]]
        must_fail("live_g_inner_not_pd", lambda q=qf3: verify_proof(geo, sgr, K, q))
        # Structural tree mutations
        q = copy.deepcopy(pr); q["tree"] = ["P", 0]
        if pr["prunes"][0][0]:
            must_fail("live_tree_root_P", lambda q=q: verify_proof(geo, sgr, K, q))
        q = copy.deepcopy(pr); q["prunes"].append([[0], [[-1, -1, -1, 0, 0, 0]], []])
        must_fail("live_tree_unref_prune", lambda q=q: verify_proof(geo, sgr, K, q))
        q = copy.deepcopy(pr); q["K"] = K + 1
        must_fail("live_tree_wrong_K", lambda q=q: verify_proof(geo, sgr, K, q))
        q = copy.deepcopy(pr); q["extra"] = 0
        must_fail("live_tree_extra_key", lambda q=q: verify_proof(geo, sgr, K, q))
        if len(pr["words"]) >= 2:
            q = copy.deepcopy(pr); q["words"][1] = list(q["words"][0])
            must_fail("live_tree_dup_word", lambda q=q: verify_proof(geo, sgr, K, q))
        if pr["tree"][0] == "B":
            q = copy.deepcopy(pr); q["tree"][2] = q["tree"][2][:-1]
            must_fail("live_tree_drop_B_kid", lambda q=q: verify_proof(geo, sgr, K, q))
        if pr["cuts"]:
            q = copy.deepcopy(pr); q["cuts"][0][1][0] -= 10**12
            must_fail("live_tree_tamper_cut", lambda q=q: verify_proof(geo, sgr, K, q))

        # Bundle-level header mutations
        e_bad = copy.deepcopy(ent); e_bad["K"] = K + 1
        must_fail("bundle_bad_K", lambda e=e_bad: verify_bundle_data(geo, {"kind": "real2_all_state_bundle_z6", "entries": [e]}))
        e_bad = copy.deepcopy(ent); e_bad["orbit_size"] = ent["orbit_size"] + 1
        must_fail("bundle_bad_orbit_size", lambda e=e_bad: verify_bundle_data(geo, {"kind": "real2_all_state_bundle_z6", "entries": [e]}))
        e_bad = copy.deepcopy(ent); e_bad["idx"] = list(reversed(ent["idx"]))
        must_fail("bundle_unsorted_idx", lambda e=e_bad: verify_bundle_data(geo, {"kind": "real2_all_state_bundle_z6", "entries": [e]}))
        e_dup = copy.deepcopy(ent)
        must_fail("bundle_dup_orbit", lambda e=e_dup: verify_bundle_data(geo, {"kind": "real2_all_state_bundle_z6", "entries": [ent, e]}))
        must_fail("bundle_extra_key", lambda: verify_bundle_data(geo, {"kind": "real2_all_state_bundle_z6", "entries": [ent], "x": 1}))
        must_fail("bundle_bad_kind", lambda: verify_bundle_data(geo, {"kind": "wrong", "entries": [ent]}))

    return n_ok


def main():
    check_runtime_assertions()
    args = sys.argv[1:]
    do_st = "--selftest" in args
    paths = [a for a in args if a != "--selftest"]
    req(len(paths) >= 1, "usage: verify_real2_z_r7.py [--selftest] <bundle.json[.gz]> ...")
    geo = build_real2_geo()
    global_seen = set()
    samples = {"empty_W": None, "clique": None, "tree": None}
    grand_orbs = 0
    grand_cfgs = 0
    grand_nodes = 0
    grand_ng = 0
    grand_gd = 0
    t_all = time.time()
    for path in paths:
        t0 = time.time()
        p = Path(path)
        if p.suffix == ".gz":
            with gzip.open(p, "rt", encoding="utf-8") as fh:
                raw = fh.read()
        else:
            raw = p.read_text(encoding="utf-8")
        data = strict_json_loads(raw)
        st = verify_bundle_data(geo, data, global_seen=global_seen)
        grand_orbs += st["orbits"]
        grand_cfgs += st["o3z_cfgs"]
        grand_nodes += st["nodes"]
        grand_ng += st["nG"]
        if st["max_gd"] > grand_gd:
            grand_gd = st["max_gd"]
        for k, v in st["samples"].items():
            if samples[k] is None and v is not None:
                samples[k] = v
        print(f"[PASS] {p.name}: orbits={st['orbits']} o3z_cfgs={st['o3z_cfgs']} "
              f"types={st['types']} nodes={st['nodes']} G_splits={st['nG']} "
              f"max_gd={st['max_gd']} bytes={p.stat().st_size:,} ({time.time() - t0:.2f}s)")
    print(f"[SUMMARY] Verified {len(paths)} shard(s): orbits={grand_orbs} o3z_cfgs={grand_cfgs} "
          f"nodes={grand_nodes:,} G_splits={grand_ng} max_gd={grand_gd} ({time.time() - t_all:.2f}s)")
    if do_st:
        nr = run_selftest(geo, samples)
        req(nr >= 25, f"expected >= 25 negative controls, ran {nr}")
        print(f"[PASS] SELFTEST: {nr}/{nr} hostile negative controls rejected with ValueError.")


if __name__ == "__main__":
    main()
