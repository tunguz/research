#!/usr/bin/env python3
"""Standalone stock Python 3.9 stdlib exact pure-Z all-state verifier for `real2`
({0, +-1, +-2}^3 \\ {0}: 49 rays, 26 projective bases, O(3, Z) symmetry group).

ZERO repo / third-party imports. Rejects `python3 -O`.
Cross-checks every dual positive-definiteness proof using TWO independent exact methods:
  (1) Exact pure-integer Sylvester principal minors, AND
  (2) Exact `fractions.Fraction` symmetric LDL^T pivot factorization.

Mathematical soundness over ALL COMPLEX two-qutrit states and ALL finite complex POVMs:
For any shared two-qutrit state rho >= 0 and finite complex opposing POVMs {E_{y,b}},
set F_{y,b} = Tr_B((I x E_{y,b}) rho) >= 0 and take the real part R_{y,b} = (F_{y,b} + F_{y,b}*)/2.
Then R_{y,b} is real symmetric PSD, sum_b R_{y,b} = Re(rho_A) =: G_R >= 0 (Tr G_R = 1),
and for any real ray a in R^3, a^T F_{y,b} a = 0 <=> a^T R_{y,b} a = 0 (since Im(F) is skew-symmetric).
Hence ruling out all real symmetric G_R >= 0 (Tr G_R = 1) and real symmetric PSD R_{y,b}
rules out ALL complex shared states (incl. rank-deficient) and ALL complex finite POVMs!

Supports proof types: `empty_W`, `clique`, and `tree` (`B`, `F`, `P`, and exact tautological
`G`-split `["G", L_z6, left, right]`, nonzero `L_z6 in Z^6`, left adds `+L`, right adds `-L`).
Enforces `K == 44 // m` for `7 <= m <= 11`.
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


def req(cond, msg):
    if not cond:
        raise ValueError(msg)


def is_int(x):
    return type(x) is int


def is_z6(h):
    return isinstance(h, list) and len(h) == 6 and all(is_int(x) for x in h)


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
    rays = []; seen = set()
    for v in itertools.product(vals, repeat=3):
        if v == (0, 0, 0):
            continue
        rv = canon_ray(v)
        if rv not in seen:
            seen.add(rv); rays.append(rv)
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

    # O(3, Z) signed permutations (48 matrices -> 24 projective ray permutations)
    bperms_set = set()
    g_mats = []; g_rperms = []
    for perm in itertools.permutations(range(3)):
        for sgn in itertools.product((1, -1), repeat=3):
            rp = tuple(rmap[canon_ray((sgn[0]*r[perm[0]], sgn[1]*r[perm[1]], sgn[2]*r[perm[2]]))] for r in rays)
            bp = tuple(bmap[frozenset(rp[ri] for ri in bas)] for bas in bases)
            if bp not in bperms_set:
                bperms_set.add(bp)
                g_mats.append((perm, sgn))
                g_rperms.append(rp)
    bperms = sorted(bperms_set)
    req(len(bperms) == 24, f"expected 24 projective O(3,Z) elements, got {len(bperms)}")
    return {"rays": rays, "bases": bases, "planes": planes, "bperms": bperms,
            "g_mats": g_mats, "g_rperms": g_rperms}


def build_local_gens(rays, used):
    l_rays = [rays[r] for r in used]
    lmap = {}; lines = []
    for i in range(len(l_rays)):
        for j in range(i + 1, len(l_rays)):
            lv = canon_ray(cross(l_rays[i], l_rays[j]))
            if lv not in lmap:
                lmap[lv] = len(lines); lines.append(lv)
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


def check_word(w, sgr):
    req(isinstance(w, list) and len(w) == len(sgr), "bad word len")
    for o, s in zip(w, sgr):
        req(is_int(o) and 0 <= o < len(s), "bad word outcome")


def verify_proof(geo, sgr, expected_K, proof):
    req(isinstance(proof, dict) and "type" in proof, "bad proof")
    pt = proof["type"]
    planes = geo["planes"]; rays = geo["rays"]

    if pt == "empty_W":
        req(set(proof.keys()) == {"type", "cuts"}, "bad empty_W keys")
        cuts = proof["cuts"]
        req(isinstance(cuts, list) and len(cuts) >= 1, "empty cuts")
        M = [0] * 6
        for item in cuts:
            req(isinstance(item, list) and len(item) == 2, "bad cut item")
            w, hi = item
            check_word(w, sgr); req(is_z6(hi), "bad H6")
            for o, s in zip(w, sgr):
                req(psd_plane(planes[s[o]], hi), "empty_W cut plane fail")
            for k in range(6):
                M[k] -= hi[k]
        req(is_pd_both(M), "empty_W M not PD")
        return {"type": "empty_W", "nodes": 0, "nG": 0}

    elif pt == "clique":
        req(set(proof.keys()) == {"type", "K", "words", "cuts", "pairs"}, "bad clique keys")
        K = proof["K"]
        req(is_int(K) and K == expected_K and K >= 1, "bad K")
        used = sorted({r for s in sgr for r in s})
        g2l = {r: i for i, r in enumerate(used)}
        lines, l_inc = build_local_gens(rays, used)
        words = proof["words"]
        req(isinstance(words, list) and len(words) == K + 1, "bad clique words")
        seen_w = set(); rmasks = []
        for w in words:
            check_word(w, sgr); tw = tuple(w)
            req(tw not in seen_w, "dup word"); seen_w.add(tw)
            rm = 0
            for o, s in zip(tw, sgr):
                rm |= 1 << g2l[s[o]]
            rmasks.append(rm)
        cuts = proof["cuts"]; req(isinstance(cuts, list), "bad cuts")
        cut_H = []
        for item in cuts:
            req(isinstance(item, list) and len(item) == 2, "bad cut item")
            w, hi = item
            check_word(w, sgr); req(is_z6(hi), "bad cut H6")
            for o, s in zip(w, sgr):
                req(psd_plane(planes[s[o]], hi), "cut plane fail")
            cut_H.append(hi)
        pairs = proof["pairs"]
        req(isinstance(pairs, list) and len(pairs) == (K + 1) * K // 2, "bad pairs len")
        seen_p = set()
        for pitem in pairs:
            req(isinstance(pitem, list) and len(pitem) == 4, "bad pair item")
            i, j, hi, cp = pitem
            req(is_int(i) and is_int(j) and 0 <= i < j < K + 1 and (i, j) not in seen_p, "bad pair idx")
            seen_p.add((i, j)); req(is_z6(hi) and isinstance(cp, list), "bad pair H/cp")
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
                req(isinstance(citem, list) and len(citem) == 2, "bad cp item")
                ci, cc = citem
                req(is_int(ci) and 0 <= ci < len(cut_H) and ci not in sc and is_int(cc) and cc > 0, "bad cp")
                sc.add(ci)
                ch = cut_H[ci]
                for k in range(6):
                    M[k] -= cc * ch[k]
            req(is_pd_both(M), "pair M not PD")
        return {"type": "clique", "nodes": 0, "nG": 0}

    elif pt == "tree":
        req(set(proof.keys()) == {"type", "K", "words", "cuts", "prunes", "tree"}, "bad tree keys")
        K = proof["K"]
        req(is_int(K) and K == expected_K and K >= 1, "bad K")
        used = sorted({r for s in sgr for r in s})
        nr = len(used); g2l = {r: i for i, r in enumerate(used)}
        lines, l_inc = build_local_gens(rays, used)
        nl = len(lines); l_pl = [planes[r] for r in used]
        words = proof["words"]
        req(isinstance(words, list) and len(words) >= 1, "empty words")
        seen_w = set(); w_elig = []
        for w in words:
            check_word(w, sgr); tw = tuple(w)
            req(tw not in seen_w, "dup word"); seen_w.add(tw)
            rm = 0
            for o, s in zip(tw, sgr):
                rm |= 1 << g2l[s[o]]
            em = rm << nl
            for li, inc in enumerate(l_inc):
                if inc & rm:
                    em |= 1 << li
            w_elig.append(em)
        cuts = proof["cuts"]; req(isinstance(cuts, list), "bad cuts")
        cut_H = []
        for item in cuts:
            req(isinstance(item, list) and len(item) == 2, "bad cut item")
            w, hi = item
            check_word(w, sgr); req(is_z6(hi), "bad cut H6")
            for o, s in zip(w, sgr):
                req(psd_plane(planes[s[o]], hi), "cut plane fail")
            cut_H.append(hi)
        prunes = proof["prunes"]
        req(isinstance(prunes, list) and len(prunes) >= 1, "empty prunes")
        pmasks = []; base_M = []; base_pd = {}; mh_ok = set()
        full_r = 1 << (nl + nr)
        for pid, pr in enumerate(prunes):
            req(isinstance(pr, list) and len(pr) == 3, "bad prune shape")
            masks, Hs, cp = pr
            req(isinstance(masks, list) and 0 <= len(masks) <= K and isinstance(Hs, list)
                and len(Hs) == len(masks) and isinstance(cp, list), "bad prune fields")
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
                req(isinstance(citem, list) and len(citem) == 2, "bad cp item")
                ci, cc = citem
                req(is_int(ci) and 0 <= ci < len(cut_H) and ci not in sc and is_int(cc) and cc > 0, "bad cp")
                sc.add(ci)
                ch = cut_H[ci]
                for k in range(6):
                    M[k] -= cc * ch[k]
            pmasks.append(masks); base_M.append(M)

        nw = len(words); stk = [(proof["tree"], 0, (), ())]
        cnt = 0; nG = 0; used_pids = set()
        while stk:
            node, pl, bins, g_stack = stk.pop()
            req(isinstance(node, list) and len(node) >= 2, "bad node")
            cnt += 1; tg = node[0]
            if tg == "P":
                req(len(node) in (2, 3) and is_int(node[1]) and 0 <= node[1] < len(pmasks), "bad P")
                pid = node[1]; used_pids.add(pid); pm = pmasks[pid]
                if len(pm) >= 1:
                    req(len(bins) >= 1 and match_subseteq(pm, bins), "P match fail")
                if len(node) == 2:
                    if pid not in base_pd:
                        req(is_pd_both(base_M[pid]), "prune M not PD")
                        base_pd[pid] = True
                else:
                    gp = node[2]; req(isinstance(gp, list) and len(gp) >= 1, "bad gp")
                    M = list(base_M[pid]); sg = set()
                    for gitem in gp:
                        req(isinstance(gitem, list) and len(gitem) == 2, "bad gp item")
                        gi, gc = gitem
                        req(is_int(gi) and 0 <= gi < len(g_stack) and gi not in sg and is_int(gc) and gc > 0, "bad gp ref")
                        sg.add(gi); gh = g_stack[gi]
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
                req(len(node) == 3 and isinstance(node[2], list), "bad B")
                _, wi, subs = node
                req(is_int(wi) and 0 <= wi < nw and not ((pl >> wi) & 1), "bad B wi")
                nb = len(bins); req(len(subs) == nb + (1 if nb < K else 0), "bad B kids")
                ew = w_elig[wi]; npl = pl | (1 << wi)
                if nb < K:
                    stk.append((subs[nb], npl, bins + (ew,), g_stack))
                for r in range(nb - 1, -1, -1):
                    stk.append((subs[r], npl, bins[:r] + (bins[r] & ew,) + bins[r+1:], g_stack))
            else:
                raise ValueError(f"bad tag {tg}")
        req(len(used_pids) == len(pmasks), "unreferenced prune")
        return {"type": "tree", "nodes": cnt, "nG": nG}
    else:
        raise ValueError(f"unknown proof type {pt}")


def run_selftest(geo, s_emp, s_clq, s_tree):
    n_ok = 0
    for mat in ([0, 1, 1, 0, 0, 0], [1, 1, 1, 1, 0, 0], [1, 1, 0, 0, 0, 0], [2, 2, 2, 1, 1, 2]):
        req(not is_pd_both(mat), "singular accepted")
        n_ok += 1
    req(is_pd_both([2, 2, 2, 1, 0, 0]), "PD rejected")
    muts = []
    if s_emp is not None:
        sgr, K, pr = s_emp
        for nm, fn in [
            ("emp_bad_plane", lambda p: p["cuts"][0][1].__setitem__(0, p["cuts"][0][1][0] - 10**9)),
            ("emp_not_pd", lambda p: p["cuts"][0][1].__setitem__(0, p["cuts"][0][1][0] + 10**12)),
            ("emp_bool", lambda p: p["cuts"][0][1].__setitem__(0, True)),
            ("emp_float", lambda p: p["cuts"][0][1].__setitem__(0, 1.0)),
            ("emp_none", lambda p: p.__setitem__("cuts", None)),
            ("emp_extra", lambda p: p.__setitem__("x", 1)),
            ("emp_zero", lambda p: p.__setitem__("cuts", [[p["cuts"][0][0], [0]*6]])),
        ]:
            q = copy.deepcopy(pr); fn(q); muts.append((nm, sgr, K, q))
    if s_clq is not None:
        sgr, K, pr = s_clq
        q1 = copy.deepcopy(pr); q1["words"][1] = list(q1["words"][0]); muts.append(("clq_dup", sgr, K, q1))
        q2 = copy.deepcopy(pr); q2["pairs"].pop(); muts.append(("clq_drop", sgr, K, q2))
        q3 = copy.deepcopy(pr); q3["pairs"][0][2][0] += 10**12; muts.append(("clq_nopd", sgr, K, q3))
        q4 = copy.deepcopy(pr); q4["K"] = K + 1; muts.append(("clq_badK", sgr, K, q4))
    if s_tree is not None:
        sgr, K, pr = s_tree
        q1 = copy.deepcopy(pr); q1["tree"] = ["P", 0]; muts.append(("tree_rootP", sgr, K, q1))
        q2 = copy.deepcopy(pr); q2["prunes"].append([[0], [[-1,-1,-1,0,0,0]], []]); muts.append(("tree_unref", sgr, K, q2))
        q3 = copy.deepcopy(pr); q3["tree"] = ["G", [0]*6, copy.deepcopy(pr["tree"]), copy.deepcopy(pr["tree"])]; muts.append(("g_zeroL", sgr, K, q3))
        q4 = copy.deepcopy(pr); q4["tree"] = ["G", [True,0,0,0,0,0], copy.deepcopy(pr["tree"]), copy.deepcopy(pr["tree"])]; muts.append(("g_boolL", sgr, K, q4))
        # Valid positive G-split with empty right branch + flipped sign test
        def _sh(nd):
            if nd[0] == "P": return ["P", nd[1], [[gi+1, gc] for gi, gc in nd[2]]] if len(nd) == 3 else list(nd)
            if nd[0] == "G": return ["G", list(nd[1]), _sh(nd[2]), _sh(nd[3])]
            if nd[0] == "F": return ["F", nd[1], nd[2], _sh(nd[3])]
            return ["B", nd[1], [_sh(c) for c in nd[2]]]
        qp = copy.deepcopy(pr); eid = len(qp["prunes"]); qp["prunes"].append([[], [], []])
        qp["tree"] = ["G", [1,1,1,0,0,0], _sh(pr["tree"]), ["P", eid, [[0,1]]]]
        verify_proof(geo, sgr, K, qp)
        qf = copy.deepcopy(qp); qf["tree"][1] = [-1,-1,-1,0,0,0]; muts.append(("g_flip_right", sgr, K, qf))
        qg = copy.deepcopy(qp); qg["tree"][3] = ["P", eid, [[0,0]]]; muts.append(("g_zero_gc", sgr, K, qg))
        qh = copy.deepcopy(qp); qh["tree"][3] = ["P", eid, [[1,1]]]; muts.append(("g_oob_gi", sgr, K, qh))
        qi = copy.deepcopy(qp); qi["tree"][3] = ["P", eid, []]; muts.append(("g_empty_gp", sgr, K, qi))
    # Synthetic G-split wrong-sign check (always runs even if s_tree is None)
    syn_sgr = [geo["bases"][b] for b in range(8)]
    muts.append(("syn_g_flip", syn_sgr, 5, {
        "type": "tree", "K": 5, "words": [[0]*8], "cuts": [],
        "prunes": [[[], [], []]],
        "tree": ["G", [1,1,1,0,0,0], ["P", 0, [[0,1]]], ["P", 0, [[0,1]]]],
    }))
    for nm, sgr, K, bad in muts:
        try:
            verify_proof(geo, sgr, K, bad)
        except ValueError:
            n_ok += 1; continue
        raise AssertionError(f"REAL2 NEG CTRL FAILED: {nm}")
    return n_ok


def main():
    if not __debug__:
        raise SystemExit("Run without -O (assertions enabled).")
    args = sys.argv[1:]
    do_st = "--selftest" in args
    paths = [a for a in args if a != "--selftest"]
    req(len(paths) >= 1, "supply at least one real2 bundle path")
    geo = build_real2_geo()
    bperms = geo["bperms"]
    s_emp = s_clq = s_tree = None
    for path in paths:
        t0 = time.time()
        p = Path(path)
        data = json.loads(gzip.open(p, "rt", encoding="utf-8").read()) if p.suffix == ".gz" else json.loads(p.read_text(encoding="utf-8"))
        req(isinstance(data, dict) and set(data.keys()) == {"kind", "entries"}, "bad real2 bundle keys")
        req(data["kind"] == "real2_all_state_bundle_z6", f"bad kind {data['kind']}")
        req(isinstance(data["entries"], list), "bad entries")
        seen = set(); tc = Counter(); tot_cfgs = 0; tot_nd = 0; tot_ng = 0
        for ei, ent in enumerate(data["entries"]):
            req(isinstance(ent, dict) and set(ent.keys()) == {"tag", "idx", "m", "K", "orbit_size", "proof"}, f"entry {ei} bad keys")
            tag, idx, m, K, sz, pr = ent["tag"], ent["idx"], ent["m"], ent["K"], ent["orbit_size"], ent["proof"]
            req(isinstance(tag, str) and is_int(m) and 1 <= m <= 26 and is_int(K) and K >= 1, "bad header")
            if 7 <= m <= 11:
                req(K == 44 // m, f"real2 entry {ei} K={K} != T({m})={44 // m}")
            req(isinstance(idx, list) and len(idx) == m and idx == sorted(set(idx)) and all(is_int(b) and 0 <= b < 26 for b in idx), "bad idx")
            orb = {tuple(sorted(bp[b] for b in idx)) for bp in bperms}
            req(is_int(sz) and sz == len(orb), f"entry {ei} O(3,Z) orbit_size {sz} != {len(orb)}")
            co = min(orb); req(co not in seen, f"dup real2 orbit {idx}"); seen.add(co)
            sgr = [geo["bases"][b] for b in idx]
            st = verify_proof(geo, sgr, K, pr)
            tc[st["type"]] += 1; tot_cfgs += sz; tot_nd += st["nodes"]; tot_ng += st["nG"]
            if do_st:
                if st["type"] == "empty_W" and s_emp is None: s_emp = (sgr, K, pr)
                elif st["type"] == "clique" and s_clq is None: s_clq = (sgr, K, pr)
                elif st["type"] == "tree" and s_tree is None: s_tree = (sgr, K, pr)
        print(f"REAL2 Z+LDL^T OK {p.name}: orbits={len(data['entries'])} o3z_cfgs={tot_cfgs} types={dict(tc)} nodes={tot_nd} G_splits={tot_ng} ({time.time()-t0:.2f}s)")
    if do_st:
        nr = run_selftest(geo, s_emp, s_clq, s_tree)
        print(f"REAL2 SELFTEST OK: {nr}/{nr} negative controls rejected.")


if __name__ == "__main__":
    main()
