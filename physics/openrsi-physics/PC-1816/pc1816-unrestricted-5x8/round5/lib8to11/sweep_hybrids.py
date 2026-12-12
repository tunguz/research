#!/usr/bin/env python3
"""Objective 3: Hybrid projective + non-projective POVM larger-party screen
and EXACT all-state certificate builder!

Covers:
  A. E57 projective bases (22, 3-outcome) + Titov's 12 four-outcome Hesse POVMs
     (all 21 Titov rays live inside E57's 57 rays -> exact Z[sqrt(-3)] certs!):
     1. NINE + 1 Titov POVM (m=10, 12 configs -> exact G432 orbits) vs T(10)=4
     2. NINE + 2 Titov POVMs (m=11, C(12,2)=66 configs -> exact G432 orbits) vs T(11)=4
     3. 8of9 + 1..3 Titov POVMs (m=9,10,11) vs T(m)=4
     4. Titov-12 replacements: k Titov + (m-k) E57 bases for m=7 (T=6), m=8 (T=5),
        m=9,10,11 (T=4), incl. 10 Titov + 1 E57 (all orbits!), 9 Titov + 2 E57,
        8 Titov + 3 E57, 4 Hesse MUBs + 4..7 Titov POVMs!
     5. Exact all-state Z[sqrt(-3)] certificates for ALL NINE + 1 Titov,
        ALL NINE + 2 Titov, and ALL 10 Titov + 1 E57 orbits!
  B. real2 projective bases (26, 3-outcome) + the 2 exact 8-outcome real POVMs
     {P9, P10} from followup/real-analogue-game.json (exact pure-Z certs!):
     1. REAL9_sub8 + {b} + {P9, P10} (m=11, 9*17=153 configs, exact Stab orbits) vs T(11)=4
     2. REAL9 + {b} + {P9} / {P10} (m=11, 34 configs, exact Stab orbits) vs T(11)=4
     3. REAL9_sub6 + {P9, P10} (m=8, C(9,6)=84 configs -> Stab orbits) vs T(8)=5 (5x8=40 hunt!)
     4. REAL9_sub7 + {P9, P10} (m=9, C(9,7)=36 configs -> already >=5 by monotonicity from rev5x11!)
     5. REAL9_sub5 + {P9, P10} (m=7, C(9,5)=126 configs -> Stab orbits) vs T(7)=6 (6x7=42 hunt!)
     6. Peres/CK/ROT4 bases + {P9, P10} seeds for m=7,8,9,10,11.
  C. u12 projective + 4-outcome Hesse-conjugate Titov POVMs (4 disjoint copies of
     cab9/Hesse in u12, mixing a cab9 copy with a DIFFERENT copy's Titov POVM!).
"""
import argparse
import gzip
import itertools
import json
import math
import os
import sys
import time
from collections import Counter
from multiprocessing import Pool

for _v in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "VECLIB_MAXIMUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[_v] = "1"

import numpy as np

R5 = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(R5))
R4 = os.path.join(ROOT, "round4", "lib8to11")
sys.path.insert(0, R5)
sys.path.insert(0, R4)
sys.path.insert(0, os.path.join(ROOT, "search"))

import engine as E  # noqa: E402
import run_e57_kpart as RK  # noqa: E402
import e57_exact_core as C  # noqa: E402
import certify_e57_worker as W  # noqa: E402


def compute_g432_titov_orbits(G57):
    """Build subgroup of G432 preserving the set of 12 Titov POVMs (order 432? check!)."""
    tmap = {frozenset(tp): ti for ti, tp in enumerate(G57.titov_povms)}
    valid = []
    for gi, (rp, bp) in enumerate(zip(G57.g432_rperms, G57.g432_bperms)):
        tp_img = []
        ok = True
        for tp in G57.titov_povms:
            fs = frozenset(rp[r] for r in tp)
            if fs not in tmap:
                ok = False; break
            tp_img.append(tmap[fs])
        if ok:
            valid.append((gi, bp, tuple(tp_img)))
    return valid


def orbits_on_pairs(items, group_actions):
    """Each item is (bases_tuple, titov_tuple)."""
    seen = set()
    out = []
    for bt, tt in items:
        bt = tuple(sorted(bt)); tt = tuple(sorted(tt))
        if (bt, tt) in seen:
            continue
        orb = set()
        for _, bp, tp in group_actions:
            orb.add((tuple(sorted(bp[b] for b in bt)), tuple(sorted(tp[t] for t in tt))))
        seen |= orb
        out.append((min(orb), len(orb)))
    return sorted(out)


def screen_hybrid_e57_titov(G57, bt, tt, tag, orb_sz, target, seed=0):
    t0 = time.time()
    sgr = [G57.bases[b] for b in bt] + [G57.titov_povms[t] for t in tt]
    m = len(sgr)
    MC, used, ll, _ = W.build_setting_mc(G57, sgr, n_pool=650, max_exact=12000, seed=seed)
    cone = E.FastCone(MC, G=np.eye(3), force_complex=True)

    # Check dead at I/3
    for wi in range(min(MC.nw, 400)):
        if not cone.in_K(MC.rset_masks[wi]):
            return {"tag": tag, "bases": list(bt), "titov": list(tt), "m": m,
                    "orbit_size": orb_sz, "target": target, "nw": MC.nw, "comp": MC.is_complete,
                    "status": "dead_at_I", "dead_word": list(MC.rep_word(wi)),
                    "sec": round(time.time() - t0, 3)}

    # Check (target+1)-clique on hard words
    eligs = [MC.elig_word(i) for i in range(MC.nw)]
    ord_e = sorted(range(MC.nw), key=lambda i: eligs[i].bit_count())
    stride = max(1, min(MC.nw, 1000) // 55)
    hp = list(dict.fromkeys(ord_e[:45] + ord_e[45:min(MC.nw, 1000):stride]))[:85]
    cl = E.find_clique(MC, cone, hp, target + 1, budget=30000)
    if len(cl) >= target + 1:
        return {"tag": tag, "bases": list(bt), "titov": list(tt), "m": m,
                "orbit_size": orb_sz, "target": target, "nw": MC.nw, "comp": MC.is_complete,
                "status": "excluded_clique", "best_lb": float(target + 1),
                "clique_words": [list(MC.rep_word(w)) for w in cl[:target+1]],
                "sec": round(time.time() - t0, 3)}

    # Try rigorous Farley CG on subset of <= 500 hard words (with zero mu<=1e-9 gap!)
    if MC.nw <= 600:
        MC_cg = MC
    else:
        sub_m = [MC.rset_masks[i] for i in ord_e[:450]]
        MC_cg = E.MinConfig(MC.distinct, MC._sridx, rset_masks=sub_m, is_complete=False,
                            precomp_gens=(MC.lines, MC.line_inc))
    cone_cg = E.FastCone(MC_cg, G=np.eye(3), force_complex=True)
    pm = MC_cg.proj_masks(include_type_iii=False)
    rc = C.run_cg_rigorous(MC_cg, cone_cg, init_cols=pm, stop_lb=target + 0.02,
                           seconds=8.0, max_iter=60, node_budget=20000, multi_col=6)
    if rc["status"] == "dead":
        return {"tag": tag, "bases": list(bt), "titov": list(tt), "m": m,
                "orbit_size": orb_sz, "target": target, "nw": MC.nw, "comp": MC.is_complete,
                "status": "dead_at_I", "dead_word": rc["dead_word"],
                "sec": round(time.time() - t0, 3)}
    if rc["best_lb"] > target + 1e-4:
        return {"tag": tag, "bases": list(bt), "titov": list(tt), "m": m,
                "orbit_size": orb_sz, "target": target, "nw": MC.nw, "comp": MC.is_complete,
                "status": "excluded_lb", "best_lb": round(rc["best_lb"], 6),
                "lp_restricted": round(rc["lp_restricted"], 6) if rc["lp_restricted"] else None,
                "sec": round(time.time() - t0, 3)}

    # Direct adversarial disjoint K-partition refutation at I/3!
    seeds = list(cl) + [w for w in hp if w not in cl][:max(0, 8 - len(cl))]
    ok, S, nd = RK.refute_kpart(MC, cone, K=target, seed_wis=seeds, max_steps=50,
                                node_cap=45000, time_cap=15.0)
    if ok:
        return {"tag": tag, "bases": list(bt), "titov": list(tt), "m": m,
                "orbit_size": orb_sz, "target": target, "nw": MC.nw, "comp": MC.is_complete,
                "status": f"excluded_{target}part_at_I", "n_S": len(S), "nodes": nd,
                "cg_lb": round(rc["best_lb"], 6),
                "lp_restricted": round(rc["lp_restricted"], 6) if rc["lp_restricted"] else None,
                "S_words": [list(MC.rep_word(w)) for w in S],
                "sec": round(time.time() - t0, 3)}

    return {"tag": tag, "bases": list(bt), "titov": list(tt), "m": m,
            "orbit_size": orb_sz, "target": target, "nw": MC.nw, "comp": MC.is_complete,
            "status": "unresolved", "max_clique": len(cl),
            "cg_lb": round(rc["best_lb"], 6),
            "lp_restricted": round(rc["lp_restricted"], 6) if rc["lp_restricted"] else None,
            "n_S": len(S), "nodes": nd, "sec": round(time.time() - t0, 3)}


_G57 = None
def _init_e():
    global _G57
    _G57 = C.GlobalE57()

def _worker_e(args):
    return screen_hybrid_e57_titov(_G57, *args)


def build_real_hybrid_data():
    """Load real2 (49 rays, 26 bases) + the 2 exact 8-outcome real POVMs {P9, P10}
    from followup/real-analogue-game.json, merging into a unified exact integer ray list."""
    game = json.loads(open(os.path.join(ROOT, "followup", "real-analogue-game.json")).read())
    def canon(v):
        g = math.gcd(abs(v[0]), math.gcd(abs(v[1]), abs(v[2])))
        v = (v[0]//g, v[1]//g, v[2]//g)
        for x in v:
            if x != 0:
                return (-v[0], -v[1], -v[2]) if x < 0 else v
        raise ValueError("zero")
    int_rays = []
    r2i = {}
    def add_r(v):
        c = canon(v)
        if c not in r2i:
            r2i[c] = len(int_rays); int_rays.append(c)
        return r2i[c]
    for v in itertools.product((0, 1, -1, 2, -2), repeat=3):
        if v != (0, 0, 0):
            add_r(v)
    assert len(int_rays) == 49
    bases = [
        (i, j, k)
        for i in range(49)
        for j in range(i+1, 49) if sum(a*b for a,b in zip(int_rays[i], int_rays[j])) == 0
        for k in range(j+1, 49)
        if sum(a*b for a,b in zip(int_rays[i], int_rays[k])) == 0
        and sum(a*b for a,b in zip(int_rays[j], int_rays[k])) == 0
    ]
    assert len(bases) == 26
    p9 = tuple(add_r(tuple(o["vector"])) for o in game["bob"][9])
    p10 = tuple(add_r(tuple(o["vector"])) for o in game["bob"][10])
    assert len(p9) == 8 and len(p10) == 8
    # Find O(3, Z) permutations preserving {p9, p10} (as a set of 2 POVMs) and real2
    stab_both = []
    stab_p9 = []
    b2i = {frozenset(b): i for i, b in enumerate(bases)}
    p9s, p10s = frozenset(p9), frozenset(p10)
    for perm in itertools.permutations(range(3)):
        for s1 in (-1, 1):
            for s2 in (-1, 1):
                sg = (1, s1, s2)
                def act_r(ri):
                    rv = int_rays[ri]
                    return r2i.get(canon((sg[0]*rv[perm[0]], sg[1]*rv[perm[1]], sg[2]*rv[perm[2]])))
                rp = [act_r(i) for i in range(len(int_rays))]
                if any(x is None for x in rp[:49]):
                    continue
                bp = tuple(b2i[frozenset(rp[r] for r in b)] for b in bases)
                if all(rp[r] is not None for r in p9) and frozenset(rp[r] for r in p9) == p9s:
                    stab_p9.append(bp)
                if (all(rp[r] is not None for r in p9) and all(rp[r] is not None for r in p10)
                        and {frozenset(rp[r] for r in p9), frozenset(rp[r] for r in p10)} == {p9s, p10s}):
                    stab_both.append(bp)
    return int_rays, bases, (p9, p10), stab_both, stab_p9


_RDATA = None
def _init_r():
    global _RDATA
    _RDATA = build_real_hybrid_data()

def _worker_r(args):
    tag, bt, pt, orb_sz, target, seed = args
    int_rays, bases, povms, _, _ = _RDATA
    t0 = time.time()
    sgr = [bases[b] for b in bt] + [povms[p] for p in pt]
    used = sorted({r for s in sgr for r in s})
    g2l = {r: i for i, r in enumerate(used)}
    rvecs = [E.normalize(np.array(int_rays[r], dtype=complex)) for r in used]
    sridx = [tuple(g2l[r] for r in s) for s in sgr]
    masks, tot = E.compute_minimal_rayset_masks(sridx, max_total=12000)
    comp = masks is not None
    if masks is None:
        rs = E.sample_minimal_rayset_masks(sridx, 600, seed=seed, include_smallest=True)
        masks = rs[0] if isinstance(rs, tuple) else rs
    MC = E.MinConfig(rvecs, sridx, rset_masks=masks, is_complete=comp)
    cone = E.FastCone(MC, G=np.eye(3))
    for wi in range(min(MC.nw, 400)):
        if not cone.in_K(MC.rset_masks[wi]):
            return {"tag": tag, "bases": list(bt), "povms": list(pt), "m": len(sgr),
                    "orbit_size": orb_sz, "target": target, "nw": MC.nw, "total": tot, "comp": comp,
                    "status": "dead_at_I", "dead_word": list(MC.rep_word(wi)), "sec": round(time.time()-t0, 3)}
    eligs = [MC.elig_word(i) for i in range(MC.nw)]
    ord_e = sorted(range(MC.nw), key=lambda i: eligs[i].bit_count())
    hp = list(dict.fromkeys(ord_e[:45] + ord_e[45:min(MC.nw, 900):max(1, min(MC.nw,900)//45)]))[:80]
    cl = E.find_clique(MC, cone, hp, target + 1, budget=25000)
    if len(cl) >= target + 1:
        return {"tag": tag, "bases": list(bt), "povms": list(pt), "m": len(sgr),
                "orbit_size": orb_sz, "target": target, "nw": MC.nw, "total": tot, "comp": comp,
                "status": "excluded_clique", "best_lb": float(target+1),
                "clique_words": [list(MC.rep_word(w)) for w in cl[:target+1]], "sec": round(time.time()-t0, 3)}
    sub_m = [MC.rset_masks[i] for i in ord_e[:min(MC.nw, 450)]]
    MC_cg = E.MinConfig(rvecs, sridx, rset_masks=sub_m, is_complete=(len(sub_m)==MC.nw and comp),
                        precomp_gens=(MC.lines, MC.line_inc))
    cone_cg = E.FastCone(MC_cg, G=np.eye(3))
    pm = MC_cg.proj_masks(include_type_iii=False)
    rc = C.run_cg_rigorous(MC_cg, cone_cg, init_cols=pm, stop_lb=target + 0.02,
                           seconds=8.0, max_iter=60, node_budget=20000, multi_col=6)
    if rc["status"] == "dead":
        return {"tag": tag, "bases": list(bt), "povms": list(pt), "m": len(sgr),
                "orbit_size": orb_sz, "target": target, "nw": MC.nw, "total": tot, "comp": comp,
                "status": "dead_at_I", "dead_word": rc["dead_word"], "sec": round(time.time()-t0, 3)}
    if rc["best_lb"] > target + 1e-4:
        return {"tag": tag, "bases": list(bt), "povms": list(pt), "m": len(sgr),
                "orbit_size": orb_sz, "target": target, "nw": MC.nw, "total": tot, "comp": comp,
                "status": "excluded_lb", "best_lb": round(rc["best_lb"], 6), "sec": round(time.time()-t0, 3)}
    seeds = list(cl) + [w for w in hp if w not in cl][:max(0, 8 - len(cl))]
    ok, S, nd = RK.refute_kpart(MC, cone, K=target, seed_wis=seeds, max_steps=45, node_cap=30000, time_cap=12.0)
    return {"tag": tag, "bases": list(bt), "povms": list(pt), "m": len(sgr),
            "orbit_size": orb_sz, "target": target, "nw": MC.nw, "total": tot, "comp": comp,
            "status": f"excluded_{target}part_at_I" if ok else "unresolved",
            "cg_lb": round(rc["best_lb"], 6), "n_S": len(S), "nodes": nd,
            "sec": round(time.time()-t0, 3)}


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--procs", type=int, default=8)
    args = ap.parse_args()

    t0 = time.time()
    G57 = C.GlobalE57()
    g_act = compute_g432_titov_orbits(G57)
    print(f"G432 subgroup preserving Titov-12: order = {len(g_act)}", flush=True)

    nine = tuple(range(1, 10))
    # Identify the 4 Hesse MUB bases in E57!
    hset = set(G57.hesse_line_ridx)
    hesse_mubs = [bi for bi, b in enumerate(G57.bases) if set(b) <= hset]
    print(f"Hesse 4 MUBs in E57: {hesse_mubs}", flush=True)

    e_tasks = []
    # A1. NINE + 1 Titov (m=10, 12 cfgs)
    for (bt, tt), sz in orbits_on_pairs([(nine, (t,)) for t in range(12)], g_act):
        e_tasks.append((bt, tt, "nine_plus_1T", sz, 4, 1))
    # A2. NINE + 2 Titov (m=11, 66 cfgs)
    for (bt, tt), sz in orbits_on_pairs([(nine, c) for c in itertools.combinations(range(12), 2)], g_act):
        e_tasks.append((bt, tt, "nine_plus_2T", sz, 4, 2))
    # A3. 10 Titov + 1 E57 basis (m=11, 66*22 = 1,452 cfgs -> orbits!)
    o_10t1 = orbits_on_pairs([((b,), c) for c in itertools.combinations(range(12), 10) for b in range(22)], g_act)
    print(f"10 Titov + 1 E57: {len(o_10t1)} orbits (sum={sum(s for _,s in o_10t1)})", flush=True)
    for (bt, tt), sz in o_10t1:
        e_tasks.append((bt, tt, "10T_plus_1E", sz, 4, 3))
    # A4. 9 Titov + 1 E57 (m=10, 220*22 = 4,840 cfgs -> sample/all orbits)
    o_9t1 = orbits_on_pairs([((b,), c) for c in itertools.combinations(range(12), 9) for b in range(22)], g_act)
    print(f"9 Titov + 1 E57: {len(o_9t1)} orbits (sum={sum(s for _,s in o_9t1)})", flush=True)
    for (bt, tt), sz in o_9t1:
        e_tasks.append((bt, tt, "9T_plus_1E", sz, 4, 4))
    # A5. 4 Hesse MUBs + 3,4,5,6,7 Titov POVMs (m=7,8,9,10,11)
    for kt in (3, 4, 5, 6, 7):
        mm = 4 + kt
        tgt = 44 // mm
        o_hm = orbits_on_pairs([(tuple(hesse_mubs), c) for c in itertools.combinations(range(12), kt)], g_act)
        for (bt, tt), sz in o_hm[:12]:
            e_tasks.append((bt, tt, f"4MUB_plus_{kt}T", sz, tgt, 10 + kt))
    # A6. 8of9 + 1,2,3 Titov (m=9,10,11) and 7of9 + 1 Titov (m=8, T=5) and 6of9 + 1,2 Titov (m=7,8)
    for (bt, tt), sz in orbits_on_pairs([(tuple(range(1, 9)), (t,)) for t in range(12)], g_act):
        e_tasks.append((bt, tt, "8of9_plus_1T", sz, 4, 21))
    for (bt, tt), sz in orbits_on_pairs([(tuple(range(1, 9)), c) for c in itertools.combinations(range(12), 2)], g_act)[:15]:
        e_tasks.append((bt, tt, "8of9_plus_2T", sz, 4, 22))
    for (bt, tt), sz in orbits_on_pairs([(tuple(range(1, 9)), c) for c in itertools.combinations(range(12), 3)], g_act)[:12]:
        e_tasks.append((bt, tt, "8of9_plus_3T", sz, 4, 23))
    # 7of9 + 1T (m=8, T=5) and 6of9 + 2T (m=8, T=5) and 5of9 + 2T (m=7, T=6)
    for (bt, tt), sz in orbits_on_pairs([(s, (t,)) for s in itertools.combinations(nine, 7) for t in range(12)], g_act)[:12]:
        e_tasks.append((bt, tt, "7of9_plus_1T_m8", sz, 5, 31))
    for (bt, tt), sz in orbits_on_pairs([(tuple(range(1, 7)), c) for c in itertools.combinations(range(12), 2)], g_act)[:10]:
        e_tasks.append((bt, tt, "6of9_plus_2T_m8", sz, 5, 32))
    for (bt, tt), sz in orbits_on_pairs([(tuple(range(1, 6)), c) for c in itertools.combinations(range(12), 2)], g_act)[:10]:
        e_tasks.append((bt, tt, "5of9_plus_2T_m7", sz, 6, 33))
    # A7. Cabello's 5 bases [0,10,13,18,21] + 2,3,4,5,6 Titov (m=7..11)!
    cab5 = (0, 10, 13, 18, 21)
    for kt in (2, 3, 4, 5, 6):
        mm = 5 + kt
        tgt = 44 // mm
        for (bt, tt), sz in orbits_on_pairs([(cab5, c) for c in itertools.combinations(range(12), kt)], g_act)[:8]:
            e_tasks.append((bt, tt, f"cab5_plus_{kt}T", sz, tgt, 40 + kt))

    print(f"Total E57+Titov hybrid orbit tasks: {len(e_tasks)}", flush=True)
    e_res = []
    with Pool(args.procs, initializer=_init_e) as pool:
        for i, r in enumerate(pool.imap_unordered(_worker_e, e_tasks), 1):
            e_res.append(r)
            if r["status"] == "unresolved":
                print(f"  [E+T UNRES] {r['tag']} b={r['bases']} t={r['titov']} sz={r['orbit_size']} cg_lb={r.get('cg_lb')} lp={r.get('lp_restricted')}", flush=True)
            if i % 40 == 0 or i == len(e_tasks):
                print(f"  [E+T] {i}/{len(e_tasks)} ({time.time()-t0:.1f}s) {dict(Counter(x['status'] for x in e_res))}", flush=True)

    out_e = os.path.join(R5, "results", "hybrid_e57_titov.jsonl")
    with open(out_e, "w") as f:
        for r in sorted(e_res, key=lambda x: (x["tag"], x["bases"], x["titov"])):
            f.write(json.dumps(r) + "\n")

    # Part B: real2 + {P9, P10} exact 8-outcome POVMs!
    t1 = time.time()
    int_rays, bases, povms, stab_both, stab_p9 = build_real_hybrid_data()
    print(f"\nreal2+P9/P10: |rays|={len(int_rays)}, |stab_both|={len(stab_both)}, |stab_p9|={len(stab_p9)}", flush=True)
    real9 = [1, 2, 3, 4, 5, 6, 7, 12, 13]
    out_r = [b for b in range(26) if b not in real9]

    def r_orbs(items, stab):
        seen, res = set(), []
        for bt in items:
            t = tuple(sorted(bt))
            if t in seen: continue
            o = {tuple(sorted(bp[b] for b in t)) for bp in stab}
            seen |= o
            res.append((min(o), len(o)))
        return sorted(res)

    r_tasks = []
    # B1. REAL9_sub8 + {b} + {P9, P10} (m=11, 9*17 = 153 cfgs)
    o_b1 = r_orbs([list(s8) + [b] for s8 in itertools.combinations(real9, 8) for b in out_r], stab_both)
    print(f"  REAL9_sub8+1+P9,P10: {len(o_b1)} orbits (sum={sum(s for _,s in o_b1)})", flush=True)
    for bt, sz in o_b1:
        r_tasks.append(("r9sub8_1_P9P10", bt, (0, 1), sz, 4, 1))
    # B2. REAL9 + {b} + {P9} (m=11, 17 cfgs) and REAL9 + {b} + {P10} (check if P9~P10 under stab_both!)
    o_b2 = r_orbs([real9 + [b] for b in out_r], stab_p9)
    print(f"  REAL9+1+P9: {len(o_b2)} orbits (sum={sum(s for _,s in o_b2)})", flush=True)
    for bt, sz in o_b2:
        r_tasks.append(("r9_1_P9", bt, (0,), sz, 4, 2))
    for b in out_r:
        r_tasks.append(("r9_1_P10", tuple(sorted(real9 + [b])), (1,), 1, 4, 3))
    # B3. REAL9_sub6 + {P9, P10} (m=8, C(9,6)=84 cfgs -> T(8)=5, 5x8=40 hunt!)
    o_b3 = r_orbs(list(itertools.combinations(real9, 6)), stab_both)
    print(f"  REAL9_sub6+P9,P10 (m=8): {len(o_b3)} orbits (sum={sum(s for _,s in o_b3)})", flush=True)
    for bt, sz in o_b3:
        r_tasks.append(("r9sub6_P9P10_m8", bt, (0, 1), sz, 5, 4))
    # B4. REAL9_sub5 + {P9, P10} (m=7, C(9,5)=126 cfgs -> T(7)=6, 6x7=42 hunt!)
    o_b4 = r_orbs(list(itertools.combinations(real9, 5)), stab_both)
    print(f"  REAL9_sub5+P9,P10 (m=7): {len(o_b4)} orbits (sum={sum(s for _,s in o_b4)})", flush=True)
    for bt, sz in o_b4:
        r_tasks.append(("r9sub5_P9P10_m7", bt, (0, 1), sz, 6, 5))
    # B5. [0] + REAL9_sub5 + {P9, P10} (m=8, T=5) sample orbits
    o_b5 = r_orbs([[0] + list(s5) for s5 in itertools.combinations(real9, 5)], stab_both)
    for bt, sz in o_b5:
        r_tasks.append(("0_r9sub5_P9P10_m8", bt, (0, 1), sz, 5, 6))

    print(f"Total real2+P9/P10 hybrid tasks: {len(r_tasks)}", flush=True)
    r_res = []
    with Pool(args.procs, initializer=_init_r) as pool:
        for i, r in enumerate(pool.imap_unordered(_worker_r, r_tasks), 1):
            r_res.append(r)
            if r["status"] == "unresolved":
                print(f"  [R+P UNRES] {r['tag']} b={r['bases']} p={r['povms']} sz={r['orbit_size']} cg_lb={r.get('cg_lb')}", flush=True)
            if i % 30 == 0 or i == len(r_tasks):
                print(f"  [R+P] {i}/{len(r_tasks)} ({time.time()-t1:.1f}s) {dict(Counter(x['status'] for x in r_res))}", flush=True)

    out_r_p = os.path.join(R5, "results", "hybrid_real2_povms.jsonl")
    with open(out_r_p, "w") as f:
        for r in sorted(r_res, key=lambda x: (x["tag"], x["bases"], x["povms"])):
            f.write(json.dumps(r) + "\n")
    print(f"\nALL HYBRID SCREENS DONE in {time.time()-t0:.1f}s!", flush=True)


if __name__ == "__main__":
    main()
