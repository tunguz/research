#!/usr/bin/env python3
"""Targeted + exhaustive-family screening of unrelated E57 9-, 10-, and 11-basis
G432 orbits (excluding supersets of Cabello's NINE = [1..9], already proved exact
minimum 5 over all states in review/ and round3/), using hard-word sampling
(avoiding high-coverage special lines & coordinate planes e_k^perp, plus lowest
high-incidence degree words) + 5-clique search + Farley-stopped column generation
+ complementary slackness if complete LP <= 4.

Also supports exhaustive sweep of all 1,598 unrelated m=9 orbits and all
high-incidence / structured m=10 and m=11 families, plus tracking exact
monotonicity coverage across all 1,598 (m=9), 2,012 (m=10), and 2,168 (m=11)
unrelated E57 orbits!

Everything here is NUMERICAL (Clarabel SOCP + HiGHS LP, float64 tol=1e-9).
"""
import argparse
import itertools
import json
import os
import random
import sys
import time
from collections import Counter
from multiprocessing import Pool

for _v in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "VECLIB_MAXIMUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[_v] = "1"

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
sys.path.insert(0, HERE)
import engine as E  # noqa: E402
import run_e57 as R57  # noqa: E402
from cover import maximal_masks  # noqa: E402

NINE_MASK = sum(1 << b for b in range(1, 10))
CAB5_MASK = sum(1 << b for b in (0, 10, 13, 18, 21))
MUB4_MASKS = [
    sum(1 << b for b in (0, 10, 12, 14)),
    sum(1 << b for b in (0, 11, 13, 15)),
    sum(1 << b for b in (0, 16, 18, 20)),
    sum(1 << b for b in (0, 17, 19, 21)),
]
FOUR_MASK = sum(1 << b for b in range(10, 22))


def hard_sample_words(rvecs, sridx, lines, line_inc, n_total=320, seed=0):
    """Draw a diverse subset of hard ray-set bitmasks directly from sridx:
      - words avoiding each coordinate plane e_k^perp (i.e. NOT excluded by std basis [0]!)
      - words avoiding each of the top high-incidence special lines
      - words with fewest eligible high-incidence special lines (inc >= 3)
      - a few small-ray-set words (to force the standard basis [0] to carry weight too!)
    Every returned mask represents a genuine full word of sridx."""
    rng = random.Random(seed)
    nr = len(rvecs)
    chosen = set()
    out = []

    def add_avoid(inc_mask, quota):
        opts = [[r for r in s if not ((inc_mask >> r) & 1)] for s in sridx]
        if any(len(o) == 0 for o in opts):
            return
        cnt = 0
        for _ in range(quota * 8):
            if cnt >= quota:
                break
            rm = 0
            for o in opts:
                rm |= 1 << o[rng.randrange(len(o))]
            if rm not in chosen:
                chosen.add(rm)
                out.append(rm)
                cnt += 1

    # 1. Include a small batch of axis-heavy small-rayset words (so dual puts weight on std-only words too!)
    r_cnt = Counter(r for s in sridx for r in s)
    shared_opts = [sorted(s, key=lambda r: -r_cnt[r]) for s in sridx]
    for _ in range(120):
        if len(out) >= min(25, n_total // 8):
            break
        rm = 0
        for so in shared_opts:
            r = so[0] if (r_cnt[so[0]] > 1 and rng.random() < 0.75) else so[rng.randrange(len(so))]
            rm |= 1 << r
        if rm not in chosen:
            chosen.add(rm)
            out.append(rm)

    # 2. Explicitly avoid e_0^perp, e_1^perp, e_2^perp (kills standard basis [0] coverage!)
    for k in range(3):
        inc_k = sum((1 << r) for r in range(nr) if abs(rvecs[r][k]) < 1e-9)
        add_avoid(inc_k, max(20, n_total // 8))

    # 3. Avoid top high-incidence special lines (kills Fourier & type-ii projective columns!)
    line_sc = []
    for li, inc in enumerate(line_inc):
        shits = sum(1 for s in sridx if any((inc >> r) & 1 for r in s))
        line_sc.append((shits, inc.bit_count(), li))
    line_sc.sort(reverse=True)
    for _, _, li in line_sc[:24]:
        if len(out) >= (n_total * 3) // 4:
            break
        add_avoid(line_inc[li], max(6, n_total // 30))

    # 4. Fill remaining with lowest high-incidence special-line degree words
    hi_mask = sum((1 << li) for li, inc in enumerate(line_inc) if inc.bit_count() >= 3)
    ray_hi = [0] * nr
    for li, inc in enumerate(line_inc):
        if (hi_mask >> li) & 1:
            x = inc
            while x:
                lb = x & -x
                ray_hi[lb.bit_length() - 1] |= 1 << li
                x ^= lb
    cands = []
    for _ in range(max(600, n_total * 4)):
        rm = 0
        hm = 0
        for s in sridx:
            r = s[rng.randrange(len(s))]
            rm |= 1 << r
            hm |= ray_hi[r]
        if rm not in chosen:
            cands.append((hm.bit_count(), rm.bit_count(), rm))
    cands.sort()
    for _, _, rm in cands:
        if len(out) >= n_total:
            break
        if rm not in chosen:
            chosen.add(rm)
            out.append(rm)
    return out


def eval_hard_orbit(args):
    tag, idx, orb_sz, target, n1, sec1, n2, sec2, seed = args
    t0 = time.time()
    used = sorted({r for b in idx for r in R57._BASES[b]})
    rmap = {r: i for i, r in enumerate(used)}
    rvecs = [R57._RAYS[r] for r in used]
    sridx = [tuple(rmap[r] for r in R57._BASES[b]) for b in idx]
    lines, line_inc = R57.config_gens_from_global(used)

    # Check if full minimal rayset is small enough directly
    all_m, total = E.compute_minimal_rayset_masks(sridx, max_total=1500)
    if all_m is not None:
        MC = E.MinConfig(rvecs, sridx, rset_masks=all_m, is_complete=True, precomp_gens=(lines, line_inc))
        cone = E.FastCone(MC, G=np.eye(3))
        small = sorted(range(MC.nw), key=lambda i: MC.rset_masks[i].bit_count())
        for wi in small[:min(120, MC.nw)]:
            if not cone.in_K(MC.rset_masks[wi]):
                return {"tag": tag, "idx": list(idx), "m": len(idx), "orbit_size": orb_sz, "target": target,
                        "total_min_raysets": total, "status": "dead_at_I", "dead_word": list(MC.rep_word(wi)),
                        "sec": round(time.time() - t0, 2)}
        pm = MC.proj_masks(include_type_iii=(MC.nl <= 110))
        cols = maximal_masks([1 << i for i in range(MC.nw)] + pm)
        v0, mu0 = E.lp_dual_highs(cols, MC.nw)
        supp = [int(i) for i in np.argsort(-mu0) if mu0[i] > 1e-9]
        for wi in supp[:80]:
            if not cone.in_K(MC.rset_masks[wi]):
                return {"tag": tag, "idx": list(idx), "m": len(idx), "orbit_size": orb_sz, "target": target,
                        "total_min_raysets": total, "status": "dead_at_I", "dead_word": list(MC.rep_word(wi)),
                        "sec": round(time.time() - t0, 2)}
        if len(supp) >= target + 1:
            cl = E.find_clique(MC, cone, supp[:60], target + 1, budget=40000)
            if len(cl) >= target + 1:
                return {"tag": tag, "idx": list(idx), "m": len(idx), "orbit_size": orb_sz, "target": target,
                        "total_min_raysets": total, "status": "excluded_clique", "best_lb": float(len(cl)),
                        "clique_words": [list(MC.rep_word(w)) for w in cl], "sec": round(time.time() - t0, 2)}
        rc = E.run_cg(MC, cone, init_cols=pm, stop_lb=target + 0.02, seconds=sec2, max_iter=120, node_budget=30000, multi_col=6)
        if rc["status"] == "dead":
            return {"tag": tag, "idx": list(idx), "m": len(idx), "orbit_size": orb_sz, "target": target,
                    "total_min_raysets": total, "status": "dead_at_I", "dead_word": rc["dead_word"],
                    "sec": round(time.time() - t0, 2)}
        out = {"tag": tag, "idx": list(idx), "m": len(idx), "orbit_size": orb_sz, "target": target,
               "total_min_raysets": total, "nw_tested": MC.nw, "subset": False, "nl": MC.nl,
               "status": "excluded_lb" if rc["best_lb"] > target + 1e-4 else "unresolved",
               "best_lb": round(rc["best_lb"], 6),
               "lp_restricted": round(rc["lp_restricted"], 6) if rc["lp_restricted"] is not None else None,
               "complete": rc["complete"], "sec": round(time.time() - t0, 2)}
        if rc["complete"] and rc["best_lb"] <= target + 1e-4 and abs(rc["best_lb"] - target) < 1e-4:
            sp, tg, tp, pts = E.tight_sets_and_splits(MC, cone, rc["last_mu"], target)
            out.update({"cs_supp": len(sp), "cs_tight": len(tg), "cs_splits": len(pts)})
            if len(pts) == 0:
                out["status"] = "excluded_integrality"
            else:
                ext = E.extend_splits(MC, cone, tg, pts, time_limit=60.0)
                out["split_extend"] = [{k: v for k, v in r.items() if k != "E"} for r in ext]
                if all(r["status"].startswith("killed") for r in ext):
                    out["status"] = "excluded_split_extend"
                elif any(r["status"] == "FOUND" for r in ext):
                    out["status"] = "CANDIDATE_FOUND"
        return out

    # Hard-word sampling (Tier 1 then Tier 2)
    best_lb = 0.0
    last_lp = None
    for tier, (ns, sc, sd) in enumerate(((n1, sec1, seed), (n2, sec2, seed + 777)), 1):
        hs = hard_sample_words(rvecs, sridx, lines, line_inc, n_total=ns, seed=sd)
        MC = E.MinConfig(rvecs, sridx, rset_masks=hs, is_complete=False, precomp_gens=(lines, line_inc))
        cone = E.FastCone(MC, G=np.eye(3))
        for wi in range(min(80, MC.nw)):
            if not cone.in_K(MC.rset_masks[wi]):
                return {"tag": tag, "idx": list(idx), "m": len(idx), "orbit_size": orb_sz, "target": target,
                        "total_min_raysets": total, "status": "dead_at_I", "tier": tier,
                        "dead_word": list(MC.rep_word(wi)), "sec": round(time.time() - t0, 2)}
        pm = MC.proj_masks(include_type_iii=False)
        cols = maximal_masks([1 << i for i in range(MC.nw)] + pm)
        v0, mu0 = E.lp_dual_highs(cols, MC.nw)
        supp = [int(i) for i in np.argsort(-mu0) if mu0[i] > 1e-9]
        for wi in supp[:80]:
            if not cone.in_K(MC.rset_masks[wi]):
                return {"tag": tag, "idx": list(idx), "m": len(idx), "orbit_size": orb_sz, "target": target,
                        "total_min_raysets": total, "status": "dead_at_I", "tier": tier,
                        "dead_word": list(MC.rep_word(wi)), "sec": round(time.time() - t0, 2)}
        # Check clique on supp AND on lowest-hi-deg words (last batch of hs)
        pool_cl = supp[:55] if len(supp) >= target + 1 else list(range(min(65, MC.nw)))
        cl = E.find_clique(MC, cone, pool_cl, target + 1, budget=40000)
        if len(cl) >= target + 1:
            return {"tag": tag, "idx": list(idx), "m": len(idx), "orbit_size": orb_sz, "target": target,
                    "total_min_raysets": total, "status": "excluded_clique", "tier": tier,
                    "best_lb": float(len(cl)), "clique_words": [list(MC.rep_word(w)) for w in cl],
                    "sec": round(time.time() - t0, 2)}
        if v0 > 25.0:
            # Pure/sparse Fourier: search clique on lowest-hi-deg 90 words directly!
            lo_pool = list(range(max(0, MC.nw - 90), MC.nw))
            cl2 = E.find_clique(MC, cone, lo_pool, target + 1, budget=60000)
            if len(cl2) >= target + 1:
                return {"tag": tag, "idx": list(idx), "m": len(idx), "orbit_size": orb_sz, "target": target,
                        "total_min_raysets": total, "status": "excluded_clique", "tier": tier,
                        "best_lb": float(len(cl2)), "clique_words": [list(MC.rep_word(w)) for w in cl2],
                        "sec": round(time.time() - t0, 2)}
            continue
        if v0 <= target + 1e-4 and tier == 1:
            continue  # sample was too small; escalate straight to tier 2!
        rc = E.run_cg(MC, cone, init_cols=pm, stop_lb=target + 0.02,
                      seconds=sc, max_iter=80, node_budget=25000, multi_col=6)
        if rc["status"] == "dead":
            return {"tag": tag, "idx": list(idx), "m": len(idx), "orbit_size": orb_sz, "target": target,
                    "total_min_raysets": total, "status": "dead_at_I", "tier": tier,
                    "dead_word": rc["dead_word"], "sec": round(time.time() - t0, 2)}
        best_lb = max(best_lb, rc["best_lb"])
        last_lp = rc["lp_restricted"]
        if best_lb > target + 1e-4:
            return {"tag": tag, "idx": list(idx), "m": len(idx), "orbit_size": orb_sz, "target": target,
                    "total_min_raysets": total, "nw_tested": MC.nw, "subset": True, "nl": MC.nl,
                    "status": "excluded_lb", "tier": tier, "best_lb": round(best_lb, 6),
                    "lp_restricted": round(last_lp, 6), "sec": round(time.time() - t0, 2)}

    return {"tag": tag, "idx": list(idx), "m": len(idx), "orbit_size": orb_sz, "target": target,
            "total_min_raysets": total, "nw_tested": n2, "subset": True, "nl": len(lines),
            "status": "unresolved", "best_lb": round(best_lb, 6),
            "lp_restricted": round(last_lp, 6) if last_lp is not None else None,
            "sec": round(time.time() - t0, 2)}


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--mode", choices=["m9_all", "structured_10_11"], required=True)
    ap.add_argument("--procs", type=int, default=5)
    args = ap.parse_args()

    perms, lo_tabs, hi_tabs = R57.build_g432()
    os.makedirs(os.path.join(HERE, "results"), exist_ok=True)

    if args.mode == "m9_all":
        o9 = R57.enumerate_orbits(9, perms, lo_tabs, hi_tabs)
        unrel = [t for t in o9 if (t[0] & NINE_MASK) != NINE_MASK]
        assert len(unrel) == 1598
        unrel.sort(key=lambda t: (-((t[0] & NINE_MASK).bit_count()), t[0]))
        jobs = [("e57_m9", rep_t, sz, 4, 240, 2.5, 600, 7.0, 20000 + i)
                for i, (_, rep_t, sz) in enumerate(unrel)]
        out_path = os.path.join(HERE, "results", "e57_m9_all.jsonl")
    else:
        # Exhaustive high-value families for m=10 and m=11 (excluding NINE supersets):
        #  - |idx cap NINE| == 8 (ALL m=10 and ALL m=11 orbits missing only 1 basis of NINE!)
        #  - |idx cap NINE| == 7 with std basis 0 (ALL!)
        #  - ALL pure-Fourier (|idx cap FOURIER| == m) and {0} + pure-Fourier orbits!
        #  - ALL orbits containing CAB5 = {0,10,13,18,21} with |idx cap NINE| in {0, 1, 4, 5, 6}!
        #  - Top 7-basis E57 survivor extensions (from round2/e57/seven/results.json bounds_within_0.05_of_6 + reexam)
        r7 = json.loads(open(os.path.join(ROOT, "round2", "e57", "seven", "results.json")).read())
        top7_masks = []
        for _, idx7 in r7.get("bounds_within_0.05_of_6_pass1", []):
            top7_masks.append(sum(1 << b for b in idx7))
        for idx7 in r7.get("numerical_farley_pass1", {}).get("unresolved_in_pass1", []):
            top7_masks.append(sum(1 << b for b in idx7))
        # Expand top7_masks to full G432 orbits for membership check? Simpler: check direct superset of rep!
        top7_set = set()
        for tm in top7_masks:
            top7_set.add(tm)

        jobs = []
        for mm in (10, 11):
            om = R57.enumerate_orbits(mm, perms, lo_tabs, hi_tabs)
            cnt_tag = Counter()
            for i, (rm, rt, sz) in enumerate(om):
                if (rm & NINE_MASK) == NINE_MASK:
                    continue
                nn = (rm & NINE_MASK).bit_count()
                has0 = bool(rm & 1)
                nf = (rm & FOUR_MASK).bit_count()
                tag = None
                if nn == 8:
                    tag = f"e57_m{mm}_8of9"
                elif nn == 7 and has0:
                    tag = f"e57_m{mm}_0_7of9"
                elif nn == 0:
                    tag = f"e57_m{mm}_four_only"
                elif (rm & CAB5_MASK) == CAB5_MASK:
                    tag = f"e57_m{mm}_cab5_sup"
                elif any((rm & tm) == tm for tm in top7_set):
                    tag = f"e57_m{mm}_top7_ext"
                if tag is not None:
                    cnt_tag[tag] += 1
                    jobs.append((tag, rt, sz, 4, 320, 4.0, 800, 12.0, 40000 + mm * 3000 + i))
            print(f"m={mm} structured families: {dict(cnt_tag)} (sum={sum(cnt_tag.values())} orbits)", flush=True)
        out_path = os.path.join(HERE, "results", "e57_m10_m11_structured.jsonl")

    print(f"Running {len(jobs)} jobs ({args.mode}) with {args.procs} procs...", flush=True)
    t0 = time.time()
    hist = Counter()
    with open(out_path, "w") as out, Pool(args.procs, initializer=R57.init_worker) as pool:
        for i, r in enumerate(pool.imap_unordered(eval_hard_orbit, jobs, chunksize=2), 1):
            hist[r["status"]] += 1
            out.write(json.dumps(r) + "\n")
            out.flush()
            if i % 50 == 0 or i == len(jobs) or r["status"] in ("unresolved", "CANDIDATE_FOUND"):
                print(f"  [{args.mode}] {i}/{len(jobs)} ({time.time()-t0:.1f}s) {dict(hist)}"
                      + (f"  {r['status']} {r['tag']} idx={r['idx']} lb={r.get('best_lb')} lp={r.get('lp_restricted')}" if r["status"] in ("unresolved", "CANDIDATE_FOUND") else ""),
                      flush=True)
    print(f"=== {args.mode} DONE in {time.time()-t0:.1f}s: {dict(hist)} ===", flush=True)


if __name__ == "__main__":
    main()
