#!/usr/bin/env python3
"""Second-pass resolver for the unresolved E57 m=8 orbits in results/e57_m8.jsonl.
Uses:
  1. Expanded dead-word check at G = I/3.
  2. For huge-LP (pure/near-pure Fourier) orbits: tiny 30-50 word subset CG + 6-clique
     search (avoids huge dual support bottleneck!).
  3. For moderate/low-LP orbits: clique search on 80 words, then full (or 2000-word)
     CG with stop_lb = 5.02, multi-seed dual restriction if pricing stalls, and
     complementary slackness + split extension if complete LP <= 5.
"""
import argparse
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
sys.path.insert(0, HERE)
import engine as E  # noqa: E402
import run_e57 as R57  # noqa: E402
from cover import maximal_masks  # noqa: E402


def resolve_one(args):
    rec, target, max_sec = args
    idx = tuple(rec["idx"])
    orb_sz = rec["orbit_size"]
    lp_prev = rec.get("lp_restricted") or 999.0
    t0 = time.time()

    used = sorted({r for b in idx for r in R57._BASES[b]})
    rmap = {r: i for i, r in enumerate(used)}
    rvecs = [R57._RAYS[r] for r in used]
    sridx = [tuple(rmap[r] for r in R57._BASES[b]) for b in idx]
    gens = R57.config_gens_from_global(used)

    # Full minimal ray sets (for m=8, total <= 3^8 = 6561 always!)
    all_masks, total = E.compute_minimal_rayset_masks(sridx, max_total=10000)
    assert all_masks is not None

    # 1. Quick dead check on 300 smallest + 150 random
    rng = random.Random(hash(idx) & 0xFFFFFFFF)
    order_small = sorted(range(total), key=lambda i: all_masks[i].bit_count())
    check_list = order_small[:min(300, total)]
    if total > 300:
        check_list += rng.sample(order_small[300:], min(200, total - 300))
    MC_tmp = E.MinConfig(rvecs, sridx, rset_masks=[all_masks[i] for i in check_list],
                         is_complete=(len(check_list) == total), precomp_gens=gens)
    c_tmp = E.FastCone(MC_tmp, G=np.eye(3))
    for wi in range(MC_tmp.nw):
        if not c_tmp.in_K(MC_tmp.rset_masks[wi]):
            return {
                "idx": list(idx), "m": len(idx), "orbit_size": orb_sz, "target": target,
                "total_min_raysets": total, "nr": len(used), "nl": MC_tmp.nl,
                "status": "dead_at_I", "method": "expanded_dead",
                "dead_word": list(MC_tmp.rep_word(wi)), "sec": round(time.time() - t0, 2),
            }

    # 2. Fast tiny-subset CG (for huge-LP pure-Fourier or sparse-proj configs!)
    if lp_prev >= 10.0:
        for n_tiny in (25, 45, 75):
            if n_tiny > total:
                break
            samp = rng.sample(all_masks, n_tiny)
            MC_t = E.MinConfig(rvecs, sridx, rset_masks=samp, is_complete=(n_tiny == total), precomp_gens=gens)
            ct = E.FastCone(MC_t, G=np.eye(3))
            # First test uniform clique of size target+1!
            cl = E.find_clique(MC_t, ct, list(range(min(n_tiny, 50))), target + 1, budget=50000)
            if len(cl) >= target + 1:
                return {
                    "idx": list(idx), "m": len(idx), "orbit_size": orb_sz, "target": target,
                    "total_min_raysets": total, "nr": len(used), "nl": MC_t.nl,
                    "status": "excluded_clique", "method": f"clique_n{n_tiny}",
                    "clique_size": len(cl), "best_lb": float(len(cl)),
                    "clique_words": [list(MC_t.rep_word(w)) for w in cl],
                    "sec": round(time.time() - t0, 2),
                }
            pm_t = MC_t.proj_masks(include_type_iii=False)
            rt = E.run_cg(MC_t, ct, init_cols=pm_t, stop_lb=target + 0.05,
                          seconds=6.0, max_iter=60, node_budget=20000, multi_col=6)
            if rt["status"] == "dead":
                return {
                    "idx": list(idx), "m": len(idx), "orbit_size": orb_sz, "target": target,
                    "total_min_raysets": total, "nr": len(used), "nl": MC_t.nl,
                    "status": "dead_at_I", "method": f"tiny_cg_n{n_tiny}",
                    "dead_word": rt["dead_word"], "sec": round(time.time() - t0, 2),
                }
            if rt["best_lb"] > target + 0.01:
                return {
                    "idx": list(idx), "m": len(idx), "orbit_size": orb_sz, "target": target,
                    "total_min_raysets": total, "nr": len(used), "nl": MC_t.nl,
                    "status": "excluded_lb", "method": f"tiny_cg_n{n_tiny}",
                    "nw_tested": n_tiny, "subset": True,
                    "best_lb": round(rt["best_lb"], 6),
                    "lp_restricted": round(rt["lp_restricted"], 6),
                    "iters": rt["iters"], "nsolve": rt["nsolve"],
                    "sec": round(time.time() - t0, 2),
                }

    # 3. Full MinConfig LP + dual-support pricing & clique search!
    # Wait: if total <= 6561, build FULL MinConfig (only type i/ii/iv proj seeds first)
    # and run CG with dual-support truncation safeguard!
    MC_full = E.MinConfig(rvecs, sridx, rset_masks=all_masks, is_complete=True, precomp_gens=gens)
    cf = E.FastCone(MC_full, G=np.eye(3))
    pm_f = MC_full.proj_masks(include_type_iii=(MC_full.nl <= 120))
    # First get LP dual on ALL minimal ray sets from projective seeds!
    cols = maximal_masks([1 << i for i in range(MC_full.nw)] + pm_f)
    val0, mu0 = E.lp_dual_highs(cols, MC_full.nw, ipm=False)
    supp0 = [int(i) for i in np.argsort(-mu0) if mu0[i] > 1e-9]
    # Check dead in supp0
    for wi in supp0:
        if not cf.in_K(MC_full.rset_masks[wi]):
            return {
                "idx": list(idx), "m": len(idx), "orbit_size": orb_sz, "target": target,
                "total_min_raysets": total, "nr": len(used), "nl": MC_full.nl,
                "status": "dead_at_I", "method": "full_lp_supp",
                "dead_word": list(MC_full.rep_word(wi)), "sec": round(time.time() - t0, 2),
            }
    # Quick clique search inside supp0[:70]
    if len(supp0) >= target + 1:
        cl = E.find_clique(MC_full, cf, supp0[:70], target + 1, budget=80000)
        if len(cl) >= target + 1:
            return {
                "idx": list(idx), "m": len(idx), "orbit_size": orb_sz, "target": target,
                "total_min_raysets": total, "nr": len(used), "nl": MC_full.nl,
                "status": "excluded_clique", "method": "supp0_clique",
                "clique_size": len(cl), "best_lb": float(len(cl)),
                "clique_words": [list(MC_full.rep_word(w)) for w in cl],
                "sec": round(time.time() - t0, 2),
            }

    # Run CG on a focused sub-config of up to 1500 words (containing ALL of supp0 + smallest + random!)
    if total <= 2500:
        MC_use = MC_full
        c_use = cf
        pm_use = pm_f
        is_sub = False
    else:
        pick = list(supp0[:400])
        pset = set(pick)
        for wi in order_small[:600]:
            if wi not in pset:
                pset.add(wi); pick.append(wi)
        rem = [i for i in range(total) if i not in pset]
        for wi in rng.sample(rem, min(500, len(rem))):
            pick.append(wi)
        MC_use = E.MinConfig(rvecs, sridx, rset_masks=[all_masks[i] for i in pick],
                             is_complete=False, precomp_gens=gens)
        c_use = E.FastCone(MC_use, G=np.eye(3))
        pm_use = MC_use.proj_masks(include_type_iii=False)
        is_sub = True

    rem_sec = max(8.0, max_sec - (time.time() - t0))
    rf = E.run_cg(MC_use, c_use, init_cols=pm_use, stop_lb=target + 0.02,
                  seconds=rem_sec, max_iter=150, node_budget=40000, multi_col=6)
    if rf["status"] == "dead":
        return {
            "idx": list(idx), "m": len(idx), "orbit_size": orb_sz, "target": target,
            "total_min_raysets": total, "nr": len(used), "nl": MC_use.nl,
            "status": "dead_at_I", "method": "focused_cg",
            "dead_word": rf["dead_word"], "sec": round(time.time() - t0, 2),
        }
    best_lb = max(rec.get("best_lb") or 0.0, rf["best_lb"])
    if best_lb > target + 1e-4:
        return {
            "idx": list(idx), "m": len(idx), "orbit_size": orb_sz, "target": target,
            "total_min_raysets": total, "nr": len(used), "nl": MC_use.nl,
            "status": "excluded_lb", "method": "focused_cg",
            "nw_tested": MC_use.nw, "subset": is_sub,
            "best_lb": round(best_lb, 6),
            "lp_restricted": round(rf["lp_restricted"], 6),
            "full_proj_lp0": round(val0, 6),
            "complete": rf["complete"], "iters": rf["iters"], "nsolve": rf["nsolve"],
            "sec": round(time.time() - t0, 2),
        }

    # Try clique search on final dual support!
    if rf.get("last_mu") is not None:
        sf = [int(i) for i in np.argsort(-rf["last_mu"]) if rf["last_mu"][i] > 1e-9]
        if len(sf) >= target + 1:
            cl2 = E.find_clique(MC_use, c_use, sf[:80], target + 1, budget=80000)
            if len(cl2) >= target + 1:
                return {
                    "idx": list(idx), "m": len(idx), "orbit_size": orb_sz, "target": target,
                    "total_min_raysets": total, "nr": len(used), "nl": MC_use.nl,
                    "status": "excluded_clique", "method": "final_supp_clique",
                    "clique_size": len(cl2), "best_lb": float(len(cl2)),
                    "clique_words": [list(MC_use.rep_word(w)) for w in cl2],
                    "sec": round(time.time() - t0, 2),
                }

    out = {
        "idx": list(idx), "m": len(idx), "orbit_size": orb_sz, "target": target,
        "total_min_raysets": total, "nr": len(used), "nl": MC_use.nl,
        "status": "unresolved", "method": "focused_cg",
        "nw_tested": MC_use.nw, "subset": is_sub,
        "best_lb": round(best_lb, 6),
        "lp_restricted": round(rf["lp_restricted"], 6) if rf["lp_restricted"] is not None else None,
        "full_proj_lp0": round(val0, 6),
        "complete": rf["complete"], "iters": rf["iters"], "nsolve": rf["nsolve"],
        "sec": round(time.time() - t0, 2),
    }
    if rf["complete"] and best_lb <= target + 1e-4 and abs(best_lb - target) < 1e-4:
        supp, tight, top, parts = E.tight_sets_and_splits(MC_use, c_use, rf["last_mu"], target)
        out.update({"cs_supp": len(supp), "cs_tight": len(tight), "cs_top": round(top, 6), "cs_splits": len(parts)})
        if len(parts) == 0:
            out["status"] = "excluded_integrality"
    return out


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--infile", default=os.path.join(HERE, "results", "e57_m8.jsonl"))
    ap.add_argument("--outfile", default=os.path.join(HERE, "results", "e57_m8_pass2.jsonl"))
    ap.add_argument("--target", type=int, default=5)
    ap.add_argument("--procs", type=int, default=5)
    ap.add_argument("--max-sec", type=float, default=35.0)
    args = ap.parse_args()

    all_recs = [json.loads(l) for l in open(args.infile)]
    unres = [r for r in all_recs if r["status"] == "unresolved"]
    # Sort lowest lp_restricted first so true tight cases show up right away!
    unres.sort(key=lambda r: (r.get("lp_restricted") or 999.0))
    print(f"Resolving {len(unres)} unresolved orbits (target={args.target}, procs={args.procs}, max_sec={args.max_sec})...", flush=True)
    jobs = [(r, args.target, args.max_sec) for r in unres]
    t0 = time.time()
    hist = Counter()
    with open(args.outfile, "w") as out, Pool(args.procs, initializer=R57.init_worker) as pool:
        for i, r in enumerate(pool.imap_unordered(resolve_one, jobs), 1):
            hist[r["status"]] += 1
            out.write(json.dumps(r) + "\n")
            out.flush()
            if i % 15 == 0 or i == len(jobs) or r["status"] == "unresolved" or (r.get("lp_restricted") or 99) < 5.5:
                print(f"  [{i}/{len(jobs)}] ({time.time()-t0:.1f}s) {dict(hist)}  idx={r['idx']} st={r['status']} lb={r.get('best_lb')} lp={r.get('lp_restricted')} lp0={r.get('full_proj_lp0')} ({r.get('method')})", flush=True)
    print(f"=== PASS2 DONE in {time.time()-t0:.1f}s: {dict(hist)} ===", flush=True)


if __name__ == "__main__":
    main()
