#!/usr/bin/env python3
"""EXHAUSTIVE G432 orbit sweep of ALL 2,168 unrelated 11-basis E57 configurations
(705,354 configs; the other 4 orbits = 78 configs extend Cabello's NINE and were
proved exact minimum 5 over all states in round3/) at G = I/3 against T(11) = 4,
using fast dead check + 5-clique + direct adversarial disjoint 4-partition refutation!

By exact monotonicity (B_m subseteq B_11 => min_cover(B_m, I/3) >= min_cover(B_11, I/3)),
closing all 2,168 unrelated m=11 orbits immediately implies that ALL 2,012 unrelated
m=10 orbits (646,633 configs) AND ALL 1,598 unrelated m=9 orbits (497,419 configs)
also require >= 5 arbitrary opposing POVMs at G = I/3!

Reuses already-verified m=11 exclusions from results/e57_m9to11_kpart.jsonl and
results/e57_m10_m11_structured.jsonl. Any pass-1 unresolved orbits get a heavier
pass-2 automatically (larger pool + higher node/time budget).

Everything here is NUMERICAL (Clarabel SOCP + HiGHS LP, float64 tol=1e-9).
"""
import argparse
import itertools
import json
import os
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
import run_e57_kpart as RK  # noqa: E402
from cover import maximal_masks  # noqa: E402

NINE_MASK = sum(1 << b for b in range(1, 10))


def eval_fast_pass1(args):
    idx, orb_sz, seed = args
    t0 = time.time()
    used = sorted({r for b in idx for r in R57._BASES[b]})
    rmap = {r: i for i, r in enumerate(used)}
    rvecs = [R57._RAYS[r] for r in used]
    sridx = [tuple(rmap[r] for r in R57._BASES[b]) for b in idx]
    lines, line_inc = R57.config_gens_from_global(used)

    pool = RK.build_hard_pool(rvecs, sridx, lines, line_inc, n_pool=320, seed=seed)
    MC = E.MinConfig(rvecs, sridx, rset_masks=pool, is_complete=False, precomp_gens=(lines, line_inc))
    cone = E.FastCone(MC, G=np.eye(3))

    # 1. Quick dead check
    for wi in range(min(40, MC.nw)):
        if not cone.in_K(MC.rset_masks[wi]):
            return {"idx": list(idx), "m": 11, "orbit_size": orb_sz, "target": 4,
                    "status": "dead_at_I", "dead_word": list(MC.rep_word(wi)), "sec": round(time.time() - t0, 3)}

    # 2. Fast 5-clique check on top 45 words
    cl = E.find_clique(MC, cone, list(range(min(45, MC.nw))), 5, budget=15000)
    if len(cl) >= 5:
        return {"idx": list(idx), "m": 11, "orbit_size": orb_sz, "target": 4,
                "status": "excluded_clique", "best_lb": 5.0,
                "clique_words": [list(MC.rep_word(w)) for w in cl], "sec": round(time.time() - t0, 3)}

    # 3. Direct adversarial 4-partition refutation (fast single pass!)
    seed_wis = list(cl)
    for wi in range(MC.nw):
        if len(seed_wis) >= 7:
            break
        if wi not in seed_wis:
            seed_wis.append(wi)
    ok, S, nd = RK.refute_kpart(MC, cone, K=4, seed_wis=seed_wis, max_steps=34,
                                node_cap=10000, time_cap=4.0)
    if ok:
        return {"idx": list(idx), "m": 11, "orbit_size": orb_sz, "target": 4,
                "status": "excluded_4part_at_I", "n_S": len(S), "nodes": nd,
                "S_words": [list(MC.rep_word(w)) for w in S], "sec": round(time.time() - t0, 3)}

    return {"idx": list(idx), "m": 11, "orbit_size": orb_sz, "target": 4,
            "status": "unresolved", "max_clique": len(cl), "sec": round(time.time() - t0, 3)}


def eval_heavy_pass2(args):
    idx, orb_sz, seed = args
    t0 = time.time()
    used = sorted({r for b in idx for r in R57._BASES[b]})
    rmap = {r: i for i, r in enumerate(used)}
    rvecs = [R57._RAYS[r] for r in used]
    sridx = [tuple(rmap[r] for r in R57._BASES[b]) for b in idx]
    lines, line_inc = R57.config_gens_from_global(used)

    for attempt, (npool, ncap, tcap, sd) in enumerate((
        (600, 35000, 18.0, seed + 111),
        (1000, 70000, 35.0, seed + 2222),
    ), 1):
        pool = RK.build_hard_pool(rvecs, sridx, lines, line_inc, n_pool=npool, seed=sd)
        MC = E.MinConfig(rvecs, sridx, rset_masks=pool, is_complete=False, precomp_gens=(lines, line_inc))
        cone = E.FastCone(MC, G=np.eye(3))
        for wi in range(min(120, MC.nw)):
            if not cone.in_K(MC.rset_masks[wi]):
                return {"idx": list(idx), "m": 11, "orbit_size": orb_sz, "target": 4,
                        "status": "dead_at_I", "attempt": attempt,
                        "dead_word": list(MC.rep_word(wi)), "sec": round(time.time() - t0, 2)}
        cl = E.find_clique(MC, cone, list(range(min(90, MC.nw))), 5, budget=60000)
        if len(cl) >= 5:
            return {"idx": list(idx), "m": 11, "orbit_size": orb_sz, "target": 4,
                    "status": "excluded_clique", "attempt": attempt, "best_lb": 5.0,
                    "clique_words": [list(MC.rep_word(w)) for w in cl], "sec": round(time.time() - t0, 2)}
        pm = MC.proj_masks(include_type_iii=False)
        seed_wis = list(cl)
        if pm:
            cols = maximal_masks([1 << i for i in range(MC.nw)] + pm)
            _, mu0 = E.lp_dual_highs(cols, MC.nw)
            supp = [int(i) for i in np.argsort(-mu0) if mu0[i] > 1e-9]
            for wi in supp[:10]:
                if wi not in seed_wis:
                    seed_wis.append(wi)
        for wi in range(MC.nw):
            if len(seed_wis) >= 7:
                break
            if wi not in seed_wis:
                seed_wis.append(wi)
        ok, S, nd = RK.refute_kpart(MC, cone, K=4, seed_wis=seed_wis, max_steps=50,
                                    node_cap=ncap, time_cap=tcap)
        if ok:
            return {"idx": list(idx), "m": 11, "orbit_size": orb_sz, "target": 4,
                    "status": "excluded_4part_at_I", "attempt": attempt, "n_S": len(S), "nodes": nd,
                    "S_words": [list(MC.rep_word(w)) for w in S], "sec": round(time.time() - t0, 2)}
        # Also try Farley-stopped CG on 400 words as backup!
        if attempt == 1 and pm:
            rc = E.run_cg(MC, cone, init_cols=pm, stop_lb=4.02, seconds=15.0, max_iter=80, node_budget=25000, multi_col=6)
            if rc["best_lb"] > 4.0 + 1e-4:
                return {"idx": list(idx), "m": 11, "orbit_size": orb_sz, "target": 4,
                        "status": "excluded_lb", "attempt": attempt, "best_lb": round(rc["best_lb"], 6),
                        "sec": round(time.time() - t0, 2)}
    return {"idx": list(idx), "m": 11, "orbit_size": orb_sz, "target": 4,
            "status": "unresolved", "sec": round(time.time() - t0, 2)}


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--procs", type=int, default=4)
    args = ap.parse_args()

    perms, lo_tabs, hi_tabs = R57.build_g432()
    o11 = R57.enumerate_orbits(11, perms, lo_tabs, hi_tabs)
    sup_nine = [t for t in o11 if (t[0] & NINE_MASK) == NINE_MASK]
    unrel = [t for t in o11 if (t[0] & NINE_MASK) != NINE_MASK]
    assert len(o11) == 2172 and len(sup_nine) == 4 and len(unrel) == 2168
    assert sum(s for _, _, s in sup_nine) == 78 and sum(s for _, _, s in unrel) == 705354

    # Reuse already-closed m=11 records from earlier JSONLs
    reused = {}
    for fn in ("e57_m9to11_kpart.jsonl", "e57_m10_m11_structured.jsonl", "e57_m11.jsonl"):
        p = os.path.join(HERE, "results", fn)
        if not os.path.exists(p):
            continue
        for l in open(p):
            r = json.loads(l)
            if r.get("m") == 11 and r["status"] in ("dead_at_I", "excluded_clique", "excluded_lb", "excluded_4part_at_I", "excluded_integrality"):
                t = tuple(r["idx"])
                if t not in reused:
                    reused[t] = r

    jobs = []
    final = {}
    for i, (rm, rt, sz) in enumerate(unrel):
        if rt in reused:
            r = dict(reused[rt])
            r["orbit_size"] = sz
            final[rt] = r
        else:
            jobs.append((rt, sz, 90000 + i))

    print(f"E57 m=11 EXHAUSTIVE: 2168 unrelated orbits (705,354 configs); reused={len(final)}, to_run={len(jobs)}", flush=True)
    p1_path = os.path.join(HERE, "results", "e57_m11_all_pass1.jsonl")
    t0 = time.time()
    hist = Counter(r["status"] for r in final.values())
    unres = []
    with open(p1_path, "w") as out:
        for r in final.values():
            out.write(json.dumps(r) + "\n")
        out.flush()
        with Pool(args.procs, initializer=R57.init_worker) as pool:
            for i, r in enumerate(pool.imap_unordered(eval_fast_pass1, jobs, chunksize=4), 1):
                final[tuple(r["idx"])] = r
                hist[r["status"]] += 1
                if r["status"] == "unresolved":
                    unres.append((tuple(r["idx"]), r["orbit_size"], 500000 + i))
                out.write(json.dumps(r) + "\n")
                out.flush()
                if i % 150 == 0 or i == len(jobs):
                    print(f"  [m11_p1] {i}/{len(jobs)} ({time.time()-t0:.1f}s) {dict(hist)}", flush=True)

    print(f"Pass 1 done in {time.time()-t0:.1f}s: {dict(hist)}; running Pass 2 on {len(unres)} unresolved...", flush=True)
    if unres:
        t2 = time.time()
        h2 = Counter()
        with Pool(args.procs, initializer=R57.init_worker) as pool:
            for i, r in enumerate(pool.imap_unordered(eval_heavy_pass2, unres), 1):
                final[tuple(r["idx"])] = r
                h2[r["status"]] += 1
                if i % 10 == 0 or i == len(unres) or r["status"] == "unresolved":
                    print(f"  [m11_p2] {i}/{len(unres)} ({time.time()-t2:.1f}s) {dict(h2)}"
                          + (f"  UNRES idx={r['idx']}" if r["status"] == "unresolved" else ""), flush=True)

    assert len(final) == 2168
    f_path = os.path.join(HERE, "results", "e57_m11_final.jsonl")
    fhist = Counter()
    chist = Counter()
    with open(f_path, "w") as out:
        for k in sorted(final):
            r = final[k]
            fhist[r["status"]] += 1
            chist[r["status"]] += r["orbit_size"]
            out.write(json.dumps(r) + "\n")
    print(f"\n=== E57 m=11 FINAL ({time.time()-t0:.1f}s): orbits={dict(fhist)} configs={dict(chist)} ===", flush=True)

    # Exact monotonicity verification for ALL m=9 (1,599) and ALL m=10 (2,014) orbits!
    st_code = {"unresolved": 0, "dead_at_I": 1, "excluded_clique": 2, "excluded_lb": 3,
               "excluded_4part_at_I": 4, "excluded_integrality": 5, "closed_round3_exact_allstate": 6}
    inv_code = {v: k for k, v in st_code.items()}
    m11_arr = bytearray(1 << 22)
    for rm, rt, _ in o11:
        code = 6 if (rm & NINE_MASK) == NINE_MASK else st_code[final[rt]["status"]]
        xl, xh = rm & 0x7FF, rm >> 11
        for pi in range(len(perms)):
            m11_arr[lo_tabs[pi][xl] | hi_tabs[pi][xh]] = code

    mono = {"m11": {"total_orbits": 2172, "round3_exact_orbits": 4, "round3_exact_configs": 78,
                    "unrelated_orbits": dict(fhist), "unrelated_configs": dict(chist)}}
    for mm in (9, 10):
        om = R57.enumerate_orbits(mm, perms, lo_tabs, hi_tabs)
        oh = Counter(); ch = Counter()
        uncov = []
        for rm, rt, sz in om:
            if (rm & NINE_MASK) == NINE_MASK:
                oh["closed_round3_exact_allstate"] += 1; ch["closed_round3_exact_allstate"] += sz; continue
            rem_b = [b for b in range(22) if not ((rm >> b) & 1)]
            need = 11 - mm
            best_c = 0
            for add in itertools.combinations(rem_b, need):
                sm = rm
                for b in add: sm |= 1 << b
                c = m11_arr[sm]
                if c > 0 and c != 6:
                    best_c = c; break
                if c == 6:
                    best_c = 6
            lbl = inv_code[best_c]
            oh[lbl] += 1; ch[lbl] += sz
            if best_c == 0:
                uncov.append(list(rt))
        mono[f"m{mm}"] = {"total_orbits": len(om), "total_configs": sum(s for _, _, s in om),
                          "by_monotonicity_orbits": dict(oh), "by_monotonicity_configs": dict(ch),
                          "uncovered_orbits": len(uncov), "uncovered_sample": uncov[:10]}
        print(f"  Monotonicity m={mm}: orbits={dict(oh)} uncov={len(uncov)}", flush=True)
    with open(os.path.join(HERE, "results", "e57_monotonicity_final.json"), "w") as f:
        json.dump(mono, f, indent=2)


if __name__ == "__main__":
    main()
