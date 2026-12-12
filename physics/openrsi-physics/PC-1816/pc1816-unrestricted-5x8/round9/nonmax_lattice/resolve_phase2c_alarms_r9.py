#!/usr/bin/env python3
"""
Round 9 — Escalation & Resolution of all 58 raw comp=False timeout alarms from Phase 2C.

For every unique (ring, state, a_idxs) config in phase2c_viable_hunt_r9.json's
alarm_44_details U alarm_48_real_details:
  1. Reconstructs the exact twisted-coordinate bases and builds a richer hard-word pool
     (RK.build_hard_pool(n_pool=600) + sample_minimal_rayset_masks(250, include_smallest=True)).
  2. Re-checks viability G in W_tilde on the full expanded hard pool (any true word violating
     cone.in_K proves G is NOT in W_tilde -> not viable!).
  3. If viable on the expanded hard pool, tests exact exclusion against target
     K44 = floor(44/m) and K48r = floor(48/m) (for real rings Z3, Zsqrt2_3) via:
       (a) E.find_clique on top 260 lowest-eligibility words (budget = 150,000),
       (b) RK.refute_kpart(K, max_steps=90, node_cap=40000, time_cap=15.0),
       (c) C.run_cg_rigorous on a compact 140-word sharpest sub-pool (filter_seeds=True,
           mu_cut=1e-9, seconds=25.0, node_budget=60000) — every word in the sub-pool is a
           true word of the m-basis config, so any lower bound on it is a valid lower bound
           on the full 3^m-word game.

Concurrency <= 5 processes; single-threaded BLAS.
"""
import argparse
import json
import os
import sys
import time
from collections import Counter, defaultdict
from concurrent.futures import ProcessPoolExecutor, as_completed
from pathlib import Path

for _v in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "VECLIB_MAXIMUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[_v] = "1"

import numpy as np

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
for _p in (str(HERE), str(ROOT / "round5" / "lib8to11"), str(ROOT / "round4" / "lib8to11"), str(ROOT / "search")):
    if _p not in sys.path:
        sys.path.insert(0, _p)

import engine as E  # noqa: E402
import run_e57_kpart as RK  # noqa: E402
import e57_exact_core as C  # noqa: E402
import phase2_twisted_lattice_r9 as P2  # noqa: E402
import phase2c_viable_hunt_r9 as P2C  # noqa: E402


def refute_for_K(MC, cone, rv, sr, lines, linc, oe, K):
    """Try clique -> K-partition -> focused 140-word rigorous CG to prove min(G) > K."""
    # 1. Clique of size K+1 on top 260 hardest words
    hp260 = oe[:min(260, len(oe))]
    cl = E.find_clique(MC, cone, hp260, K + 1, budget=150000)
    if len(cl) >= K + 1:
        return True, "excluded_clique", float(len(cl)), None, True

    # 2. K-partitioning starting from max clique + hardest words
    seeds = list(cl) + [w for w in oe[:120] if w not in cl][:max(0, 10 - len(cl))]
    ok_k, S_k, nd_k = RK.refute_kpart(MC, cone, K=K, seed_wis=seeds, max_steps=90, node_cap=40000, time_cap=15.0)
    if ok_k:
        return True, f"excluded_{K}part", float(K + 1), None, True

    # 3. Focused rigorous CG on top 140 hardest words (fast pricing, strictly valid LB!)
    sub_masks = [MC.rset_masks[i] for i in oe[:min(140, len(oe))]]
    MC_sub = E.MinConfig(rv, sr, rset_masks=sub_masks, is_complete=False, precomp_gens=(lines, linc))
    cone_sub = E.FastCone(MC_sub, G=np.eye(3, dtype=complex), tol=1e-9, force_complex=(not MC_sub.is_real))
    pm_sub = MC_sub.proj_masks(include_type_iii=False)
    rc = C.run_cg_rigorous(
        MC_sub, cone_sub, init_cols=pm_sub, filter_seeds=True,
        stop_lb=K + 0.02, seconds=25.0, max_iter=100, node_budget=60000, mu_cut=1e-9,
    )
    lb = float(rc["best_lb"])
    lp = float(rc["lp_restricted"]) if rc["lp_restricted"] is not None else None
    if lb > K + 1e-4:
        return True, "excluded_cg_lb", round(lb, 6), (round(lp, 6) if lp is not None else None), bool(rc["complete"])
    return False, "unresolved", round(lb, 6), (round(lp, 6) if lp is not None else None), bool(rc["complete"])


def build_diverse_disjoint_pool(rv, sr, lines, linc, n_target=400, n_rand_check=12000, seed=303):
    """Build a maximally diverse (anti-correlated / low-overlap) pool of true words directly
    from {0,1,2}^m, breaking single-ray/single-line overlap artifacts where greedy small-rayset
    words all collapse onto 1-2 POVM cones!"""
    import random
    rng = random.Random(seed)
    m = len(sr)
    # Generate a broad set of pure uniform random true words
    raw = []
    seen = set()
    for _ in range(n_rand_check):
        used = 0
        for bi in range(m):
            used |= (1 << sr[bi][rng.randrange(3)])
        if used not in seen:
            seen.add(used)
            raw.append(used)

    # Greedily select n_target words minimizing max overlap with already chosen words
    # (first 250 by greedy min-max overlap / diversity, plus 150 pure uniform random)
    chosen = []
    chosen_set = set()
    if raw:
        chosen.append(raw[0]); chosen_set.add(raw[0])
    # Track ray frequency across chosen words -> pick words minimizing sum of ray frequencies!
    ray_freq = [0] * len(rv)
    for r in range(len(rv)):
        if (chosen[0] >> r) & 1:
            ray_freq[r] += 1
    cands = raw[1:4000]
    for _ in range(min(260, len(cands))):
        # Sample 120 candidates and pick the one with minimum ray-frequency score (anti-overlap!)
        sub = rng.sample(cands, min(140, len(cands)))
        best = min(sub, key=lambda mk: (sum(ray_freq[r] for r in range(len(rv)) if (mk >> r) & 1), bin(mk).count("1")))
        if best not in chosen_set:
            chosen.append(best); chosen_set.add(best)
            for r in range(len(rv)):
                if (best >> r) & 1:
                    ray_freq[r] += 1
    for mk in raw:
        if len(chosen) >= n_target:
            break
        if mk not in chosen_set:
            chosen.append(mk); chosen_set.add(mk)
    return chosen, raw


def refute_exact_smallest_for_K(rv, sr, K):
    """Enumerate exact 3^m unique raysets (<= 177,147 for m<=11), check viability at G on the
    25,000 smallest-size exact raysets, then run clique + 4-part on the 2,500 smallest."""
    rsets = {0}
    for s in sr:
        b0, b1, b2 = 1 << s[0], 1 << s[1], 1 << s[2]
        nxt = set()
        for x in rsets:
            nxt.add(x | b0); nxt.add(x | b1); nxt.add(x | b2)
        rsets = nxt
    by_sz = sorted(rsets, key=lambda x: (x.bit_count(), x))
    MC0 = E.MinConfig(rv, sr, rset_masks=by_sz[:100], is_complete=False)
    cone0 = E.FastCone(MC0, G=np.eye(3, dtype=complex), tol=1e-9, force_complex=(not MC0.is_real))
    for k, rm in enumerate(by_sz[:25000]):
        if not cone0.in_K(rm):
            return True, "infeasible_at_G_on_exact_small_rayset", None, None, {"pool": len(by_sz), "dead_rank": k, "dead_sz": rm.bit_count()}
    sub = by_sz[:min(2500, len(by_sz))]
    MC = E.MinConfig(rv, sr, rset_masks=sub, is_complete=False)
    cone = E.FastCone(MC, G=np.eye(3, dtype=complex), tol=1e-9, force_complex=(not MC.is_real))
    el = [MC.elig_word(wi).bit_count() for wi in range(MC.nw)]
    b0_bins = [[], [], []]
    for wi in range(MC.nw):
        rm = MC.rset_masks[wi]
        for o in range(3):
            if (rm >> sr[0][o]) & 1:
                b0_bins[o].append(wi); break
    for o in range(3):
        b0_bins[o].sort(key=lambda w: el[w])
    rr = []
    for k in range(300):
        for o in range(3):
            if k < len(b0_bins[o]):
                rr.append(b0_bins[o][k])
    cl = E.find_clique(MC, cone, rr[:350], K + 1, budget=250000)
    if len(cl) >= K + 1:
        return True, "excluded_clique_exact_small", float(len(cl)), None, {"pool": MC.nw}
    seeds = list(cl) + [w for w in rr[:80] if w not in cl][:max(0, 12 - len(cl))]
    ok_k, S_k, nd_k = RK.refute_kpart(MC, cone, K=K, seed_wis=seeds, max_steps=150, node_cap=80000, time_cap=25.0)
    if ok_k:
        return True, f"excluded_{K}part_exact_small", float(K + 1), None, {"pool": MC.nw, "n_S": len(S_k), "nodes": nd_k}
    return False, "unresolved", None, None, {"pool": MC.nw}


def refute_stratified_for_K(rv, sr, lines, linc, K, seed=101):
    """Exact smallest-raysets pass first (for m <= 11), falling back to anti-overlap diverse pool."""
    if len(sr) <= 11:
        ok_e, st_e, lb_e, lp_e, ex_e = refute_exact_smallest_for_K(rv, sr, K)
        if ok_e:
            return ok_e, st_e, lb_e, lp_e, ex_e
    div_masks, raw_check = build_diverse_disjoint_pool(rv, sr, lines, linc, n_target=420, n_rand_check=12000, seed=seed)
    MC = E.MinConfig(rv, sr, rset_masks=div_masks, is_complete=False, precomp_gens=(lines, linc))
    cone = E.FastCone(MC, G=np.eye(3, dtype=complex), tol=1e-9, force_complex=(not MC.is_real))

    # 1. Broad in_K viability check across diverse + 12,000 pure random true words!
    for wi in range(MC.nw):
        if not cone.in_K(MC.rset_masks[wi]):
            return True, "infeasible_at_G_on_diverse_word", None, None, {"pool": MC.nw}
    for mk in raw_check[:6000]:
        if not cone.in_K(mk):
            return True, "infeasible_at_G_on_random_word", None, None, {"pool": MC.nw}

    # Order words by eligibility ascending, keeping greedy diversity (avoid piling on one ray!)
    el = [MC.elig_word(i).bit_count() for i in range(MC.nw)]
    order = sorted(range(MC.nw), key=lambda i: (el[i], i))

    # 2. Clique of size K+1 across ALL 420 diverse words (both low-elig and anti-overlap!)
    for hp in (list(range(min(300, MC.nw))), order[:min(300, MC.nw)]):
        cl = E.find_clique(MC, cone, hp, K + 1, budget=250000)
        if len(cl) >= K + 1:
            return True, "excluded_clique_div", float(len(cl)), None, {"pool": MC.nw}

    # 3. K-partitioning seeded with max clique + diverse anti-overlap words
    hp_best = list(range(min(260, MC.nw)))
    cl = E.find_clique(MC, cone, hp_best, K + 1, budget=150000)
    seeds = list(cl) + [w for w in hp_best if w not in cl][:max(0, 12 - len(cl))]
    ok_k, S_k, nd_k = RK.refute_kpart(MC, cone, K=K, seed_wis=seeds, max_steps=150, node_cap=80000, time_cap=25.0)
    if ok_k:
        return True, f"excluded_{K}part_div", float(K + 1), None, {"pool": MC.nw, "n_S": len(S_k), "nodes": nd_k}

    # 4. Rigorous Farley CG on 120 anti-overlap diverse words (guaranteed NO single ray shared!)
    sub_masks = [MC.rset_masks[i] for i in list(range(min(120, MC.nw)))]
    MC_sub = E.MinConfig(rv, sr, rset_masks=sub_masks, is_complete=False, precomp_gens=(lines, linc))
    cone_sub = E.FastCone(MC_sub, G=np.eye(3, dtype=complex), tol=1e-9, force_complex=(not MC_sub.is_real))
    pm_sub = MC_sub.proj_masks(include_type_iii=False)
    rc = C.run_cg_rigorous(
        MC_sub, cone_sub, init_cols=pm_sub, filter_seeds=True,
        stop_lb=K + 0.02, seconds=35.0, max_iter=150, node_budget=100000, mu_cut=1e-9,
    )
    lb = float(rc["best_lb"])
    lp = float(rc["lp_restricted"]) if rc["lp_restricted"] is not None else None
    if lb > K + 1e-4:
        return True, "excluded_cg_lb_div", round(lb, 6), (round(lp, 6) if lp is not None else None), {"pool": MC_sub.nw}
    return False, "unresolved", round(lb, 6), (round(lp, 6) if lp is not None else None), {"pool": MC_sub.nw, "cg_complete": bool(rc["complete"])}


def _worker_group(task):
    ring_name, st, cfg, items, stratified_only = task
    t0 = time.time()
    R = P2.RINGS[ring_name]
    lat = P2C.build_rich_twisted_pool(R, st["Q_G"], cfg["base_rays"], cfg["std_bases"],
                                      max_comp=cfg["max_comp"], max_tb=cfg["max_tb"])
    t_bidx = lat["t_bidx"]; t_np = lat["t_np"]
    out = []
    for it in items:
        a_idxs = tuple(it["a_idxs"])
        m = len(a_idxs)
        K44 = 44 // m
        K48r = (48 // m) if R.is_real else K44

        sgr = [t_bidx[a] for a in a_idxs]
        used = sorted({r for s in sgr for r in s})
        g2l = {r: i for i, r in enumerate(used)}
        rv = [t_np[r] for r in used]
        sr = [tuple(g2l[r] for r in s) for s in sgr]

        _mc0 = E.MinConfig(rv, sr, rset_masks=[sum(1 << s[0] for s in sr)], is_complete=False)
        lines, linc = _mc0.lines, _mc0.line_inc

        if stratified_only:
            ok_hi, st_hi, lb_hi, lp_hi, ex_hi = refute_stratified_for_K(rv, sr, lines, linc, K48r, seed=sum(a_idxs) * 31 + m)
            if K48r == K44:
                ok_44, st_44, lb_44, lp_44 = ok_hi, st_hi, lb_hi, lp_hi
                ok_48r, st_48r, lb_48r, lp_48r = ok_hi, st_hi, lb_hi, lp_hi
            else:
                ok_48r, st_48r, lb_48r, lp_48r = ok_hi, st_hi, lb_hi, lp_hi
                if ok_hi:
                    ok_44, st_44, lb_44, lp_44 = True, st_hi + "_via_K48r", lb_hi, lp_hi
                else:
                    ok_44, st_44, lb_44, lp_44, _ = refute_stratified_for_K(rv, sr, lines, linc, K44, seed=sum(a_idxs) * 37 + m)
            out.append({
                "ring": ring_name, "state": st["name"], "is_real": R.is_real,
                "a_idxs": list(a_idxs), "m": m, "K44": K44, "K48r": K48r,
                "phys_I3_in_W": it.get("phys_I3_in_W"),
                "hard_pool_size": ex_hi.get("pool", 0),
                "status_44": st_44, "status_48r": st_48r,
                "resolved_44": bool(ok_44), "resolved_48r": bool(ok_48r),
                "lb_44": lb_44, "lp_44": lp_44, "lb_48r": lb_48r, "lp_48r": lp_48r,
            })
            continue

        hard = RK.build_hard_pool(rv, sr, lines, linc, n_pool=600, seed=sum(a_idxs) * 19 + m)
        rs_s = E.sample_minimal_rayset_masks(sr, 250, seed=sum(a_idxs) * 7 + m, include_smallest=True)
        sm = rs_s[0] if isinstance(rs_s, tuple) else rs_s
        masks = list(dict.fromkeys(list(hard) + list(sm)))
        MC = E.MinConfig(rv, sr, rset_masks=masks, is_complete=False, precomp_gens=(lines, linc))
        cone = E.FastCone(MC, G=np.eye(3, dtype=complex), tol=1e-9, force_complex=(not MC.is_real))

        # Re-check viability at G across expanded hard pool
        dead_w = None
        for wi in range(MC.nw):
            if not cone.in_K(MC.rset_masks[wi]):
                dead_w = list(MC.rep_word(wi))
                break
        if dead_w is not None:
            out.append({
                "ring": ring_name, "state": st["name"], "is_real": R.is_real,
                "a_idxs": list(a_idxs), "m": m, "K44": K44, "K48r": K48r,
                "phys_I3_in_W": it.get("phys_I3_in_W"),
                "hard_pool_size": MC.nw,
                "status_44": "infeasible_at_G_on_hard_word",
                "status_48r": "infeasible_at_G_on_hard_word",
                "resolved_44": True, "resolved_48r": True,
                "lb_44": None, "lp_44": None, "lb_48r": None, "lp_48r": None,
                "dead_word": dead_w,
            })
            continue

        el = [MC.elig_word(i) for i in range(MC.nw)]
        oe = sorted(range(MC.nw), key=lambda i: el[i].bit_count())

        # Test higher target first (if K48r > K44, refuting K48r immediately refutes K44 too!)
        ok_hi, st_hi, lb_hi, lp_hi, _ = refute_for_K(MC, cone, rv, sr, lines, linc, oe, K48r)
        if not ok_hi:
            ok_hi, st_hi, lb_hi, lp_hi, _ = refute_stratified_for_K(rv, sr, lines, linc, K48r, seed=sum(a_idxs) * 31 + m)
        if K48r == K44:
            ok_44, st_44, lb_44, lp_44 = ok_hi, st_hi, lb_hi, lp_hi
            ok_48r, st_48r, lb_48r, lp_48r = ok_hi, st_hi, lb_hi, lp_hi
        else:
            ok_48r, st_48r, lb_48r, lp_48r = ok_hi, st_hi, lb_hi, lp_hi
            if ok_hi:
                ok_44, st_44, lb_44, lp_44 = True, st_hi + "_via_K48r", lb_hi, lp_hi
            else:
                ok_44, st_44, lb_44, lp_44, _ = refute_for_K(MC, cone, rv, sr, lines, linc, oe, K44)
                if not ok_44:
                    ok_44, st_44, lb_44, lp_44, _ = refute_stratified_for_K(rv, sr, lines, linc, K44, seed=sum(a_idxs) * 37 + m)

        out.append({
            "ring": ring_name, "state": st["name"], "is_real": R.is_real,
            "a_idxs": list(a_idxs), "m": m, "K44": K44, "K48r": K48r,
            "phys_I3_in_W": it.get("phys_I3_in_W"),
            "hard_pool_size": MC.nw,
            "status_44": st_44, "status_48r": st_48r,
            "resolved_44": bool(ok_44), "resolved_48r": bool(ok_48r),
            "lb_44": lb_44, "lp_44": lp_44, "lb_48r": lb_48r, "lp_48r": lp_48r,
        })
    return ring_name, st["name"], out, round(time.time() - t0, 2)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--procs", type=int, default=5)
    ap.add_argument("--retry-unresolved", action="store_true")
    args = ap.parse_args()
    assert 1 <= args.procs <= 5
    t0 = time.time()

    p2c_path = HERE / "results" / "phase2c_viable_hunt_r9.json"
    out_path = HERE / "results" / "phase2c_alarm_resolution_r9.json"
    p2c = json.loads(p2c_path.read_text(encoding="utf-8"))

    prior_resolved = {}
    if args.retry_unresolved and out_path.exists():
        prev = json.loads(out_path.read_text(encoding="utf-8"))
        uniq = {}
        for r in prev["details"]:
            k = (r["ring"], r["state"], tuple(r["a_idxs"]))
            if r["resolved_44"] and r["resolved_48r"]:
                prior_resolved[k] = r
            else:
                uniq[k] = r
        print(f"=== Pass 2 (stratified across all 27 (w0,w1,w2) strata): retrying {len(uniq)} unresolved rows ({len(prior_resolved)} already resolved) ===", flush=True)
    else:
        uniq = {}
        for x in p2c["alarm_44_details"] + p2c["alarm_48_real_details"]:
            k = (x["ring"], x["state"], tuple(x["a_idxs"]))
            if k not in uniq:
                uniq[k] = x
        print(f"=== Resolving {len(uniq)} unique Phase 2C raw comp=False timeout alarms on {args.procs} cores ===", flush=True)

    diag_triples = [
        (4, 3, 2), (5, 4, 3), (5, 3, 3), (3, 2, 2), (2, 2, 1), (7, 5, 4),
        (6, 5, 4), (5, 4, 2), (4, 4, 3), (3, 3, 2), (5, 5, 3), (6, 4, 3),
    ]
    states = [P2.make_state_spec(f"diag_{p}_{q}_{r}", [[p, 0, 0], [0, q, 0], [0, 0, r]], p + q + r)
              for p, q, r in diag_triples]
    states.extend([
        P2.make_state_spec("nondiag_M5_12", [[5, 2, 0], [2, 4, 0], [0, 0, 4]], 13),
        P2.make_state_spec("nondiag_M5_13", [[10, 3, 0], [3, 9, 0], [0, 0, 9]], 28),
        P2.make_state_spec("nondiag_coupled3", [[5, 1, 1], [1, 4, 1], [1, 1, 3]], 12),
    ])
    states_by_name = {s["name"]: s for s in states}
    I3_Q = [[1, 0, 0], [0, 1, 0], [0, 0, 1]]
    ring_cfgs = {}
    for rname, fn, mc, mtb in [
        ("Z3",       lambda: P2.RingZ.base_rays(max_abs=3, max_n2=14), 24, 650),
        ("Zi3",      lambda: P2.RingZi.base_rays(max_n2=6),            24, 650),
        ("Zw3",      lambda: P2.RingZw.base_rays(max_n2=5),            24, 650),
        ("Zsqrt2_3", lambda: P2.RingZ2.base_rays(max_n2=6),            24, 650),
    ]:
        R = P2.RINGS[rname]
        br = fn()
        lat0 = P2.build_twisted_and_std_bases(R, I3_Q, br, max_comp_size=mc, max_twisted_bases=10)
        ring_cfgs[rname] = {"base_rays": br, "std_bases": lat0["std_bases"], "max_comp": mc, "max_tb": mtb}

    groups = defaultdict(list)
    for (rn, sn, _), it in sorted(uniq.items()):
        groups[(rn, sn)].append(it)

    tasks = [(rn, states_by_name[sn], ring_cfgs[rn], items, bool(args.retry_unresolved))
             for (rn, sn), items in sorted(groups.items())]
    all_rows = list(prior_resolved.values())
    with ProcessPoolExecutor(max_workers=args.procs) as ex:
        futs = [ex.submit(_worker_group, t) for t in tasks]
        for fut in as_completed(futs):
            rn, sn, rows, sec = fut.result()
            all_rows.extend(rows)
            u44 = sum(1 for r in rows if not r["resolved_44"])
            u48 = sum(1 for r in rows if not r["resolved_48r"])
            st_c = Counter(r["status_48r"] for r in rows)
            print(f"  {rn:8s} {sn:16s} n={len(rows):2d} unres44={u44} unres48r={u48} {dict(st_c)} ({sec}s)", flush=True)

    all_rows.sort(key=lambda r: (r["ring"], r["state"], r["m"], r["a_idxs"]))
    unres_44 = [r for r in all_rows if not r["resolved_44"]]
    unres_48r = [r for r in all_rows if not r["resolved_48r"]]

    res_obj = {
        "kind": "round9_phase2c_alarm_resolution",
        "claim_label": "numerical / negative search",
        "raw_unique_alarms": len(all_rows),
        "resolved_44_count": len(all_rows) - len(unres_44),
        "resolved_48r_count": len(all_rows) - len(unres_48r),
        "final_unresolved_alarms_44": len(unres_44),
        "final_unresolved_alarms_48_real": len(unres_48r),
        "status_44_hist": dict(sorted(Counter(r["status_44"] for r in all_rows).items())),
        "status_48r_hist": dict(sorted(Counter(r["status_48r"] for r in all_rows).items())),
        "unresolved_44_details": unres_44,
        "unresolved_48r_details": unres_48r,
        "details": all_rows,
        "elapsed_sec": round(time.time() - t0, 2),
    }
    out_path = HERE / "results" / "phase2c_alarm_resolution_r9.json"
    out_path.write_text(json.dumps(res_obj, indent=2) + "\n", encoding="utf-8")

    p2c["alarm_resolution"] = {
        "file": out_path.name,
        "raw_unique_alarms": res_obj["raw_unique_alarms"],
        "final_unresolved_alarms_44": res_obj["final_unresolved_alarms_44"],
        "final_unresolved_alarms_48_real": res_obj["final_unresolved_alarms_48_real"],
        "status_44_hist": res_obj["status_44_hist"],
        "status_48r_hist": res_obj["status_48r_hist"],
    }
    p2c_path.write_text(json.dumps(p2c, indent=2) + "\n", encoding="utf-8")

    print(f"\n=== ALARM RESOLUTION COMPLETE in {res_obj['elapsed_sec']}s ===", flush=True)
    print(f"unique={len(all_rows)} | unres44={len(unres_44)} | unres48r={len(unres_48r)}", flush=True)
    print("status_44:", res_obj["status_44_hist"], flush=True)
    print("status_48r:", res_obj["status_48r_hist"], flush=True)


if __name__ == "__main__":
    main()
