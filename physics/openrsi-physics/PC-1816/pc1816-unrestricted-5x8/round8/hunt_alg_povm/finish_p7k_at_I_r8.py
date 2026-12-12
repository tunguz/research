#!/usr/bin/env python3
"""Refute K = 4 at G = I_3/3 for the 4 Peres-33 p7+k (m=10, 11) orbits using
LP-dual-support (supp(mu)) word selection + full-MC verification.

Why supp(mu)? Selecting only minimum-elig words picks words that all share the
same coordinate-axis rays (hence simultaneously covered by 1 basis, lb=1.0!).
Taking the positive dual support of the restricted master LP (proj + greedy +
tetrahedron POVM columns) picks a balanced, maximally spread subset of words
with LP >= 7.0 against all known columns. Any subset S of MC_full's words whose
K=4 partition tree is infeasible on MC_full's FULL line/plane geometry is a
strict, sound proof that no K=4 finite complex POVMs cover MC_full at I_3/3.

Concurrency: 2 processes (strictly <= 6 overall with any concurrent 4-core job).
"""
import itertools
import json
import math
import os
import random
import sys
import time
from multiprocessing import Pool
from pathlib import Path

for _v in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "VECLIB_MAXIMUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[_v] = "1"

import numpy as np

R8 = Path(__file__).resolve().parent
ROOT = R8.parents[1]
for _p in (
    str(R8),
    str(ROOT / "round5" / "proj13"),
    str(ROOT / "round5" / "lib8to11"),
    str(ROOT / "round4" / "lib8to11"),
):
    if _p not in sys.path:
        sys.path.insert(0, _p)

import engine as E  # noqa: E402
import run_e57_kpart as RK  # noqa: E402
import hunt_algebraic_games as HAG  # noqa: E402
import povm_core_r8 as PC  # noqa: E402

S2 = math.sqrt(2.0)


def build_peres33():
    p33_raw = []
    for p in set(itertools.permutations([1, 0, 0])):
        p33_raw.append(p)
    for sg in (1, -1):
        for p in set(itertools.permutations([1, sg, 0])):
            p33_raw.append(p)
        for p in set(itertools.permutations([0, 1, sg * S2])):
            p33_raw.append(p)
    for sg1 in (1, -1):
        for sg2 in (1, -1):
            for p in set(itertools.permutations([1, sg1, sg2 * S2])):
                p33_raw.append(p)
    V = HAG.dedup_rays(p33_raw)
    bs, _, _, _ = HAG.bases_from_rays(V)
    return V, bs


def _solve_one(args):
    tup, ext, m, K = args
    t0 = time.time()
    V, bs = build_peres33()
    s_vecs = [[V[r] for r in bs[bi]] for bi in tup]
    dv, sr = PC.dedup_setting_rays(s_vecs, tol=1e-8)
    MC_full = PC.build_mc_r8(dv, sr, max_exact=30000)
    assert MC_full.is_complete
    i3 = np.eye(3, dtype=complex) / 3.0
    cone_f = PC.make_cone_safe(MC_full, G=i3)

    # 1. Harvest rich column pool (all proj + greedy nonproj POVMs) and solve LP for dual mu
    pm = MC_full.proj_masks(include_type_iii=False)
    gc = PC.greedy_nonproj_cols(MC_full, cone_f, n_cols=80, seed=11)
    cols = PC.maximal_masks(list(pm) + list(gc))
    # Also add singletons for any uncovered word so LP is feasible
    cov = 0
    for c in cols:
        cov |= c
    unc = MC_full.ALL & ~cov
    while unc:
        lb = unc & -unc
        cols.append(lb)
        unc ^= lb
    val, mu = E.lp_dual_highs(cols, MC_full.nw)
    mu = np.asarray(mu, dtype=float)
    pos = np.where(mu > 1e-8)[0].tolist()
    pos.sort(key=lambda w: -mu[w])
    print(f"  [m={m} ext={ext}] nw={MC_full.nw} cols={len(cols)} lp={val:.4f} |supp(mu)|={len(pos)}", flush=True)

    # Also build a max-spread pool using disjoint/incomp words (no 2 words covered by same col)
    rng = random.Random(2026 + sum(tup) * 13)
    all_idx = list(range(MC_full.nw))
    # Run short CG (15s) to get a stronger, non-projective-aware dual vector mu2!
    cg_warm = PC.run_cg_rigorous(
        MC_full, cone_f, init_cols=cols, seed_proj=False, filter_seeds=False, seed_greedy=0,
        stop_lb=K + 0.02, seconds=25.0, max_iter=30, node_budget=8000, multi_col=6, return_cols=True,
    )
    if float(cg_warm["best_lb"]) > K + 1e-6:
        res = {
            "excluded": True,
            "method": "cg_farley_lb_full_MC",
            "best_lb": round(float(cg_warm["best_lb"]), 6),
            "lp_restricted": round(float(cg_warm["lp_restricted"]), 6),
            "iters": int(cg_warm["iters"]),
            "n_cols": int(cg_warm["n_cols"]),
            "sec": round(time.time() - t0, 3),
        }
        print(f"  [OK CG-FULL m={m} ext={ext}] lb={res['best_lb']} lp={res['lp_restricted']} ({res['sec']}s)", flush=True)
        return tup, res

    mu2 = cg_warm.get("best_mu_vec")
    pos2 = []
    if mu2 is not None:
        mu2 = np.asarray(mu2, dtype=float)
        pos2 = np.where(mu2 > 1e-8)[0].tolist()
        pos2.sort(key=lambda w: -mu2[w])
        print(f"  [m={m} ext={ext}] warm CG lb={cg_warm['best_lb']:.4f} lp={cg_warm['lp_restricted']:.4f} |supp(mu2)|={len(pos2)}", flush=True)

    # Build diverse candidate pools from supp(mu2), supp(mu), and uniform full-word samples
    pools = []
    if len(pos2) >= 20:
        pools.append(("mu2_top", pos2[:min(450, len(pos2))]))
    if len(pos) >= 20:
        pools.append(("mu1_top", pos[:min(450, len(pos))]))
    comb_mu = list(dict.fromkeys(pos2[:300] + pos[:300]))
    if len(comb_mu) >= 20:
        pools.append(("mu_comb", comb_mu))
    # Uniform random sample of 800 words (never collapses to axis-sharing words!)
    pools.append(("unif_800", rng.sample(all_idx, min(800, len(all_idx)))))
    pools.append(("unif_1200_b", rng.sample(all_idx, min(1200, len(all_idx)))))

    # 2. Try exact K=4 partition refutation on each balanced pool -> re-verify directly on MC_full!
    for pname, pidx in pools:
        sub_masks = [MC_full.rset_masks[w] for w in pidx]
        MC_sub = E.MinConfig(dv, sr, rset_masks=sub_masks, is_complete=False, tol=1e-9)
        cone_s = PC.make_cone_safe(MC_sub, G=i3)
        # First try direct CG on tiny mu2_top pool! (fast pricing because nw <= 450, STILL valid LB on MC_full!)
        if pname in ("mu2_top", "mu_comb"):
            cgs = PC.run_cg_rigorous(
                MC_sub, cone_s, seed_proj=True, filter_seeds=False, seed_greedy=15,
                stop_lb=K + 0.02, seconds=35.0, max_iter=120, node_budget=30000, multi_col=6,
            )
            lbs = float(cgs["best_lb"])
            print(f"    [{pname} nw={MC_sub.nw}] sub-CG lb={lbs:.6f} lp={cgs['lp_restricted']} ({cgs['time']}s)", flush=True)
            if lbs > K + 1e-6:
                res = {
                    "excluded": True,
                    "method": "cg_farley_lb_dual_support_subset",
                    "pool": pname,
                    "pool_size": int(MC_sub.nw),
                    "best_lb": round(lbs, 6),
                    "lp_restricted": (None if cgs["lp_restricted"] is None else round(float(cgs["lp_restricted"]), 6)),
                    "iters": int(cgs["iters"]),
                    "n_cols": int(cgs["n_cols"]),
                    "complete": bool(cgs["complete"]),
                    "sec": round(time.time() - t0, 3),
                }
                print(f"  [OK SUB-CG m={m} ext={ext}] {pname} lb={res['best_lb']} ({res['sec']}s)", flush=True)
                return tup, res

        # Try exact K=4 partition refutation!
        for rtry in range(8):
            if rtry == 0:
                sw = list(range(min(K + 6, MC_sub.nw)))
            elif rtry == 1:
                sw = list(range(min(K + 10, MC_sub.nw)))
            else:
                sw = rng.sample(range(min(180, MC_sub.nw)), min(K + 7, MC_sub.nw))
            ok, Sr, nd = RK.refute_kpart(
                MC_sub, cone_s, K=K, seed_wis=sw,
                max_steps=50, node_cap=100000, time_cap=10.0,
            )
            if ok:
                orig_wis = [int(pidx[wi]) for wi in Sr]
                ok2, _, nd2 = RK.refute_kpart(
                    MC_full, cone_f, K=K, seed_wis=orig_wis,
                    max_steps=0, node_cap=200000, time_cap=40.0,
                )
                assert ok2, f"recheck failed for {tup} on S={orig_wis}"
                res = {
                    "excluded": True,
                    "method": "kpart_refuted_verified_on_full_MC",
                    "pool": pname,
                    "pool_size": int(MC_sub.nw),
                    "attempt": rtry,
                    "S_len": len(orig_wis),
                    "S_full_word_indices": orig_wis,
                    "nodes_sub": int(nd),
                    "nodes_full_recheck": int(nd2),
                    "full_recheck_ok": True,
                    "sec": round(time.time() - t0, 3),
                }
                print(f"  [OK KPART m={m} ext={ext}] {pname} |S|={len(orig_wis)} nd={nd2} ({res['sec']}s)", flush=True)
                return tup, res

    # 3. Direct long CG on full MC starting from cg_warm's columns
    cg2 = PC.run_cg_rigorous(
        MC_full, cone_f, init_cols=cg_warm.get("cols", cols), seed_proj=False, filter_seeds=False,
        seed_greedy=0, stop_lb=K + 0.015, seconds=180.0, max_iter=200, node_budget=40000, multi_col=6,
    )
    lb2 = float(cg2["best_lb"])
    if lb2 > K + 1e-6:
        res = {
            "excluded": True,
            "method": "cg_farley_lb_full_MC",
            "best_lb": round(lb2, 6),
            "lp_restricted": (None if cg2["lp_restricted"] is None else round(float(cg2["lp_restricted"]), 6)),
            "iters": int(cg2["iters"]),
            "n_cols": int(cg2["n_cols"]),
            "sec": round(time.time() - t0, 3),
        }
        print(f"  [OK CG2-FULL m={m} ext={ext}] lb={res['best_lb']} ({res['sec']}s)", flush=True)
        return tup, res

    res = {
        "excluded": False,
        "method": "unresolved",
        "best_lb": round(lb2, 6),
        "lp_restricted": (None if cg2["lp_restricted"] is None else round(float(cg2["lp_restricted"]), 6)),
        "iters": int(cg2["iters"]),
        "n_cols": int(cg2["n_cols"]),
        "sec": round(time.time() - t0, 3),
    }
    print(f"  [STILL UNRES m={m} ext={ext}] lb={res['best_lb']} lp={res['lp_restricted']} ({res['sec']}s)", flush=True)
    return tup, res


def main():
    t0 = time.time()
    p = R8 / "results" / "peres33_4_ext_resolved_r8.json"
    data = json.loads(p.read_text(encoding="utf-8"))
    jobs = [(r["tuple"], r["extra_from_rem9"], r["m"], r["target_T"]) for r in data["resolved_orbits"]]
    print(f"=== Solving {len(jobs)} Peres-33 p7+k orbits at G=I_3/3 via supp(mu) on 2 cores ===", flush=True)
    with Pool(2) as pool:
        results = dict((tuple(t), res) for t, res in pool.map(_solve_one, jobs))

    for r in data["resolved_orbits"]:
        res = results[tuple(r["tuple"])]
        r["at_I"] = res
        r["alarm"] = (not res["excluded"]) or (r["nonmax_excluded"] < r["nonmax_probed"])

    data["n_excluded_all"] = sum(1 for r in data["resolved_orbits"] if not r["alarm"])
    data["n_alarms"] = sum(1 for r in data["resolved_orbits"] if r["alarm"])
    data["followup_at_I_sec"] = round(time.time() - t0, 2)
    p.write_text(json.dumps(data, indent=2) + "\n", encoding="utf-8")
    print(f"DONE {p.name}: {data['n_excluded_all']}/{data['n_orbits']} excluded, alarms={data['n_alarms']} ({data['followup_at_I_sec']}s)", flush=True)


if __name__ == "__main__":
    main()
