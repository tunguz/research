#!/usr/bin/env python3
"""Resolve the 2 `a44=True` sampled (comp=False) rows from `b6_extensions_sweep_r8w2.json`:
  1. `b6+tet0+p7_10+11+12+13` (m=11, target_44=4, lp=4.8588 on 2600 sample)
  2. `p7+tet0+b2`             (m=9,  target_44=4, target_48_real=5, lp=5.9344 on 2600 sample)
Uses supp(mu) dual-support CG on a large balanced word set (valid lower bound on full
word set by monotonicity!) + MILP check + 6 extreme non-max states.
"""
import itertools
import json
import math
import os
import random
import sys
import time
from pathlib import Path

for _v in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "VECLIB_MAXIMUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[_v] = "1"

import numpy as np

M6 = Path(__file__).resolve().parent
ROOT = M6.parents[1]
for _p in (
    str(ROOT / "round8" / "hunt_alg_povm"),
    str(ROOT / "round5" / "proj13"),
    str(ROOT / "round5" / "lib8to11"),
    str(ROOT / "round4" / "lib8to11"),
    str(ROOT / "search"),
):
    if _p not in sys.path:
        sys.path.insert(0, _p)

import engine as E  # noqa: E402
import hunt_algebraic_games as HAG  # noqa: E402
import povm_core_r8 as PC  # noqa: E402
import cover as COV  # noqa: E402

S2 = math.sqrt(2.0)


def nrm(v):
    a = np.asarray(v, dtype=float)
    return a / np.linalg.norm(a)


def build_peres33():
    raw = []
    for p in set(itertools.permutations([1, 0, 0])): raw.append(p)
    for sg in (1, -1):
        for p in set(itertools.permutations([1, sg, 0])): raw.append(p)
        for p in set(itertools.permutations([0, 1, sg * S2])): raw.append(p)
    for sg1 in (1, -1):
        for sg2 in (1, -1):
            for p in set(itertools.permutations([1, sg1, sg2 * S2])): raw.append(p)
    V = HAG.dedup_rays(raw)
    bs, _, _, _ = HAG.bases_from_rays(V)
    return V, bs


def resolve_one(label, s_vecs, m, K=4, seed=42):
    t0 = time.time()
    dv, sr = PC.dedup_setting_rays(s_vecs, tol=1e-8)
    # Build up to 8000 exact or 6000 uniform sample (strictly valid LB subset by monotonicity!)
    MC = PC.build_mc_r8(dv, sr, max_exact=8000, n_sample=6000, seed=seed)
    i3 = np.eye(3, dtype=complex) / 3.0
    cone = PC.make_cone_safe(MC, G=i3)
    pm = MC.proj_masks(include_type_iii=False)
    gc = PC.greedy_nonproj_cols(MC, cone, n_cols=80, seed=seed)
    cols = PC.maximal_masks(list(pm) + list(gc))
    cov = 0
    for c in cols: cov |= c
    unc = MC.ALL & ~cov
    while unc:
        lb = unc & -unc; cols.append(lb); unc ^= lb
    val, mu = E.lp_dual_highs(cols, MC.nw)
    cg_w = PC.run_cg_rigorous(
        MC, cone, init_cols=cols, seed_proj=False, seed_greedy=0,
        stop_lb=K + 0.02, seconds=22.0, max_iter=35, node_budget=10000, multi_col=6, return_cols=True,
    )
    print(f"  [{label}] m={m} nw={MC.nw}/{MC.total_min_raysets} (comp={MC.is_complete}) "
          f"init_lp={val:.4f} warm_lp={cg_w['lp_restricted']:.4f} warm_lb={cg_w['best_lb']:.4f}", flush=True)

    # Check MILP upper bound on harvested cols just in case a < 45 or < 49 real game appears!
    kv = None
    if MC.is_complete:
        kv, _ = COV.milp_min_cover(cg_w["cols"], MC.nw, time_limit=10.0)

    res_I = None
    if float(cg_w["best_lb"]) > K + 1e-6:
        res_I = {"excluded": True, "method": "cg_farley_lb", "best_lb": round(float(cg_w["best_lb"]), 6),
                 "lp": round(float(cg_w["lp_restricted"]), 6)}
    else:
        mu1 = np.asarray(mu, float)
        mu2 = np.asarray(cg_w["best_mu_vec"], float) if cg_w.get("best_mu_vec") is not None else mu1
        p1 = [int(i) for i in np.where(mu1 > 1e-8)[0]]
        p2 = [int(i) for i in np.where(mu2 > 1e-8)[0]]
        p1.sort(key=lambda w: -mu1[w]); p2.sort(key=lambda w: -mu2[w])
        comb = list(dict.fromkeys(p2[:150] + p1[:150]))
        for pname, pidx in [("mu2", p2[:150]), ("mu_comb", comb), ("mu1", p1[:150])]:
            if len(pidx) < 5: continue
            MCs = E.MinConfig(dv, sr, rset_masks=[MC.rset_masks[w] for w in pidx], is_complete=False, tol=1e-9)
            cs = PC.make_cone_safe(MCs, G=i3)
            cgs = PC.run_cg_rigorous(MCs, cs, seed_proj=True, seed_greedy=20, stop_lb=K + 0.02,
                                     seconds=30.0, max_iter=120, node_budget=30000, multi_col=6)
            lbs = float(cgs["best_lb"])
            print(f"    [{label} {pname} |S|={len(pidx)}] sub-CG lb={lbs:.6f} lp={cgs['lp_restricted']}", flush=True)
            if lbs > K + 1e-6:
                res_I = {"excluded": True, "method": "cg_farley_lb_dual_support_subset",
                         "pool": pname, "pool_size": len(pidx),
                         "best_lb": round(lbs, 6), "lp_sub": round(float(cgs["lp_restricted"]), 6),
                         "iters": int(cgs["iters"])}
                break
        if res_I is None:
            res_I = {"excluded": False, "method": "unresolved", "warm_lb": round(float(cg_w["best_lb"]), 6),
                     "warm_lp": round(float(cg_w["lp_restricted"]), 6)}

    # Non-max check (note: on sampled MC this is an outer approx of W, still test extreme vertices!)
    wst, gs = PC.sample_extreme_W(MC, n_dirs=4, seed=seed + 100)
    nm_rows = []
    for gi, Gv in enumerate(gs):
        dI = float(np.linalg.norm(Gv - i3, "fro"))
        sg = PC.screen_state_povm(MC, K, G=Gv, cg_sec=5.0, escalate_sec=15.0, seed=seed + 200 + gi)
        nm_rows.append({"dI": round(dI, 5), "method": sg["method"], "excluded": bool(sg["excluded"]),
                        "best_lb": (None if sg["best_lb"] is None else round(float(sg["best_lb"]), 5))})
    nm_ok = all(x["excluded"] for x in nm_rows)
    return {
        "label": label, "m": m, "target_44": K,
        "nr": MC.nr, "nl": MC.nl, "nw_pool": MC.nw, "total_min_raysets": MC.total_min_raysets,
        "comp": MC.is_complete, "at_I": res_I, "milp_ub": kv,
        "nm_probed": len(nm_rows), "nm_excluded": sum(1 for x in nm_rows if x["excluded"]),
        "nm_rows": nm_rows, "alarm_44": (not res_I["excluded"]) or (not nm_ok),
        "sec": round(time.time() - t0, 2),
    }


def main():
    V, bs = build_peres33()
    def onb(bi): return [V[r] for r in bs[bi]]
    wcert = json.loads((ROOT / "round8" / "hunt_alg_povm" / "certs" / "peres33_7x7_real_game_r8.json").read_text())
    def z2f(v): return nrm([c[0] + c[1] * S2 for c in v])
    b6 = [[z2f(v) for v in s] for s in wcert["bob_z2"][:6]]
    tet0 = [z2f(v) for v in wcert["bob_z2"][6]]
    p7 = [onb(bi) for bi in [0, 10, 11, 12, 13, 14, 15]]

    # Also test exact 12-word subset of b6+tet0 inside b6+tet0+p7_10+11+12+13? Wait: resolve_one uses supp(mu)!
    # Check p7+tet0+b2 (m=9) against BOTH K=4 (36<=44) and check warm_lp vs K=5 (45<=48)!
    r1 = resolve_one("b6+tet0+p7_10+11+12+13", b6 + [tet0, onb(10), onb(11), onb(12), onb(13)], 11, K=4, seed=71)
    r2 = resolve_one("p7+tet0+b2", p7 + [tet0, onb(2)], 9, K=4, seed=72)
    out = {"resolved": [r1, r2], "n_alarms_44": sum(1 for r in (r1, r2) if r["alarm_44"])}
    p = M6 / "results" / "b6_extensions_sweep_r8w2.json"
    d = json.loads(p.read_text(encoding="utf-8"))
    d["escalated_2_raw_alarms"] = out["resolved"]
    d["final_unresolved_alarms_44"] = out["n_alarms_44"]
    p.write_text(json.dumps(d, indent=2) + "\n", encoding="utf-8")
    print(f"RESOLVED 2 raw alarms -> final_unresolved_alarms_44={out['n_alarms_44']}", flush=True)
    for r in (r1, r2):
        print(" ", r["label"], "at_I=", r["at_I"], "nm=", r["nm_excluded"], "/", r["nm_probed"], "alarm=", r["alarm_44"], flush=True)


if __name__ == "__main__":
    main()
