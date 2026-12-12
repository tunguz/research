#!/usr/bin/env python3
"""Focused 1-core attempt to certify `mubf6_75_m7` = E57 [0,10,11,12,14,16,19]
(the best non-F7 m=7 Fourier tuple, LP=7.5, K=6 -> min >= 7 over all states)
and merge it into `certs/flagships_zsqrt3_r8.json.gz` (making Z[sqrt(-3)] 13/13 = 50/50!).

Uses `prefer_widest=True`, `max_gd=7`, `early_s=12`, `early_d=0.045`, `w_bud=28s`,
and a 340s budget on 1 CPU core.
"""
import gzip
import json
import os
import sys
import time
from pathlib import Path

for _v in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "VECLIB_MAXIMUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[_v] = "1"

import numpy as np

R8 = Path(__file__).resolve().parent
ROOT = R8.parents[1]
for _p in (
    str(R8),
    str(ROOT / "round7" / "hybrids"),
    str(ROOT / "round6" / "lib8to11"),
    str(ROOT / "round5" / "lib8to11"),
    str(ROOT / "round4" / "lib8to11"),
):
    if _p not in sys.path:
        sys.path.insert(0, _p)

import engine as E  # noqa: E402
import e57_exact_core as C  # noqa: E402
import certify_engine_r6 as R6E  # noqa: E402
import certify_4_hybrids_r7 as R7C  # noqa: E402
import certify_e57_worker as W  # noqa: E402
import sweep_e57_tier23_fast as T23  # noqa: E402


def main():
    t0 = time.time()
    G57 = C.GlobalE57()
    bt = [0, 10, 11, 12, 14, 16, 19]
    tt = []
    K = 6
    sgr = [G57.bases[b] for b in bt]
    MC, used, loc_lines, _ = W.build_setting_mc(G57, sgr, n_pool=2400, max_exact=15000, seed=911)
    cw, init_cuts, bwis, ref_G, max_span = R6E.build_tight_W_cuts_r6(
        G57, sgr, MC, w_budget=28.0, max_cuts=170, max_active=180, n_rand_harvest=40, seed=912,
    )
    print(f"mubf6_75_m7: init_cuts={len(init_cuts)} max_span={max_span:.5f} ({time.time()-t0:.1f}s)", flush=True)
    F_hi = list(R7C.VORONOI_CANDS[0])
    stab_sz, raw_scuts = T23.compute_stabilizer_voronoi(G57, sgr, F_hi, max_sym=48)
    best_sp = 1e9
    for F_try in R7C.VORONOI_CANDS:
        _, sc_try = T23.compute_stabilizer_voronoi(G57, sgr, F_try, max_sym=48)
        sp_try, _, _ = R6E.widest_pair_in_box([c[1] for c in init_cuts] + [s[2] for s in sc_try])
        if sp_try < best_sp:
            best_sp = sp_try; F_hi = list(F_try); raw_scuts = sc_try
    print(f"  stab_sz={stab_sz} n_scuts={len(raw_scuts)} voronoi_span={best_sp:.5f}", flush=True)

    ctx = R6E.SharedOrbitContext(G57, sgr, MC, used, loc_lines, init_cuts, raw_scuts, K)
    if bwis:
        ctx.add_hot_words(bwis[:90], max_seed_act=60)
    i3 = np.eye(3, dtype=complex) / 3.0
    if E.check_in_W(MC, i3, tol=1e-9)[0]:
        ctx.register_w_witness(i3)
    stats = {"t0": t0, "leaves": 0, "empty_leaves": 0, "clique_leaves": 0, "tree_leaves": 0,
             "g_splits": 0, "max_g_depth": 0, "collapsed": 0, "dfs_nodes": 0}
    spec, tnode = R7C.solve_box_r7(
        ctx, (), (), 0, 7, 30, 18000, 26.0, t0 + 340.0, stats,
        seed=913, ref_G_hint=i3, label="mubf6_75",
        early_s=12, early_d=0.045, prefer_widest=True,
    )
    sec = round(time.time() - t0, 2)
    if tnode is None and not (isinstance(spec, dict) or (isinstance(spec, tuple) and spec[0] == "ROOT_CLIQUE")):
        print(f"UNRESOLVED mubf6_75_m7 in {sec}s (leaves={stats['leaves']}, g_splits={stats['g_splits']})", flush=True)
        return

    if isinstance(spec, dict) and spec.get("type") == "empty_W":
        cobj = spec; info = {"tag": "mubf6_75_m7", "bases": bt, "titov": tt, "orbit_size": 3, "m": 7, "K": 6, "tier": "empty_W", "n_cuts": len(spec["cuts"]), "sec": sec}
    elif isinstance(spec, tuple) and spec[0] == "ROOT_CLIQUE":
        cobj, nc, ns = R6E._compact_root_clique(ctx, spec[1], spec[2])
        if ns: cobj["voronoi_F"] = list(F_hi)
        info = {"tag": "mubf6_75_m7", "bases": bt, "titov": tt, "orbit_size": 3, "m": 7, "K": 6, "tier": "clique", "n_cuts": nc, "n_sym": ns, "sec": sec}
    else:
        cobj, n_nodes, n_G, nc, ns, npr = R6E._compact_tree_output(ctx, tnode)
        if ns: cobj["voronoi_F"] = list(F_hi)
        info = {"tag": "mubf6_75_m7", "bases": bt, "titov": tt, "orbit_size": 3, "m": 7, "K": 6, "tier": "tree", "nodes": n_nodes, "nG": n_G, "n_cuts": nc, "n_sym": ns, "n_prunes": npr, "max_gd": stats["max_g_depth"], "sec": sec}

    bp = R8 / "certs" / "flagships_zsqrt3_r8.json.gz"
    bundle = json.loads(gzip.decompress(bp.read_bytes()).decode("utf-8"))
    ents = [e for e in bundle["entries"] if not (e["bases"] == bt and e["titov"] == tt)]
    ents.append({"tag": "mubf6_75_m7", "bases": bt, "titov": tt, "orbit_size": 3, "K": 6, "proof": cobj})
    ents.sort(key=lambda e: (e["tag"], e["bases"], e["titov"]))
    buf = gzip.compress(json.dumps({"kind": "e57_titov_hybrid_bundle_zsqrt3", "entries": ents},
                                   separators=(",", ":")).encode("utf-8"), compresslevel=9)
    bp.write_bytes(buf)
    print(f"MERGED mubf6_75_m7 INTO {bp.name}: {len(ents)}/13 orbits, {len(buf):,} B | {info}", flush=True)

    lp = R8 / "results" / "certify_flagships_r8.json"
    if lp.exists():
        log = json.loads(lp.read_text(encoding="utf-8"))
        es = [x for x in log.get("zsqrt3", {}).get("entries", []) if x.get("tag") != "mubf6_75_m7"]
        es.append(info)
        log["zsqrt3"]["entries"] = es
        log["zsqrt3"]["ok"] = len(ents)
        log["zsqrt3"]["gz_bytes"] = len(buf)
        lp.write_text(json.dumps(log, indent=2) + "\n", encoding="utf-8")


if __name__ == "__main__":
    main()
