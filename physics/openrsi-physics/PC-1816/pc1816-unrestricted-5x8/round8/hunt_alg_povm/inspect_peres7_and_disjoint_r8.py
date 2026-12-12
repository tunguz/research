#!/usr/bin/env python3
"""Round 8 targeted deep dive:
  1. Exact non-projective POVM analysis of the standout O(3,Z)-invariant `Peres-33`
     7-basis tuple `[0, 10, 11, 12, 13, 14, 15]` (`21` distinct rays, `85` lines,
     `49` lines with inc >= 3, projective LP = 9.0 -> non-projective lp_r = 7.0!):
     check exact LP*, integral MILP (does an all-real 7x7=49 game exist?!),
     explicit steered POVM effects, and its `m = 8, 9, 10, 11` extensions inside
     `Peres-33` (`16b`), `sqrt2_real_ext` (`38b`), and `Peres-57` (`40b`), plus
     reversed `Peres-33 [1..9]` (`m = 9`).
  2. Dedicated DISJOINT / NEAR-DISJOINT (`nr == 3m` and `nr == 3m - 1`) live-W
     arbitrary-POVM sweep across all major Priority #1/#2/#4 libraries (plus
     `Real 5x11`'s exact `m = 5` bases & all `21` `m = 6` extensions in `real2`!).
     Since ray-sharing heavily forces W = empty (`4,955 / 4,980` tuples in P1/P2),
     restricting to disjoint/near-disjoint bases maximizes live-W yield!

Concurrency capped at <= 6 processes. Writes:
  - `results/peres7_and_disjoint_r8.json`
  - `results/peres7_and_disjoint_r8.jsonl`
"""
import argparse
import itertools
import json
import math
import os
import random
import sys
import time
from collections import Counter
from multiprocessing import Pool
from pathlib import Path

for _v in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "VECLIB_MAXIMUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[_v] = "1"

import numpy as np

R8 = Path(__file__).resolve().parent
ROOT = R8.parents[1]
sys.path.insert(0, str(R8))
sys.path.insert(0, str(ROOT / "round5" / "proj13"))

import povm_core_r8 as PC  # noqa: E402
import engine as E  # noqa: E402
import hunt_algebraic_games as HAG  # noqa: E402
from cover import milp_min_cover  # noqa: E402


def build_peres33():
    s2 = math.sqrt(2.0)
    raw = []
    for p in set(itertools.permutations([1, 0, 0])): raw.append(p)
    for sg in (1, -1):
        for p in set(itertools.permutations([1, sg, 0])): raw.append(p)
        for p in set(itertools.permutations([0, 1, sg * s2])): raw.append(p)
    for sg1 in (1, -1):
        for sg2 in (1, -1):
            for p in set(itertools.permutations([1, sg1, sg2 * s2])): raw.append(p)
    V = HAG.dedup_rays(raw)
    bs, _, _, _ = HAG.bases_from_rays(V)
    assert len(V) == 33 and len(bs) == 16
    return V, bs


def orth_pair_complete(V, tol=1e-8, max_rays=300):
    raw = list(V)
    G = np.abs(V @ V.conj().T)
    for i in range(len(V)):
        for j in range(i + 1, len(V)):
            if G[i, j] < tol:
                c = np.cross(V[i].conj(), V[j].conj())
                nm = np.linalg.norm(c)
                if nm > 1e-8:
                    raw.append(c / nm)
                    if len(raw) > max_rays * 6:
                        break
    return HAG.dedup_rays(raw, tol=tol)[:max_rays]


def sample_disjoint_tuples(bases, m, n_want, max_shared=0, seed=0):
    """Sample distinct m-tuples of bases whose union has >= 3*m - max_shared rays."""
    rng = random.Random(seed)
    nb = len(bases)
    bsets = [set(b) for b in bases]
    # Fast greedy random builder
    out = []; seen = set()
    b_idx = list(range(nb))
    for _ in range(n_want * 120):
        if len(out) >= n_want:
            break
        rng.shuffle(b_idx)
        chosen = []
        used = set()
        sh = 0
        for bi in b_idx:
            ov = len(used & bsets[bi])
            if sh + ov <= max_shared:
                chosen.append(bi); used |= bsets[bi]; sh += ov
                if len(chosen) == m:
                    break
        if len(chosen) == m:
            t = tuple(sorted(chosen))
            if t not in seen:
                seen.add(t); out.append(t)
    return out


def analyze_peres7_record():
    """Deep exact-LP + MILP + effect extraction on Peres-33 [0,10,11,12,13,14,15]."""
    t0 = time.time()
    Vp, bp = build_peres33()
    tup7 = [0, 10, 11, 12, 13, 14, 15]
    sv = [[Vp[r] for r in bp[bi]] for bi in tup7]
    dv, sr = PC.dedup_setting_rays(sv, tol=1e-8)
    MC = PC.build_mc_r8(dv, sr)
    assert MC.is_complete and MC.nw == 2187 and MC.nr == 21 and MC.nl == 85
    cone = PC.make_cone_safe(MC)
    proj_u, proj_nc = PC.check_proj_only_uncovered(MC)
    pm = MC.proj_masks(include_type_iii=True)
    proj_lp = float(E.lp_dual_highs(pm, MC.nw)[0]) if proj_u == 0 else None
    proj_milp = int(milp_min_cover(pm, MC.nw, time_limit=15.0)[0]) if proj_u == 0 else None

    # Full general-POVM CG (including planar trine/4o seeds from upgraded greedy_nonproj_cols!)
    rc = PC.run_cg_rigorous(MC, cone, seed_proj=True, seed_greedy=36,
                            stop_lb=None, seconds=55.0, max_iter=200,
                            node_budget=60000, multi_col=5, mu_cut=1e-9, return_cols=True)
    cols = rc["cols"]
    k_milp, chosen = milp_min_cover(cols, MC.nw, time_limit=25.0)
    povm_details = []
    if chosen:
        cov_check = 0
        for ci, cm in enumerate(chosen):
            cov_check |= cm
            ex = PC.extract_povm_effects(cone, E.col_elig(MC, cm))
            if ex:
                povm_details.append({
                    "setting": ci, "covered_words": cm.bit_count(),
                    "n_outcomes": ex["n_outcomes"], "comp_err": ex["comp_err"],
                    "effects": [
                        {"w": round(w, 10), "kind": kd, "gid": gi,
                         "v": [round(float(x.real), 10) for x in v]}
                        for w, v, kd, gi in ex["effects"]
                    ],
                })
        assert (cov_check & MC.ALL) == MC.ALL
    # Also run kpart refutation at K=6!
    sr_i = PC.screen_state_povm(MC, target_T=6, G=None, cg_sec=10.0, escalate_sec=15.0)
    # Show the 7 bases in rounded float coordinates
    b_coords = [[[round(float(x.real), 10) for x in Vp[r]] for r in bp[bi]] for bi in tup7]
    res = {
        "tuple": tup7, "m": 7, "nr": MC.nr, "nl": MC.nl, "nw": MC.nw, "comp": MC.is_complete,
        "inc_hist": PC.line_inc_stats(MC)[2],
        "proj_only_uncovered": proj_u, "proj_only_cols": proj_nc,
        "proj_only_lp": (None if proj_lp is None else round(proj_lp, 6)),
        "proj_only_milp": proj_milp,
        "povm_cg_lp_restricted": round(rc["lp_restricted"], 8),
        "povm_cg_best_lb": round(rc["best_lb"], 8),
        "povm_cg_complete": rc["complete"],
        "povm_cg_iters": rc["iters"], "povm_cg_n_cols": len(cols),
        "povm_milp_integral": (None if k_milp is None else int(k_milp)),
        "povm_product": (None if k_milp is None else int(7 * k_milp)),
        "povm_outcome_counts": sorted(p["n_outcomes"] for p in povm_details),
        "k6_refuted_at_I": sr_i["excluded"],
        "k6_method": sr_i["method"],
        "k6_S_len": sr_i.get("kpart_S_len"),
        "k6_nodes": sr_i.get("kpart_nodes"),
        "bases_float": b_coords,
        "povm_witness_numerical": povm_details,
        "sec": round(time.time() - t0, 3),
    }
    print(f"[PERES-33 7-BASIS] proj_u={proj_u} proj_lp={proj_lp} proj_milp={proj_milp} | "
          f"POVM CG lp={rc['lp_restricted']:.6f} lb={rc['best_lb']:.6f} comp={rc['complete']} "
          f"MILP={k_milp} (prod={res['povm_product']}) outcomes={res['povm_outcome_counts']} "
          f"K6_refuted={sr_i['excluded']} ({res['sec']}s)", flush=True)
    return res


def _eval_task(task):
    fam, m, tgt, label, s_vecs, cg_sec, always_cg, nm_dirs, seed = task
    dv, sr = PC.dedup_setting_rays(s_vecs, tol=1e-8)
    r = PC.screen_config_full(
        dv, sr, target_T=tgt, max_exact=8500, cg_sec=cg_sec,
        always_cg=always_cg, probe_nonmax=nm_dirs, seed=seed, escalate_sec=18.0,
    )
    r.update({"family": fam, "label": label})
    if not r["alarm"]:
        r["nonmax_details"] = [
            {k: x[k] for k in ("method", "excluded", "alarm", "best_lb", "dist_I", "eig", "clique_size", "kpart_refuted") if k in x}
            for x in r["nonmax_details"]
        ]
    return r


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--procs", type=int, default=6)
    args = ap.parse_args()
    assert 1 <= args.procs <= 6
    t0 = time.time()

    # 1. Deep dive on Peres-33 [0,10,11,12,13,14,15]!
    p7 = analyze_peres7_record()

    # 2. Build Peres-33 m=8,9,10,11 supersets of [0,10..15] + reversed [1..9] + disjoint-base sweeps!
    Vp, bp = build_peres33()
    tup7 = [0, 10, 11, 12, 13, 14, 15]
    rem9 = [i for i in range(16) if i not in tup7]
    rng = random.Random(20261210)
    tasks = []

    # Peres-33 supersets of [0,10..15] at m=8 (all 9), m=9 (all 36), m=10 (30), m=11 (30) + reversed [1..9]!
    for b in rem9:
        t = sorted(tup7 + [b])
        tasks.append(("Peres33_ext_of_p7", 8, 5, f"p7+{b}", [Vp[list(bp[i])] for i in t], 8.0, True, 4, 100 + b))
    for pair in itertools.combinations(rem9, 2):
        t = sorted(tup7 + list(pair))
        tasks.append(("Peres33_ext_of_p7", 9, 4, f"p7+{list(pair)}", [Vp[list(bp[i])] for i in t], 6.0, False, 0, 200 + pair[0]*10 + pair[1]))
    for tri in rng.sample(list(itertools.combinations(rem9, 3)), 28):
        t = sorted(tup7 + list(tri))
        tasks.append(("Peres33_ext_of_p7", 10, 4, f"p7+{list(tri)}", [Vp[list(bp[i])] for i in t], 6.0, False, 0, 400 + len(tasks)))
    for qd in rng.sample(list(itertools.combinations(rem9, 4)), 28):
        t = sorted(tup7 + list(qd))
        tasks.append(("Peres33_ext_of_p7", 11, 4, f"p7+{list(qd)}", [Vp[list(bp[i])] for i in t], 6.0, False, 0, 600 + len(tasks)))
    # Reversed Peres-33 [1..9] (m=9, T=4) and [0..9] (m=10, T=4)
    tasks.append(("Peres33_rev9", 9, 4, "b1..9", [Vp[list(bp[i])] for i in rem9], 12.0, True, 8, 701))
    tasks.append(("Peres33_rev9", 10, 4, "b0..9", [Vp[list(bp[i])] for i in [0] + rem9], 12.0, True, 8, 702))

    # Extensions of Peres-33 p7 inside sqrt2_real_ext (38b) at m=8 (ALL 31 extra bases!)
    s2 = math.sqrt(2.0)
    V_s2e, b_s2e, _, _, _ = HAG.build_alphabet_library([0, 1, -1, s2, -s2, 2, -2])
    p7_vecs = [Vp[list(bp[i])] for i in tup7]
    def _same_b(B1, B2):
        ov = np.abs(B1 @ B2.conj().T)
        return bool(np.all(np.max(ov, axis=1) > 1 - 1e-8))
    s2e_extra = [bi for bi in range(len(b_s2e)) if not any(_same_b(V_s2e[list(b_s2e[bi])], B0) for B0 in p7_vecs)]
    for bi in s2e_extra:
        tasks.append(("s2ext_p7_plus1", 8, 5, f"p7+s2e_{bi}", p7_vecs + [V_s2e[list(b_s2e[bi])]], 8.0, True, 2, 800 + bi))
    # Also 30 random m=9 extensions of p7 in sqrt2_real_ext
    for pair in rng.sample(list(itertools.combinations(s2e_extra, 2)), 30):
        tasks.append(("s2ext_p7_plus2", 9, 4, f"p7+s2e_{list(pair)}",
                      p7_vecs + [V_s2e[list(b_s2e[pair[0]])], V_s2e[list(b_s2e[pair[1]])]], 6.0, False, 0, 900 + len(tasks)))

    # Real 5x11 exact Alice-5 + ALL 21 m=6 extensions in real2 (49v/26b) + 25 m=7 extensions!
    rg = json.loads((ROOT / "followup" / "real-analogue-game.json").read_text())
    r5a = [np.array([o["vector"] for o in s], dtype=complex) for s in rg["alice"]]
    r5a = [B / np.linalg.norm(B, axis=1, keepdims=True) for B in r5a]
    V_r2, b_r2, _, _, _ = HAG.build_alphabet_library([0, 1, -1, 2, -2])
    tasks.append(("real5x11_ext", 5, 8, "alice5", r5a, 12.0, True, 8, 1000))
    r2_extra = [bi for bi in range(26) if not any(_same_b(V_r2[list(b_r2[bi])], B0) for B0 in r5a)]
    for bi in r2_extra:
        tasks.append(("real5x11_ext", 6, 7, f"alice5+r2_{bi}", r5a + [V_r2[list(b_r2[bi])]], 8.0, True, 4, 1010 + bi))
    for pair in rng.sample(list(itertools.combinations(r2_extra, 2)), 25):
        tasks.append(("real5x11_ext", 7, 6, f"alice5+r2_{list(pair)}",
                      r5a + [V_r2[list(b_r2[pair[0]])], V_r2[list(b_r2[pair[1]])]], 6.0, False, 0, 1100 + len(tasks)))

    # Dedicated DISJOINT-BASE (nr == 3m) & 1-SHARED (nr == 3m - 1) sweeps across key libraries!
    phi = (1.0 + math.sqrt(5.0)) / 2.0
    s3 = math.sqrt(3.0)
    V_p57 = orth_pair_complete(Vp, max_rays=100)
    b_p57, _, _, _ = HAG.bases_from_rays(V_p57)
    ck31_int = [
        (0,0,1),(0,1,-2),(0,1,-1),(0,1,0),(0,1,1),(0,1,2),(0,2,-1),(0,2,1),
        (1,-2,-1),(1,-2,0),(1,-2,1),(1,-1,-2),(1,-1,-1),(1,-1,0),(1,-1,1),(1,-1,2),
        (1,0,-2),(1,0,-1),(1,0,0),(1,0,1),(1,0,2),(1,1,-2),(1,1,-1),(1,1,0),
        (1,1,1),(1,1,2),(2,0,-1),(2,0,1),(2,1,-1),(2,1,0),(2,1,1),
    ]
    V_ck = HAG.dedup_rays(ck31_int); b_ck, _, _, _ = HAG.bases_from_rays(V_ck)
    V_ckc = orth_pair_complete(V_ck, max_rays=100); b_ckc, _, _, _ = HAG.bases_from_rays(V_ckc)
    V_s2c, b_s2c, _, _, _ = HAG.build_alphabet_library([0, 1, -1, 1j, -1j, s2, -s2, 1j*s2, -1j*s2])
    V_s3r, b_s3r, _, _, _ = HAG.build_alphabet_library([0, 1, -1, s3, -s3, 2, -2])
    V_pr, b_pr, _, _, _ = HAG.build_alphabet_library([0, 1, -1, phi, -phi, phi-1, -(phi-1)])
    h3_axes = [(1,0,0),(0,1,0),(0,0,1)]
    for s1 in (1,-1):
        for s2_ in (1,-1):
            for v in [(1, s1*phi, s2_*(phi-1)), (s2_*(phi-1), 1, s1*phi), (s1*phi, s2_*(phi-1), 1)]:
                h3_axes.append(v)
    for sg in (1,-1):
        h3_axes.extend([(0, 1, sg*phi), (sg*phi, 0, 1), (1, sg*phi, 0)])
        h3_axes.extend([(0, 1/phi, sg*phi), (sg*phi, 0, 1/phi), (1/phi, sg*phi, 0)])
    for s1 in (1,-1):
        for s2_ in (1,-1):
            h3_axes.append((1, s1, s2_))
    Vh3 = HAG.dedup_rays(h3_axes)
    V_h3c = HAG.dedup_rays(list(Vh3) + [np.cross(Vh3[i], Vh3[j]) for i in range(len(Vh3)) for j in range(i+1, len(Vh3)) if np.linalg.norm(np.cross(Vh3[i], Vh3[j])) > 1e-8])
    b_h3c, _, _, _ = HAG.bases_from_rays(V_h3c)
    V_u12, b_u12, _, _, _ = HAG.build_roots_library(12)
    V_u18, b_u18, _, _, _ = HAG.build_roots_library(18)
    raw_bw = [v for v in itertools.product([0, 1, -1, s2, -s2, 2, -2, 2*s2, -2*s2], repeat=3)
              if v != (0, 0, 0) and sum(x*x for x in v) <= 10.5]
    V_bw = HAG.dedup_rays(raw_bw, tol=1e-8); b_bw, _, _, _ = HAG.bases_from_rays(V_bw, tol=1e-8)

    disj_libs = [
        ("disj_sqrt2_real_ext", V_s2e, b_s2e, 55),
        ("disj_sqrt2_bub_wide", V_bw, b_bw, 45),
        ("disj_sqrt2_complex", V_s2c, b_s2c, 35),
        ("disj_Peres_57_comp", V_p57, b_p57, 45),
        ("disj_CK_31", V_ck, b_ck, 40),
        ("disj_CK31_orth_comp", V_ckc, b_ckc, 35),
        ("disj_real2_49v", V_r2, b_r2, 55),
        ("disj_sqrt3_real", V_s3r, b_s3r, 30),
        ("disj_phi_real", V_pr, b_pr, 30),
        ("disj_H3_icosa_clos", V_h3c, b_h3c, 35),
        ("disj_u12", V_u12, b_u12, 30),
        ("disj_u18", V_u18, b_u18, 25),
    ]
    for nm, V, bs, n_w in disj_libs:
        for m in (5, 6, 7):
            tups = sample_disjoint_tuples(bs, m, n_w, max_shared=0, seed=3000 + len(tasks))
            if len(tups) < n_w // 2:
                t1 = sample_disjoint_tuples(bs, m, n_w - len(tups), max_shared=1, seed=4000 + len(tasks))
                tups = list(dict.fromkeys(tups + t1))
            # Rank by special-line inc>=3 density to hit the richest live configs!
            scored = []
            for t in tups:
                sv = [V[list(bs[bi])] for bi in t]
                dv, _ = PC.dedup_setting_rays(sv, tol=1e-8)
                _, linc = E.build_generators(dv, tol=1e-8)
                g4 = sum(1 for x in linc if x.bit_count() >= 4)
                g3 = sum(1 for x in linc if x.bit_count() >= 3)
                scored.append((g4, g3, t))
            scored.sort(key=lambda x: (-x[0], -x[1]))
            keep_n = min(len(scored), max(14, n_w // 2))
            for ri, (g4, g3, t) in enumerate(scored[:keep_n]):
                tasks.append((nm, m, 44 // m, f"t{list(t)}_g4={g4}_g3={g3}",
                              [V[list(bs[bi])] for bi in t],
                              (6.0 if ri < 2 else 2.8), (ri < 2), (4 if ri == 0 else 0),
                              5000 + len(tasks)))

    print(f"=== Dispatching {len(tasks)} Peres-p7-ext + disjoint-base tasks on {args.procs} cores ===", flush=True)
    results = []; alarms = []; tr = time.time()
    jl = R8 / "results" / "peres7_and_disjoint_r8.jsonl"
    with open(jl, "w", encoding="utf-8") as jf:
        with Pool(args.procs) as pool:
            for i, r in enumerate(pool.imap_unordered(_eval_task, tasks, chunksize=3), 1):
                results.append(r); jf.write(json.dumps(r) + "\n")
                if r["alarm"]:
                    alarms.append(r)
                    print(f"  !!! ALARM !!! {r['family']} m={r['m']} {r['label']} at_I={r['at_I']} nm={r['nonmax_min_lb']}", flush=True)
                if i % 120 == 0 or i == len(tasks):
                    jf.flush()
                    print(f"  [disj/p7 progress] {i}/{len(tasks)} ({time.time()-tr:.1f}s) alarms={len(alarms)}", flush=True)

    by_fm = {}
    for r in results:
        by_fm.setdefault((r["family"], r["m"]), []).append(r)
    srows = []; tight = []
    for (fam, m), rows in sorted(by_fm.items()):
        wc = Counter(r["w_status"] for r in rows)
        lbs = [r["at_I"]["best_lb"] for r in rows if r["at_I"]["best_lb"] is not None]
        lprs = [r["at_I"]["lp_restricted"] for r in rows if r["at_I"]["lp_restricted"] is not None]
        srows.append({
            "family": fam, "m": m, "target_T": 44 // m, "tested": len(rows),
            "comp_true": sum(1 for r in rows if r["comp"]),
            "w_status_counts": dict(sorted(wc.items())),
            "min_best_lb": (round(min(lbs), 6) if lbs else None),
            "min_lp_restricted": (round(min(lprs), 6) if lprs else None),
            "nonmax_probed": sum(r["nonmax_probed"] for r in rows),
            "alarms": sum(1 for r in rows if r["alarm"]),
        })
        live = [r for r in rows if r["at_I"]["in_W"] and r["at_I"]["best_lb"] is not None]
        if live:
            br = min(live, key=lambda x: (x["at_I"]["lp_restricted"] or 999.0, x["at_I"]["best_lb"] - x["target_T"]))
            tight.append({
                "family": fam, "m": m, "T": br["target_T"], "label": br["label"],
                "nr": br["nr"], "nl": br["nl"], "nw": br["nw"], "comp": br["comp"],
                "inc3": br["n_inc_ge3"], "lb": br["at_I"]["best_lb"],
                "lpr": br["at_I"]["lp_restricted"], "meth": br["at_I"]["method"],
                "kpart": br["at_I"]["kpart_refuted"],
            })
    tight.sort(key=lambda x: ((x["lpr"] or 99.0) - x["T"], x["lb"] - x["T"]))
    out = {
        "peres33_7basis_record_check": p7,
        "total_tasks": len(results),
        "total_live_at_I": sum(1 for r in results if r["w_status"] == "live_at_I"),
        "total_dead_I_live_W": sum(1 for r in results if r["w_status"] == "dead_at_I_live_W"),
        "total_W_empty": sum(1 for r in results if r["w_status"] == "W_empty"),
        "total_comp_true": sum(1 for r in results if r["comp"]),
        "total_nonmax_probed": sum(r["nonmax_probed"] for r in results),
        "total_alarms": len(alarms),
        "alarms": alarms,
        "summary_by_family_m": srows,
        "tightest": tight[:25],
        "elapsed_sec": round(time.time() - t0, 2),
    }
    op = R8 / "results" / "peres7_and_disjoint_r8.json"
    op.write_text(json.dumps(out, indent=2) + "\n", encoding="utf-8")
    print(f"DONE peres7+disj in {out['elapsed_sec']}s: tasks={len(results)} live_I={out['total_live_at_I']} "
          f"deadI_liveW={out['total_dead_I_live_W']} W_empty={out['total_W_empty']} alarms={len(alarms)}", flush=True)
    for x in tight[:12]:
        print(f"  {x['family']:22s} m={x['m']} T={x['T']} lpr={x['lpr']} lb={x['lb']} meth={x['meth']} inc3={x['inc3']} {x['label']}", flush=True)


if __name__ == "__main__":
    main()
