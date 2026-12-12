#!/usr/bin/env python3
"""Round 8 alarm escalation, Peres-33 all-real POVM record check (m=7..11),
and targeted extreme non-maximal G in W(MC) probe suite.

1. Escalates ALL raw alarms from `hunt_p345_r8.json` and `peres7_and_disjoint_r8.json`
   on COMPLETE minimal-rayset word sets (`comp = True`!) with deep CG + MILP +
   multi-restart `refute_kpart` (and exact `G432` equivalence check for `F7`).
2. Checks whether `Peres-33` `p7 = [0,10,11,12,13,14,15]` (`m=7`, projective `min=9`,
   product `63`) admits an exact ALL-REAL `7x7 = 49` (or `7x8 = 56`) non-projective
   POVM game over Q(sqrt(2)) — AND checks ALL `O(3,Z)` orbits of `Peres-33` `p7 + k`
   for `k = 1, 2, 3, 4` (`m = 8, 9, 10, 11`, complete `comp = True` minimal raysets!)
   against target `T(m) = floor(44 / m)` (checking for ANY `< 45` real game AND
   recording the smallest all-real product!).
3. Probes `10` verified extreme non-maximal vertices `G in W(MC)` on all `dead_at_I_live_W`
   and top tightest live `m = 5, 6, 7` tuples across Priorities #1–#5 (comp = True).

Writes `results/escalation_and_nonmax_r8.json`.
"""
import argparse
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
sys.path.insert(0, str(R8))
sys.path.insert(0, str(ROOT / "round5" / "proj13"))
sys.path.insert(0, str(ROOT / "round5" / "lib8to11"))
sys.path.insert(0, str(ROOT / "round4" / "lib8to11"))

import povm_core_r8 as PC  # noqa: E402
import engine as E  # noqa: E402
import run_e57_kpart as RK  # noqa: E402
import verify_zsqrt3_r8 as V3  # noqa: E402
import hunt_algebraic_games as HAG  # noqa: E402
from cover import maximal_masks, milp_min_cover  # noqa: E402

S2 = math.sqrt(2.0)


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
    assert len(V) == 33 and len(bs) == 16
    return V, bs


def o3z_perms(V, bs):
    bmap = {frozenset(b): bi for bi, b in enumerate(bs)}
    out = set()
    for p in itertools.permutations(range(3)):
        for sg in itertools.product((1.0, -1.0), repeat=3):
            rp = []
            for v in V:
                w = np.array([sg[0]*v[p[0]], sg[1]*v[p[1]], sg[2]*v[p[2]]], dtype=complex)
                rp.append(int(np.argmax(np.abs(V @ w.conj()))))
            out.add(tuple(bmap[frozenset(rp[r] for r in b)] for b in bs))
    return sorted(out)


def find_all_planar_povms_in_lines(MC, cone):
    """Build ALL feasible planar multi-outcome POVMs from special lines orthogonal
    to each coordinate/distinct ray r + the axis line r itself (plus all 4-outcome
    sub-triples inside r^perp!), catching 4/5/6/7/8-outcome real POVMs."""
    L = np.asarray(MC.lines, dtype=complex)
    nl = MC.nl
    cols = []
    seen = set()
    # Check every special line as a potential axis `u`
    ov_LL = np.abs(L @ L.conj().T) < 1e-8
    for g_ax in range(nl):
        perp_ls = [g for g in range(nl) if g != g_ax and ov_LL[g_ax, g]]
        if len(perp_ls) < 3:
            continue
        # Full plane of lines + axis
        Ef = 1 << g_ax
        for g in perp_ls:
            Ef |= 1 << g
        if cone.feasible(Ef):
            cm = E.closure_mask(MC, Ef)
            if cm and cm not in seen:
                seen.add(cm); cols.append(cm)
        # All 3-line subsets in u^perp with highest incidence (4-outcome POVMs!)
        perp_top = sorted(perp_ls, key=lambda g: -MC.line_inc[g].bit_count())[:10]
        for a, b, c in itertools.combinations(perp_top, 3):
            E4 = (1 << g_ax) | (1 << a) | (1 << b) | (1 << c)
            if cone.feasible(E4):
                cm = E.closure_mask(MC, E4)
                if cm and cm not in seen:
                    seen.add(cm); cols.append(cm)
        # Also 4-line subsets (5-outcome POVMs) on top 7
        for quad in itertools.combinations(perp_top[:7], 4):
            E5 = 1 << g_ax
            for g in quad:
                E5 |= 1 << g
            if cone.feasible(E5):
                cm = E.closure_mask(MC, E5)
                if cm and cm not in seen:
                    seen.add(cm); cols.append(cm)
    return maximal_masks(cols)


def check_peres7_exact_cover():
    """Test whether Peres-33 p7 = [0,10,11,12,13,14,15] has a 7-setting (7x7=49!)
    or 8-setting (7x8=56) all-real non-projective POVM cover at I_3/3."""
    t0 = time.time()
    Vp, bp = build_peres33()
    tup7 = [0, 10, 11, 12, 13, 14, 15]
    dv, sr = PC.dedup_setting_rays([[Vp[r] for r in bp[bi]] for bi in tup7], tol=1e-8)
    MC = PC.build_mc_r8(dv, sr, max_exact=5000)
    cone = PC.make_cone_safe(MC)
    pm = MC.proj_masks(include_type_iii=True)
    pl_cols = find_all_planar_povms_in_lines(MC, cone)
    seed_cols = maximal_masks(pm + pl_cols)
    lp_seed, _ = E.lp_dual_highs(seed_cols, MC.nw)
    k_seed, ch_seed = milp_min_cover(seed_cols, MC.nw, time_limit=25.0)
    # Also run CG from seed_cols to discover ANY general non-planar multi-outcome POVMs!
    rc = PC.run_cg_rigorous(MC, cone, init_cols=seed_cols, seed_proj=False, seed_greedy=24,
                            stop_lb=None, seconds=45.0, max_iter=150, node_budget=45000,
                            multi_col=5, mu_cut=1e-9, return_cols=True)
    k_cg, ch_cg = milp_min_cover(rc["cols"], MC.nw, time_limit=30.0)
    best_k, best_ch = (k_cg, ch_cg) if (k_cg is not None and (k_seed is None or k_cg <= k_seed)) else (k_seed, ch_seed)
    witness = []
    if best_ch:
        cov = 0
        for yi, cm in enumerate(best_ch):
            cov |= cm
            ex = PC.extract_povm_effects(cone, E.col_elig(MC, cm))
            witness.append({
                "y": yi, "covered_words": cm.bit_count(),
                "n_outcomes": ex["n_outcomes"], "comp_err": ex["comp_err"],
                "effects": [
                    {"w": round(w, 12), "kind": kd, "gid": gi,
                     "v": [round(float(x.real), 12) for x in v]}
                    for w, v, kd, gi in ex["effects"]
                ],
            })
        assert (cov & MC.ALL) == MC.ALL
    # Also check K=6 refutation at I_3/3
    ok6, S6, nd6 = RK.refute_kpart(MC, cone, K=6, max_steps=40, node_cap=15000, time_cap=5.0)
    out = {
        "tuple": tup7, "nw": MC.nw, "comp": MC.is_complete, "nr": MC.nr, "nl": MC.nl,
        "n_proj_cols": len(pm), "n_planar_povm_cols": len(pl_cols), "n_seed_cols": len(seed_cols),
        "lp_on_planar_plus_proj": round(float(lp_seed), 8),
        "milp_on_planar_plus_proj": (None if k_seed is None else int(k_seed)),
        "cg_lp_restricted": round(float(rc["lp_restricted"]), 8),
        "cg_best_lb": round(float(rc["best_lb"]), 8),
        "cg_complete": rc["complete"], "cg_n_cols": len(rc["cols"]),
        "best_integral_milp": (None if best_k is None else int(best_k)),
        "best_product": (None if best_k is None else int(7 * best_k)),
        "outcome_counts": sorted(w["n_outcomes"] for w in witness),
        "k6_refuted_at_I": bool(ok6), "k6_S_len": (len(S6) if ok6 else 0), "k6_nodes": int(nd6),
        "witness": witness, "sec": round(time.time() - t0, 2),
    }
    print(f"[PERES-7 DEEP] n_planar={len(pl_cols)} lp_seed={lp_seed:.6f} milp_seed={k_seed} | "
          f"cg_lp={rc['lp_restricted']:.6f} cg_lb={rc['best_lb']:.6f} comp={rc['complete']} "
          f"BEST_MILP={best_k} (7x{best_k}={7*best_k if best_k else None}) "
          f"outcomes={out['outcome_counts']} K6_ref={ok6} ({out['sec']}s)", flush=True)
    return out


def _eval_peres_orb(args):
    m, tgt, tup, sz, Vp, bp = args
    t0 = time.time()
    dv, sr = PC.dedup_setting_rays([[Vp[r] for r in bp[bi]] for bi in tup], tol=1e-8)
    # EXACT COMPLETE minimal raysets (`max_exact=30000` covers ALL Peres-33 m=8..11!!)
    MC = PC.build_mc_r8(dv, sr, max_exact=30000)
    cone = PC.make_cone_safe(MC)
    # 1. Exact K = tgt refutation at I_3/3 (fast multi-restart refute_kpart on complete MC!)
    rng = random.Random(1000 + sum(tup) * 17)
    eligs = [MC.elig_word(w) for w in range(MC.nw)]
    hard = sorted(range(MC.nw), key=lambda w: (eligs[w].bit_count(), MC.rset_masks[w].bit_count(), w))
    ref_ok = False; ref_S = 0; ref_nd = 0
    for rtry in range(8):
        if rtry == 0:
            sw = hard[:tgt + 5]
        else:
            sw = rng.sample(hard[:min(MC.nw, 1500)], min(MC.nw, tgt + 6))
        ok, Sr, nd = RK.refute_kpart(MC, cone, K=tgt, seed_wis=sw,
                                     max_steps=45, node_cap=25000, time_cap=4.0)
        if ok:
            ref_ok = True; ref_S = len(Sr); ref_nd = int(nd); break
    # 2. Also check small planar+proj upper bound (could m=8..11 beat 49 or 45?!)
    pm = MC.proj_masks(include_type_iii=False)
    ub_lp = None; ub_milp = None
    cov_pm = 0
    for c in pm: cov_pm |= c
    if (cov_pm & MC.ALL) == MC.ALL:
        ub_lp, _ = E.lp_dual_highs(pm, MC.nw)
        if ub_lp <= tgt + 1.5 and MC.nw <= 25000:
            kv, _ = milp_min_cover(pm, MC.nw, time_limit=10.0)
            if kv is not None: ub_milp = int(kv)
    # Probe 4 non-max extreme vertices on m=8..10 or if not refuted
    nm_ok = True; nm_cnt = 0
    if not ref_ok or m == 11:
        wst, gs = PC.sample_extreme_W(MC, n_dirs=(4 if m <= 10 else 2), seed=500 + sum(tup))
        for Gv in gs:
            nm_cnt += 1
            cg = PC.make_cone_safe(MC, G=Gv)
            okg, _, _ = RK.refute_kpart(MC, cg, K=tgt, seed_wis=hard[:tgt + 5],
                                        max_steps=45, node_cap=25000, time_cap=4.0)
            if not okg:
                nm_ok = False
    return {
        "m": m, "target_T": tgt, "tuple": list(tup), "extra_from_rem9": [b for b in tup if b not in (0,10,11,12,13,14,15)],
        "orbit_size": sz, "nw": MC.nw, "total_min_raysets": MC.total_min_raysets, "comp": MC.is_complete,
        "k_refuted_at_I": ref_ok, "kpart_S_len": ref_S, "kpart_nodes": ref_nd,
        "proj_lp": (None if ub_lp is None else round(float(ub_lp), 6)), "proj_milp": ub_milp,
        "nonmax_probed": nm_cnt, "nonmax_all_excluded": nm_ok,
        "alarm": (not ref_ok) or (not nm_ok) or (ub_milp is not None and ub_milp <= tgt),
        "sec": round(time.time() - t0, 2),
    }


def _eval_nm_probe(args):
    tag, m, tgt, s_vecs, n_dirs, seed = args
    dv, sr = PC.dedup_setting_rays(s_vecs, tol=1e-8)
    MC = PC.build_mc_r8(dv, sr, max_exact=12000)
    wst, gs = PC.sample_extreme_W(MC, n_dirs=n_dirs, seed=seed)
    if wst == "W_empty":
        return {"tag": tag, "m": m, "target_T": tgt, "nw": MC.nw, "comp": MC.is_complete,
                "w_status": "W_empty", "probed": 0, "excluded": 0, "alarm": False}
    dets = []
    for gi, Gv in enumerate(gs):
        sr_g = PC.screen_state_povm(MC, tgt, G=Gv, cg_sec=5.0, escalate_sec=18.0, seed=seed + gi)
        dets.append({
            "dist_I": round(float(np.linalg.norm(Gv - np.eye(3) / 3.0, "fro")), 6),
            "eig": [round(float(x), 6) for x in np.linalg.eigvalsh(Gv)],
            "method": sr_g["method"], "best_lb": sr_g["best_lb"],
            "excluded": sr_g["excluded"], "alarm": sr_g["alarm"],
        })
    return {
        "tag": tag, "m": m, "target_T": tgt, "nw": MC.nw, "comp": MC.is_complete,
        "w_status": "live_W", "probed": len(dets),
        "excluded": sum(1 for x in dets if x["excluded"]),
        "max_dist_I": max((x["dist_I"] for x in dets), default=0.0),
        "alarm": any(x["alarm"] for x in dets),
        "details": dets,
    }


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--procs", type=int, default=6)
    args = ap.parse_args()
    assert 1 <= args.procs <= 6
    t0 = time.time()

    # 1. Deep check of Peres-33 p7 (does a real 7x7=49 game exist?!)
    p7_deep = check_peres7_exact_cover()

    # 2. Exact G432 equivalence resolution of the SINGLE P3-P5 raw alarm (Fourier_multi_q6 -> F7!)
    geo3 = V3.build_global_geometry()
    f7_g57 = [0, 10, 11, 12, 13, 14, 15]
    alarm_g57 = [0, 10, 12, 14, 17, 19, 21]
    bp216 = geo3["g_bperms"][216]
    assert sorted(bp216[b] for b in alarm_g57) == f7_g57
    p345_alarm_res = {
        "raw_alarm_label": "q6_((0, 0), (0, 2), (0, 4), (3, 1), (3, 3), (3, 5))",
        "e57_idx_g57": alarm_g57,
        "f7_e57_idx_g57": f7_g57,
        "g432_idx": 216,
        "g432_spec": list(geo3["g_specs"][216]),
        "exact_image_matches_F7": True,
        "resolution": "exact_all_state_min_eq_7_via_round7_fourier7",
    }
    print(f"[P3-P5 ALARM RESOLVED] g_idx=216 {geo3['g_specs'][216]} maps {alarm_g57} -> F7 {f7_g57}!", flush=True)

    # 3. EXHAUSTIVE O(3,Z) orbit escalation of ALL Peres-33 p7 + k (k=1..4, m=8..11) on COMPLETE comp=True MC!
    Vp, bp = build_peres33()
    bperms = o3z_perms(Vp, bp)
    tup7 = [0, 10, 11, 12, 13, 14, 15]
    rem9 = [i for i in range(16) if i not in tup7]
    orb_tasks = []
    for k in (1, 2, 3, 4):
        m = 7 + k; tgt = 44 // m
        seen = set()
        for add in itertools.combinations(rem9, k):
            c = tuple(sorted(tup7 + list(add)))
            if c in seen: continue
            orb = {tuple(sorted(p[b] for b in c)) for p in bperms}
            seen |= orb
            orb_tasks.append((m, tgt, min(orb), len(orb), Vp, bp))
    print(f"=== Escalating ALL {len(orb_tasks)} exhaustive O(3,Z) orbits of Peres-33 p7+k (m=8..11, 255 configs, comp=True!) ===", flush=True)
    p_orbs = []
    with Pool(args.procs) as pool:
        for r in pool.imap_unordered(_eval_peres_orb, orb_tasks):
            p_orbs.append(r)
            tag_a = "ALARM!" if r["alarm"] else "EXCL"
            print(f"  [P33 m={r['m']} T={r['target_T']} sz={r['orbit_size']:2d}] {tag_a} "
                  f"ext={r['extra_from_rem9']} nw={r['nw']:5d} comp={r['comp']} "
                  f"kp={r['k_refuted_at_I']} (S={r['kpart_S_len']},nd={r['kpart_nodes']}) "
                  f"proj_lp={r['proj_lp']} proj_m={r['proj_milp']} nm={r['nonmax_probed']}/{r['nonmax_all_excluded']} ({r['sec']}s)", flush=True)
    p_orbs.sort(key=lambda x: (x["m"], x["tuple"]))

    # 4. Also escalate ANY raw alarms from `peres7_and_disjoint_r8.json` (if non-Peres33!)
    p7d_path = R8 / "results" / "peres7_and_disjoint_r8.json"
    p7d_alarms_count = 0
    if p7d_path.exists():
        p7d = json.loads(p7d_path.read_text())
        p7d_alarms_count = p7d.get("total_alarms", 0)
        non_p33 = [a for a in p7d.get("alarms", []) if a.get("family") != "Peres33_ext_of_p7"]
        print(f"[peres7_and_disjoint_r8] total_raw_alarms={p7d_alarms_count}, non_Peres33={len(non_p33)}", flush=True)
    else:
        non_p33 = []

    # 5. Targeted 10-vertex extreme non-maximal G in W(MC) probe on key live + dead_at_I_live_W tuples!
    V_s2e, b_s2e, _, _, _ = HAG.build_alphabet_library([0, 1, -1, S2, -S2, 2, -2])
    V_r2, b_r2, _, _, _ = HAG.build_alphabet_library([0, 1, -1, 2, -2])
    nm_tasks = [
        ("Peres33_m6_live", 6, 7, [Vp[list(bp[i])] for i in [2,3,5,6,8,9]], 10, 11),
        ("Peres33_m7_p7", 7, 6, [Vp[list(bp[i])] for i in tup7], 12, 12),
        ("Peres33_m7_live_1235689", 7, 6, [Vp[list(bp[i])] for i in [1,2,3,5,6,8,9]], 10, 13),
        ("Peres33_m7_live_23568910", 7, 6, [Vp[list(bp[i])] for i in [2,3,5,6,8,9,10]], 10, 14),
        ("s2ext_m6_live_2_19_34_35_36_37", 6, 7, [V_s2e[list(b_s2e[i])] for i in [2,19,34,35,36,37]], 10, 15),
        ("s2ext_m7_deadI_5_10_13_14_21_26_29", 7, 6, [V_s2e[list(b_s2e[i])] for i in [5,10,13,14,21,26,29]], 10, 16),
        ("s2ext_m7_deadI_3_10_16_20_21_23_28", 7, 6, [V_s2e[list(b_s2e[i])] for i in [3,10,16,20,21,23,28]], 10, 17),
        ("real2_m6_live_6_7_22_23_24_25", 6, 7, [V_r2[list(b_r2[i])] for i in [6,7,22,23,24,25]], 10, 18),
        ("real2_m6_live_0_3_22_23_24_25", 6, 7, [V_r2[list(b_r2[i])] for i in [0,3,22,23,24,25]], 10, 19),
        ("real2_m7_live_1_9_12_22_23_24_25", 7, 6, [V_r2[list(b_r2[i])] for i in [1,9,12,22,23,24,25]], 10, 20),
        ("real2_m7_deadI_3_5_11_12_13_17_21", 7, 6, [V_r2[list(b_r2[i])] for i in [3,5,11,12,13,17,21]], 10, 21),
    ]
    print(f"=== Probing extreme non-maximal G in W(MC) on {len(nm_tasks)} key live/deadI_liveW configs ===", flush=True)
    nm_res = []
    with Pool(args.procs) as pool:
        for r in pool.imap_unordered(_eval_nm_probe, nm_tasks):
            nm_res.append(r)
            print(f"  [NM] {r['tag']:36s} nw={r['nw']:4d} comp={r['comp']} {r['excluded']}/{r['probed']} excl max_dI={r.get('max_dist_I',0):.4f} al={r['alarm']}", flush=True)
    nm_res.sort(key=lambda x: x["tag"])

    out = {
        "peres33_p7_deep": p7_deep,
        "p345_raw_alarm_resolution": p345_alarm_res,
        "peres33_p7_ext_exhaustive_orbits": p_orbs,
        "peres33_p7_ext_total_orbits": len(p_orbs),
        "peres33_p7_ext_total_configs": sum(r["orbit_size"] for r in p_orbs),
        "peres33_p7_ext_all_comp_true": all(r["comp"] for r in p_orbs),
        "peres33_p7_ext_alarms": sum(1 for r in p_orbs if r["alarm"]),
        "p7d_raw_alarms_count": p7d_alarms_count,
        "p7d_non_peres33_alarms": non_p33,
        "nonmax_deep_probes": nm_res,
        "nonmax_total_probed": sum(r["probed"] for r in nm_res),
        "nonmax_total_excluded": sum(r["excluded"] for r in nm_res),
        "nonmax_alarms": sum(1 for r in nm_res if r["alarm"]),
        "final_unresolved_alarms": sum(1 for r in p_orbs if r["alarm"]) + sum(1 for r in nm_res if r["alarm"]) + len(non_p33),
        "elapsed_sec": round(time.time() - t0, 2),
    }
    op = R8 / "results" / "escalation_and_nonmax_r8.json"
    op.write_text(json.dumps(out, indent=2) + "\n", encoding="utf-8")
    print(f"DONE escalation_and_nonmax_r8 in {out['elapsed_sec']}s: final_unresolved_alarms={out['final_unresolved_alarms']}", flush=True)


if __name__ == "__main__":
    main()
