#!/usr/bin/env python3
"""
Round 10 — Line 3 (`round10/nonmax_dev56/`): Phase 2B — Deep Continuation Push on Record Winners
+ Zero-Breakage Split-Seeded Case C (m=5 & m=6 4-Outcome / Mixed Rank-1 POVMs)!

1. Resumes directly from Phase 2's top winners (A1_m5_SO3 0.0257, A2_m5_U3 0.0808,
   B1_m6_SO3 0.1441, B2_m6_U3 0.1822) for deeper 24-cycle pushes (plus fresh prolate/oblate/skew
   multi-starts for A2_m5_U3 and B2_m6_U3 to check whether max d_F saturates or keeps climbing!).
2. Seeds Case C1 (m=5 mixed 33334 & 33344), C2 (m=5 pure 44444 complex), C3 (m=5 pure 44444 real),
   and C4 (m=6 mixed 333334 & 333344) via EXACT zero-breakage Stiefel lifts (pert=0.002) from
   Phase 2's viable ONB records (plus pert=0.005 from 4MUB+1T / Real-5 / E57), directly testing
   whether 4-outcome rank-1 POVMs unlock larger dev(G) than projective ONBs!

Merges seamlessly into results/phase2_all_dev56_r10.json and results/phase2_record_witnesses_r10.json.
Concurrency strictly <= 4 processes.
"""
import argparse
import itertools
import json
import math
import os
import sys
import time
from concurrent.futures import ProcessPoolExecutor, as_completed
from pathlib import Path

for _v in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "VECLIB_MAXIMUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[_v] = "1"

import numpy as np

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
for _p in (str(ROOT / "round5" / "lib8to11"), str(ROOT / "round4" / "lib8to11"), str(ROOT / "search")):
    if _p not in sys.path:
        sys.path.insert(0, _p)

import engine as E  # noqa: E402
import phase1_library_baseline_r10 as P1  # noqa: E402
import phase2_optimize_dev56_r10 as P2  # noqa: E402
import phase2_margin_opt_r10 as PM  # noqa: E402
import phase2_run_all_r10 as P2A  # noqa: E402


def load_V_G(rec):
    V = [np.asarray(r, float) + 1j * np.asarray(im, float) for r, im in zip(rec["V_re"], rec["V_im"])]
    G = np.asarray(rec["G_re"], float) + 1j * np.asarray(rec["G_im"], float)
    return V, G


def lift_V_to_ks(V_onb, ks, is_real, rng, pert=0.002):
    """Exact Stiefel lift of ONB V_onb (3x3) to ks (3 or 4 cols) with tiny pert preserving viability."""
    out = []
    for x, k in enumerate(ks):
        U = V_onb[x].copy()
        if k == 3:
            if pert > 0:
                dM = pert * (rng.standard_normal((3, 3)) + (0.0 if is_real else 1j * rng.standard_normal((3, 3))))
                U = P2.retract_stiefel_rows(U + dM, is_real=is_real)
            out.append(U)
        else:
            out.append(P2A.split_onb_to_4povm(U, rng, angle=math.pi / 4.0, pert=pert, is_real=is_real))
    return out


def run_deep_trial(task):
    case_name, trial_name, ks, is_real, V_init, G_init, max_climbs, active_k, seed_int = task
    t0 = time.time()
    rng = np.random.default_rng(seed_int)
    wa = np.array(list(itertools.product(*[range(k) for k in ks])), dtype=int)
    V_cur = [v.copy() for v in V_init]
    G_cur = G_init.copy()
    i3 = np.array([1.0 / 3.0, 1.0 / 3.0, 1.0 / 3.0])

    # If lifted from ONB with tiny pert, pull G_cur slightly inward if needed to guarantee start viability
    ok0, _ = P2.verify_viable_clarabel(V_cur, G_cur, tol=1e-9)
    if not ok0:
        for shrink in (0.95, 0.85, 0.70, 0.0):
            Gt = shrink * G_cur + (1.0 - shrink) * (np.eye(3, dtype=complex) / 3.0)
            if P2.verify_viable_clarabel(V_cur, Gt, tol=1e-9)[0]:
                G_cur = Gt; ok0 = True; break
    if not ok0:
        # Drive viable at G_cur, else midpoint, else I_3/3
        for shrink in (0.90, 0.50, 0.0):
            Gt = shrink * G_cur + (1.0 - shrink) * (np.eye(3, dtype=complex) / 3.0)
            Vt, ms = PM.maximize_min_margin(V_cur, Gt, ks, wa, is_real=is_real,
                                            n_outer=4, inner_iters=45, active_k=active_k, stop_pos=1e-4)
            if P2.verify_viable_clarabel(Vt, Gt, tol=1e-9)[0]:
                V_cur = Vt; G_cur = Gt; ok0 = True; break
    if not ok0:
        return {
            "case": case_name, "trial": trial_name, "ks": list(ks), "is_real": is_real,
            "viable": False, "best_d_F": 0.0, "sec": round(time.time() - t0, 2),
        }

    # Initial extreme jump
    G_ext, _ = P2A.fast_jump_W(V_cur, G_cur, is_real_A=is_real, full=True)
    if G_ext is not None and P1.dev_metrics(G_ext)["d_F"] > P1.dev_metrics(G_cur)["d_F"]:
        G_cur = G_ext

    # If still near I_3/3, nudge along a random prolate/oblate direction
    if P1.dev_metrics(G_cur)["d_F"] < 1e-4:
        G_t = np.diag([0.38, 0.31, 0.31]).astype(complex)
        Vt, _ = PM.maximize_min_margin(V_cur, G_t, ks, wa, is_real=is_real,
                                       n_outer=4, inner_iters=45, active_k=active_k, stop_pos=1e-4)
        if P2.verify_viable_clarabel(Vt, G_t, tol=1e-9)[0]:
            V_cur = Vt; G_cur = G_t

    step_frac = 0.16
    stalls = 0
    history = [P1.dev_metrics(G_cur)["d_F"]]
    for cyc in range(1, max_climbs + 1):
        V_d, G_d = P2.diagonalize_pair(V_cur, G_cur, is_real=is_real)
        ev = np.diag(G_d).real
        dv = ev - i3
        if np.linalg.norm(dv) < 1e-5:
            dv = np.array([0.06, -0.03, -0.03])
        cur_dF = P1.dev_metrics(G_cur)["d_F"]
        improved = False

        # Try PUSH along ev + step_frac * dv
        ev_try = ev + step_frac * dv
        if ev_try[0] < 0.664 and ev_try[2] > 0.002:
            G_try = np.diag(ev_try.astype(complex))
            V_n, ms = PM.maximize_min_margin(V_d, G_try, ks, wa, is_real=is_real,
                                             n_outer=3, inner_iters=42, active_k=active_k, stop_pos=1e-4)
            if P2.verify_viable_clarabel(V_n, G_try, tol=1e-9)[0]:
                G_j, _ = P2A.fast_jump_W(V_n, G_try, is_real_A=is_real, full=(cyc % 5 == 0))
                cand_G = G_j if (G_j is not None and P1.dev_metrics(G_j)["d_F"] > P1.dev_metrics(G_try)["d_F"]) else G_try
                if P1.dev_metrics(cand_G)["d_F"] > cur_dF + 1e-4:
                    V_cur = V_n; G_cur = cand_G; improved = True
                    step_frac = min(0.35, step_frac * 1.25)

        # Fallback: EXPAND at G_d -> JUMP!
        if not improved:
            V_exp, _ = PM.maximize_min_margin(V_d, G_d, ks, wa, is_real=is_real,
                                              n_outer=3, inner_iters=48, active_k=active_k)
            G_je, _ = P2A.fast_jump_W(V_exp, G_d, is_real_A=is_real, full=(cyc % 4 == 0))
            if G_je is not None and P1.dev_metrics(G_je)["d_F"] > cur_dF + 1.5e-4:
                V_cur = V_exp; G_cur = G_je; improved = True
                step_frac = max(0.025, step_frac * 0.75)
            else:
                step_frac *= 0.50

        new_dF = P1.dev_metrics(G_cur)["d_F"]
        history.append(new_dF)
        if improved and (new_dF - cur_dF) > 2e-4:
            stalls = 0
        else:
            stalls += 1
            if stalls >= 4 or step_frac < 0.006:
                break

    # Final global full-direction extreme jump over W_C (and W_R if real!)
    G_wc, MC_fin = PM.jump_to_extreme_W_full(V_cur, G_cur, is_real_A=False)
    G_best_C = G_wc if (G_wc is not None and P1.dev_metrics(G_wc)["d_F"] > P1.dev_metrics(G_cur)["d_F"]) else G_cur
    ok_c, MC_fin = P2.verify_viable_clarabel(V_cur, G_best_C, tol=1e-9)
    assert ok_c
    m_C = P1.dev_metrics(G_best_C)

    m_R = None; G_best_R = None
    if is_real:
        G_wr, _ = PM.jump_to_extreme_W_full(V_cur, G_cur, is_real_A=True)
        if G_wr is not None and P2.verify_viable_clarabel(V_cur, G_wr, tol=1e-9)[0]:
            G_best_R = G_wr; m_R = P1.dev_metrics(G_wr)

    in_I3 = bool(E.check_in_W(MC_fin, np.eye(3, dtype=complex) / 3.0, tol=1e-9)[0])
    # Also record POVM min column norm for k=4 transparency
    min_col_n = min(float(np.min(np.linalg.norm(v, axis=0))) for v in V_cur)
    return {
        "case": case_name, "trial": trial_name, "ks": list(ks), "is_real": is_real,
        "viable": True, "nr": MC_fin.nr, "nw": MC_fin.nw, "in_I3": in_I3,
        "min_col_norm": round(min_col_n, 5),
        "n_cycles": len(history) - 1, "d_F_history": history,
        "best_d_F": m_C["d_F"], "metrics_W_C": m_C, "metrics_W_R": m_R,
        "G_re": np.round(G_best_C.real, 8).tolist(), "G_im": np.round(G_best_C.imag, 8).tolist(),
        "G_R_re": (np.round(G_best_R.real, 8).tolist() if G_best_R is not None else None),
        "V_re": [np.round(v.real, 8).tolist() for v in V_cur],
        "V_im": [np.round(v.imag, 8).tolist() for v in V_cur],
        "sec": round(time.time() - t0, 2),
    }


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--procs", type=int, default=4)
    args = ap.parse_args()
    assert 1 <= args.procs <= 4
    t0 = time.time()

    wit_path = HERE / "results" / "phase2_record_witnesses_r10.json"
    sum_path = HERE / "results" / "phase2_all_dev56_r10.json"
    jsonl_path = HERE / "results" / "phase2_all_dev56_r10.jsonl"
    wits = json.loads(wit_path.read_text(encoding="utf-8"))
    rng = np.random.default_rng(909)

    V_a1, G_a1 = load_V_G(wits["A1_m5_SO3"][0])
    G_a1_r = np.asarray(wits["A1_m5_SO3"][0]["G_R_re"], dtype=complex)
    V_a2, G_a2 = load_V_G(wits["A2_m5_U3"][0])
    V_b1, G_b1 = load_V_G(wits["B1_m6_SO3"][0])
    V_b2, G_b2 = load_V_G(wits["B2_m6_U3"][0])

    # Also build zero-perturbation E57 m=5 [0,10,11,16,21] + tiny 0.004 sym-break!
    rs57, bs57 = E.load_lib("e57")
    V_e57_5 = [np.column_stack([E.normalize(np.asarray(rs57[r], complex)) for r in bs57[b]]) for b in [0, 10, 11, 16, 21]]
    V_e57_5_tiny = lift_V_to_ks(V_e57_5, (3,)*5, False, rng, pert=0.004)
    G_e57_5 = np.diag([4/11, 4/11, 3/11]).astype(complex)

    tasks = [
        # Deep pushes on m=5 & m=6 ONB records!
        ("A2_m5_U3",     "deep_from_0.0808",    (3,)*5, False, V_a2, G_a2, 22, 56, 601),
        ("A2_m5_U3",     "e57_tinypert_deep",   (3,)*5, False, V_e57_5_tiny, G_e57_5, 22, 56, 602),
        ("A2_m5_U3",     "skew_cold_prol_s2",   (3,)*5, False, P2.make_seed("equatorial_skew", (3,)*5, False, np.random.default_rng(603)), np.diag([0.42, 0.29, 0.29]).astype(complex), 22, 56, 603),
        ("A1_m5_SO3",    "deep_from_real5",     (3,)*5, True,  V_a1, G_a1_r, 20, 56, 604),
        ("B1_m6_SO3",    "deep_from_0.1441",    (3,)*6, True,  V_b1, G_b1, 22, 72, 605),
        ("B2_m6_U3",     "deep_from_0.1822",    (3,)*6, False, V_b2, G_b2, 24, 72, 606),

        # Zero-breakage Case C: 4-outcome & mixed rank-1 POVMs lifted from record viable ONBs!
        ("C1_m5_mix_C",  "lift_0.0808_33334",   (3,3,3,3,4), False, lift_V_to_ks(V_a2, (3,3,3,3,4), False, rng, pert=0.002), G_a2, 16, 64, 607),
        ("C1_m5_mix_C",  "lift_0.0808_33344",   (3,3,3,4,4), False, lift_V_to_ks(V_a2, (3,3,3,4,4), False, rng, pert=0.002), G_a2, 16, 72, 608),
        ("C1_m5_mix_C",  "4mub_1T_tinypert",    (3,3,3,3,4), False, P2A.build_seed_V({"kind": "titov_hybrid", "b_idx": [0,10,12,14], "t_idx": [0], "pert": 0.005}, (3,3,3,3,4), False, rng), np.eye(3, dtype=complex)/3, 16, 64, 609),
        ("C2_m5_4POVM_C","lift_0.0808_44444",   (4,4,4,4,4), False, lift_V_to_ks(V_a2, (4,4,4,4,4), False, rng, pert=0.002), G_a2, 14, 80, 610),
        ("C3_m5_4POVM_R","lift_real5_44444",    (4,4,4,4,4), True,  lift_V_to_ks(V_a1, (4,4,4,4,4), True,  rng, pert=0.002), G_a1_r, 14, 80, 611),
        ("C4_m6_mix_C",  "lift_0.1822_333334",  (3,3,3,3,3,4), False, lift_V_to_ks(V_b2, (3,3,3,3,3,4), False, rng, pert=0.002), G_b2, 16, 80, 612),
    ]

    print(f"=== Phase 2B Deep Push + Zero-Breakage Case C POVMs: {len(tasks)} trials on {args.procs} cores ===", flush=True)
    new_res = []
    with ProcessPoolExecutor(max_workers=args.procs) as ex:
        futs = [ex.submit(run_deep_trial, t) for t in tasks]
        for i, fut in enumerate(as_completed(futs), 1):
            r = fut.result()
            new_res.append(r)
            if r["viable"]:
                mc = r["metrics_W_C"]
                mr_s = f" W_R={r['metrics_W_R']['d_F']:.5f}" if r["metrics_W_R"] else ""
                print(f"  [{i:2d}/{len(tasks)}] {r['case']:14s} {r['trial']:18s} "
                      f"d_F={mc['d_F']:.6f}{mr_s} trG2={mc['trG2']:.5f} d_inf={mc['d_inf']:.5f} "
                      f"lmax={mc['lmax']:.4f} lmin={mc['lmin']:.4f} s3/s1={mc['s3_s1']:.4f} "
                      f"min_c={r['min_col_norm']:.3f} inI3={str(r['in_I3']):5s} cyc={r['n_cycles']:2d} ({r['sec']}s)", flush=True)
            else:
                print(f"  [{i:2d}/{len(tasks)}] {r['case']:14s} {r['trial']:18s} NOT_VIABLE ({r['sec']}s)", flush=True)

    # Merge seamlessly into phase2_all_dev56_r10.{json,jsonl} and phase2_record_witnesses_r10.json!
    old_compact = [json.loads(l) for l in jsonl_path.open()]
    all_compact = old_compact + [{k: v for k, v in r.items() if k not in ("V_re", "V_im")} for r in new_res]
    all_compact.sort(key=lambda r: (r["case"], -r["best_d_F"], r["trial"]))

    for r in new_res:
        if r["viable"]:
            wits.setdefault(r["case"], []).append(r)
    for cn in wits:
        wits[cn].sort(key=lambda r: -r["best_d_F"])
        wits[cn] = wits[cn][:3]

    cases_order = sorted({r["case"] for r in all_compact})
    by_case_summary = {}
    for cn in cases_order:
        sub = [r for r in all_compact if r["case"] == cn and r["viable"]]
        sub.sort(key=lambda r: -r["best_d_F"])
        top = sub[0] if sub else None
        by_case_summary[cn] = {
            "n_trials": sum(1 for r in all_compact if r["case"] == cn),
            "n_viable": len(sub),
            "max_d_F_W_C": top["best_d_F"] if top else 0.0,
            "max_d_F_W_R": max((r["metrics_W_R"]["d_F"] for r in sub if r.get("metrics_W_R")), default=None),
            "best_trial": top["trial"] if top else None,
            "best_in_I3": top["in_I3"] if top else None,
            "best_metrics_W_C": top["metrics_W_C"] if top else None,
            "best_metrics_W_R": top["metrics_W_R"] if top else None,
        }

    old_sum = json.loads(sum_path.read_text(encoding="utf-8"))
    merged_sum = {
        "kind": "round10_phase2_unconstrained_max_dev56",
        "claim_label": "numerical (Clarabel-verified tol=1e-9 on ALL prod(k_x) words)",
        "total_trials": len(all_compact),
        "total_viable": sum(1 for r in all_compact if r["viable"]),
        "by_case": by_case_summary,
        "elapsed_sec_p2a": old_sum.get("elapsed_sec"),
        "elapsed_sec_p2b": round(time.time() - t0, 2),
    }
    sum_path.write_text(json.dumps(merged_sum, indent=2) + "\n", encoding="utf-8")
    wit_path.write_text(json.dumps(wits, indent=2) + "\n", encoding="utf-8")
    with open(jsonl_path, "w", encoding="utf-8") as fh:
        for r in all_compact:
            fh.write(json.dumps(r) + "\n")

    print(f"\n=== PHASE 2B MERGED COMPLETE in {merged_sum['elapsed_sec_p2b']}s (total {len(all_compact)} trials) ===", flush=True)
    for cn, info in by_case_summary.items():
        bm = info["best_metrics_W_C"]
        if bm:
            print(f"  {cn:14s}: viab={info['n_viable']:2d}/{info['n_trials']:2d} "
                  f"max_dF(W_C)={bm['d_F']:.6f} trG2={bm['trG2']:.5f} d_inf={bm['d_inf']:.5f} "
                  f"lmax={bm['lmax']:.4f} lmin={bm['lmin']:.4f} s3/s1={bm['s3_s1']:.4f} "
                  f"W_R={info['max_d_F_W_R']} [{info['best_trial']}]", flush=True)


if __name__ == "__main__":
    main()
