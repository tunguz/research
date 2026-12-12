#!/usr/bin/env python3
"""
Round 10 — Line 3 (`round10/nonmax_dev56/`): Phase 2 Case D — Two-Sided General-POVM Bob Count
Analysis at ALL Record High-Deviation Viable (A, G) Witnesses & Along Paths G(t) from I_3/3!

Evaluates:
  1. Every top high-deviation witness across ALL 9 Phase 2 cases (A1_m5_SO3, A2_m5_U3,
     B1_m6_SO3, B2_m6_U3, C1..C5 general 4-outcome & mixed rank-1 POVMs) for:
       - clique lower bound (E.find_clique)
       - K-partition refutation against T(m) = floor(44/m) (K=8 for m=5, K=7 for m=6)
       - rigorous Farley column-generation LP lower bound f_cov & restricted MILP upper bound
         (C.run_cg_rigorous(filter_seeds=True, mu_cut=1e-9))
       - alarm flag if ANY high-deviation point approaches 5x8 (LP <= 8.05) or 6x7 (LP <= 7.05)!
  2. Path study min_POVM(A, G(t)) as a function of dev(G) along G(t) = (1-t)*G_0 + t*G_ext
     (t in {0.0, 0.25, 0.50, 0.75, 0.95, 1.0}) on:
       - Library m=5 top E57 [0,10,11,16,21], Real-5 [0,22,23,24,25]
       - Library m=6 top E57 [1,4,10,11,15,18] & E57_nonI3 [1,4,11,12,16,17]
       - Phase 2 unconstrained record winners for m=5 (SO3 & U3) and m=6 (SO3 & U3)
     answering directly whether moving away from I_3/3 ever lowers Bob's cover count!

Concurrency <= 4 processes (single-threaded BLAS).
"""
import argparse
import json
import os
import sys
import time
from concurrent.futures import ProcessPoolExecutor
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
import run_e57_kpart as RK  # noqa: E402
import e57_exact_core as C  # noqa: E402
import phase1_library_baseline_r10 as P1  # noqa: E402
import phase2_optimize_dev56_r10 as P2  # noqa: E402


def eval_bob_at_G(MC, G, m, time_cg=14.0, is_real_A=False):
    """Compute rigorous clique LB, K-partition exclusion, and Farley CG f_cov at verified G in W_C(A)."""
    t0 = time.time()
    tgt = 44 // m  # m=5 -> 8, m=6 -> 7
    ok_w, _ = E.check_in_W(MC, G, tol=1e-8)
    if not ok_w:
        return {"verified_in_W": False, "alarm": False}
    is_real_G = np.max(np.abs(G.imag)) < 1e-9
    fc = not (MC.is_real and is_real_G)
    cone = E.FastCone(MC, G=G, tol=1e-9, force_complex=fc)

    # Order words by eligibility ascending (hardest words first!)
    el = [MC.elig_word(i) for i in range(MC.nw)]
    oe = sorted(range(MC.nw), key=lambda i: el[i].bit_count())
    hp = list(dict.fromkeys(oe[:80] + oe[80:min(MC.nw, 450):max(1, min(MC.nw, 450) // 40)]))[:120]

    # 1. Clique lower bound (search up to 32 to see actual high-deviation blowup!)
    cl = E.find_clique(MC, cone, hp, 32, budget=80000)
    cl_len = len(cl)

    # 2. Rigorous Farley CG LP (always run on library configs or whenever cl_len < tgt + 10;
    #    on huge generic-position configs with cl_len >= 18, do a short 4s CG check!)
    t_cg = time_cg if (cl_len < tgt + 10 or MC.nl > 0) else 4.0
    if MC.nw <= 800:
        MC_cg, cone_cg = MC, cone
        cg_full = True
    else:
        sub_masks = [MC.rset_masks[i] for i in oe[:260]]
        MC_cg = E.MinConfig(MC.distinct, MC.settings, rset_masks=sub_masks, is_complete=False,
                            precomp_gens=(MC.lines, MC.line_inc))
        cone_cg = E.FastCone(MC_cg, G=G, tol=1e-9, force_complex=fc)
        cg_full = False

    pm = MC_cg.proj_masks(include_type_iii=(m <= 5 and MC_cg.nw <= 400))
    rc = C.run_cg_rigorous(
        MC_cg, cone_cg, init_cols=pm, filter_seeds=True,
        stop_lb=1e9,  # let CG converge to see true f_cov!
        seconds=t_cg, max_iter=80, node_budget=30000, mu_cut=1e-9,
    )
    best_lb = float(rc["best_lb"])
    lp_rest = float(rc["lp_restricted"]) if rc["lp_restricted"] is not None else None
    cg_comp = bool(rc["complete"])

    # Also check K-partition if best_lb <= tgt and cl_len <= tgt
    kpart_ok = None
    if max(cl_len, best_lb) <= tgt + 1e-4:
        seeds = list(cl) + [w for w in hp if w not in cl][:max(0, 10 - len(cl))]
        kpart_ok, _, _ = RK.refute_kpart(MC, cone, K=tgt, seed_wis=seeds, max_steps=60, node_cap=25000, time_cap=10.0)

    eff_lb = max(float(cl_len), best_lb, float(tgt + 1) if kpart_ok else 0.0)
    alarm = bool(eff_lb <= tgt + 1e-4)
    return {
        "verified_in_W": True, "m": m, "target_T": tgt, "nw": MC.nw, "nr": MC.nr, "nl": MC.nl,
        "metrics": P1.dev_metrics(G),
        "clique_lb": cl_len, "cg_lb": round(best_lb, 6),
        "cg_lp_restricted": (round(lp_rest, 6) if lp_rest is not None else None),
        "cg_complete": cg_comp, "cg_full_words": cg_full,
        "kpart_refuted": kpart_ok, "effective_lb": round(eff_lb, 6),
        "alarm": alarm, "sec": round(time.time() - t0, 2),
    }


def _eval_witness_job(job):
    name, case, V_re, V_im, G_re, G_im, is_real = job
    V_list = [P2.retract_stiefel_rows(np.asarray(r, float) + 1j * np.asarray(im, float), is_real=is_real)
              for r, im in zip(V_re, V_im)]
    G = np.asarray(G_re, float) + 1j * np.asarray(G_im, float)
    G = 0.5 * (G + G.conj().T)
    G = G / float(np.trace(G).real)
    MC = P2.vlist_to_MC(V_list)
    assert MC is not None, f"vlist_to_MC failed for {name}"
    if not E.check_in_W(MC, G, tol=1e-9)[0]:
        # 8-digit JSON rounding shifted boundary G slightly outside W: pull min eps toward interior center!
        fc = not (MC.is_real and np.max(np.abs(G.imag)) < 1e-9)
        w0 = E.solve_W_active(MC, objective_D=None, max_rounds=45, batch_add=18, tol=1e-9, force_complex=fc)
        assert w0["feasible"] and w0["G"] is not None, f"W infeasible after rounding for {name}"
        G0 = w0["G"]
        for eps in (1e-6, 1e-5, 1e-4, 5e-4, 1e-3, 5e-3):
            Gt = (1.0 - eps) * G + eps * G0
            if E.check_in_W(MC, Gt, tol=1e-9)[0]:
                G = Gt; break
        assert E.check_in_W(MC, G, tol=1e-9)[0], f"Could not restore strict G in W for {name}"
    res = eval_bob_at_G(MC, G, len(V_list), time_cg=14.0, is_real_A=is_real)
    res["name"] = name; res["case"] = case
    return res


def _eval_path_job(job):
    name, rv_re, rv_im, sr, G0_re, G0_im, G1_re, G1_im, ts = job
    rv = [np.asarray(r, float) + 1j * np.asarray(im, float) for r, im in zip(rv_re, rv_im)]
    sr = [tuple(s) for s in sr]
    G0 = np.asarray(G0_re, float) + 1j * np.asarray(G0_im, float)
    G1 = np.asarray(G1_re, float) + 1j * np.asarray(G1_im, float)
    masks, _ = E.compute_minimal_rayset_masks(sr, max_total=12000)
    MC = E.MinConfig(rv, sr, rset_masks=masks, is_complete=True)
    pts = []
    for t in ts:
        Gt = (1.0 - t) * G0 + t * G1
        if not E.check_in_W(MC, Gt, tol=1e-8)[0]:
            Gt = (1.0 - max(0.0, t - 1e-4)) * G0 + max(0.0, t - 1e-4) * G1
        r = eval_bob_at_G(MC, Gt, len(sr), time_cg=12.0)
        r["t"] = t
        pts.append(r)
    return {"name": name, "m": len(sr), "nr": MC.nr, "nl": MC.nl, "nw": MC.nw, "points": pts}


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--procs", type=int, default=4)
    args = ap.parse_args()
    assert 1 <= args.procs <= 4
    t0 = time.time()

    wit_path = HERE / "results" / "phase2_record_witnesses_r10.json"
    wits = json.loads(wit_path.read_text(encoding="utf-8"))

    # 1. Evaluate Bob POVM counts on top 2 witnesses of EVERY Phase 2 case!
    w_jobs = []
    for cn, lst in sorted(wits.items()):
        for rank, w in enumerate(lst, 1):
            if not w.get("viable"):
                continue
            w_jobs.append((f"{cn}#{rank}_{w['trial']}", cn, w["V_re"], w["V_im"], w["G_re"], w["G_im"], w["is_real"]))
            # Also evaluate W_R point separately if real and distinct!
            if w.get("is_real") and w.get("G_R_re") is not None and rank == 1:
                G_r = np.asarray(w["G_R_re"], float)
                G_c = np.asarray(w["G_re"], float) + 1j * np.asarray(w["G_im"], float)
                if np.linalg.norm(G_r - G_c) > 1e-3:
                    w_jobs.append((f"{cn}#{rank}_{w['trial']}_W_R", cn, w["V_re"], w["V_im"],
                                   w["G_R_re"], np.zeros((3, 3)).tolist(), True))

    print(f"=== Phase 2D Part 1: Evaluating Bob general-POVM counts on {len(w_jobs)} record witnesses ({args.procs} cores) ===", flush=True)
    w_res = []
    with ProcessPoolExecutor(max_workers=args.procs) as ex:
        for r in ex.map(_eval_witness_job, w_jobs):
            w_res.append(r)
            mm = r.get("metrics", {})
            print(f"  {r['name']:38s} m={r.get('m')} d_F={mm.get('d_F',0):.5f} "
                  f"clq={r.get('clique_lb')} cg_lb={r.get('cg_lb')} lp={r.get('cg_lp_restricted')} "
                  f"comp={r.get('cg_complete')} alarm={r.get('alarm')} ({r.get('sec')}s)", flush=True)

    # 2. Path study: min_POVM(A, G(t)) vs dev(G) from I_3/3 (or interior center) to extreme boundary!
    p1_rows = [json.loads(l) for l in (HERE / "results" / "phase1_library_baseline_r10.jsonl").open()]
    p_jobs = []
    i3 = np.eye(3, dtype=complex) / 3.0
    ts = [0.0, 0.25, 0.50, 0.75, 0.95, 0.999]

    def add_lib_path(lbl, lib, idx):
        rs, bs = E.load_lib(lib)
        sgr = [bs[b] for b in idx]
        used = sorted({x for s in sgr for x in s})
        g2l = {x: i for i, x in enumerate(used)}
        rv = [E.normalize(np.asarray(rs[x], complex)) for x in used]
        sr = [tuple(g2l[x] for x in s) for s in sgr]
        match = next(r for r in p1_rows if r["lib"] == lib and sorted(r["meta"].get("idx", [])) == sorted(idx))
        G1 = np.asarray(match["W_C"]["G_best_re"], float) + 1j * np.asarray(match["W_C"]["G_best_im"], float)
        masks, _ = E.compute_minimal_rayset_masks(sr, max_total=12000)
        MC = E.MinConfig(rv, sr, rset_masks=masks, is_complete=True)
        G0 = i3 if E.check_in_W(MC, i3, tol=1e-9)[0] else E.solve_W_active(MC, objective_D=None, tol=1e-9, force_complex=True)["G"]
        p_jobs.append((lbl, [v.real.tolist() for v in rv], [v.imag.tolist() for v in rv], [list(s) for s in sr],
                       G0.real.tolist(), G0.imag.tolist(), G1.real.tolist(), G1.imag.tolist(), ts))

    add_lib_path("lib_E57_m5_top", "e57", [0, 10, 11, 16, 21])
    add_lib_path("lib_Real5_m5",   "real2", [0, 22, 23, 24, 25])
    add_lib_path("lib_E57_m6_top_atI3", "e57", [1, 4, 10, 11, 15, 18])
    add_lib_path("lib_E57_m6_nonI3", "e57", [1, 4, 11, 12, 16, 17])

    # Add Phase 2 unconstrained record winners for A1_m5_SO3, A2_m5_U3, B1_m6_SO3, B2_m6_U3!
    for cn in ("A1_m5_SO3", "A2_m5_U3", "B1_m6_SO3", "B2_m6_U3"):
        if wits.get(cn):
            w = wits[cn][0]
            V_list = [P2.retract_stiefel_rows(np.asarray(r, float) + 1j * np.asarray(im, float), is_real=w["is_real"])
                      for r, im in zip(w["V_re"], w["V_im"])]
            MC = P2.vlist_to_MC(V_list)
            G1 = np.asarray(w["G_re"], float) + 1j * np.asarray(w["G_im"], float)
            G1 = 0.5 * (G1 + G1.conj().T); G1 = G1 / float(np.trace(G1).real)
            G0 = i3 if E.check_in_W(MC, i3, tol=1e-9)[0] else E.solve_W_active(MC, objective_D=None, tol=1e-9, force_complex=True)["G"]
            if not E.check_in_W(MC, G1, tol=1e-9)[0]:
                for eps in (1e-5, 1e-4, 5e-4, 1e-3, 5e-3):
                    Gt = (1.0 - eps) * G1 + eps * G0
                    if E.check_in_W(MC, Gt, tol=1e-9)[0]:
                        G1 = Gt; break
            p_jobs.append((f"opt_{cn}", [v.real.tolist() for v in MC.distinct], [v.imag.tolist() for v in MC.distinct],
                           [list(s) for s in MC.settings], G0.real.tolist(), G0.imag.tolist(), G1.real.tolist(), G1.imag.tolist(), ts))

    print(f"\n=== Phase 2D Part 2: Path study min_POVM(A, G(t)) vs dev(G) on {len(p_jobs)} configs ({args.procs} cores) ===", flush=True)
    p_res = []
    with ProcessPoolExecutor(max_workers=args.procs) as ex:
        for pr in ex.map(_eval_path_job, p_jobs):
            p_res.append(pr)
            traj = " | ".join(f"t={pt['t']:.2f}(dF={pt['metrics']['d_F']:.3f}:clq={pt['clique_lb']},lb={pt['cg_lb']:.2f},lp={pt['cg_lp_restricted']})"
                              for pt in pr["points"])
            print(f"  {pr['name']:22s} m={pr['m']} nr={pr['nr']} nl={pr['nl']}: {traj}", flush=True)

    n_alarms = sum(1 for r in w_res if r.get("alarm")) + sum(1 for pr in p_res for pt in pr["points"] if pt.get("alarm"))
    out = {
        "kind": "round10_phase2d_bob_counts_vs_dev",
        "claim_label": "numerical (Clarabel FastCone + HiGHS rigorous CG filter_seeds=True mu_cut=1e-9)",
        "n_witnesses_tested": len(w_res),
        "n_paths_tested": len(p_res),
        "n_alarms": n_alarms,
        "witness_results": w_res,
        "path_results": p_res,
        "elapsed_sec": round(time.time() - t0, 2),
    }
    (HERE / "results" / "phase2d_bob_counts_r10.json").write_text(json.dumps(out, indent=2) + "\n", encoding="utf-8")
    print(f"\n=== PHASE 2D COMPLETE in {out['elapsed_sec']}s | n_alarms={n_alarms} ===", flush=True)


if __name__ == "__main__":
    main()
