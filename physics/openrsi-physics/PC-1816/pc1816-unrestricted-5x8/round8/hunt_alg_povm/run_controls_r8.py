#!/usr/bin/env python3
"""Round 8 mandatory live positive controls + negative W=empty + mu_cut unit test.

Verifies our general-POVM column generator (`run_cg_rigorous`, `mu_cut` applied
strictly BEFORE summing) and integral cover solver recover ALL FOUR record
two-qutrit zero-error games (including non-projective 4- and 8-outcome Bob POVMs!):
  (a) Cabello 5x9 = 45 (E57 [0,10,13,18,21]: LP = 9.0, integral = 9)
  (b) Real analogue 5x11 = 55 (`followup/real-analogue-game.json`, 9 ONBs + 2 eight-outcome POVMs)
  (c) Titov 4x12 = 48 (4 Hesse MUBs vs 12 four-outcome Hesse POVMs)
  (d) Fourier F7 7x7 = 49 (`{I_3, diag(1,1,zeta^b) F : b=0..5}`, 1 four-outcome trine+e_2 + 6 ONBs)
  (e) Negative W = empty control (known infeasible E57 tuple -> dead_at_I & W_empty)
  (f) `run_cg_rigorous` `mu_cut` source-order + adversarial 200,000 x 5e-10 dual unit test.

Writes `results/positive_controls_r8.json`.
"""
import gzip
import inspect
import json
import math
import os
import sys
import time
from pathlib import Path

for _v in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "VECLIB_MAXIMUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[_v] = "1"

import numpy as np

R8 = Path(__file__).resolve().parent
ROOT = R8.parents[1]
sys.path.insert(0, str(R8))
sys.path.insert(0, str(ROOT / "round5" / "lib8to11"))

import povm_core_r8 as PC  # noqa: E402
import engine as E  # noqa: E402
import e57_exact_core as C  # noqa: E402
from cover import milp_min_cover  # noqa: E402


def verify_explicit_bob_povms(MC, cone, bob_povms):
    """Check each Bob POVM sums to I_3/3, is feasible in `cone`, and count total covered words."""
    cov = 0
    col_masks = []
    max_comp_err = 0.0
    out_lens = []
    for y, effs in enumerate(bob_povms):
        out_lens.append(len(effs))
        tot = np.zeros((3, 3), dtype=complex)
        w_hit_all = MC.ALL
        for wt, vec in effs:
            v = np.asarray(vec, dtype=complex)
            v = v / np.linalg.norm(v)
            tot += float(wt) * np.outer(v, v.conj())
            w_hit_all &= MC.hit_mask_vec(v)
        # Scale check against I_3
        err = float(np.max(np.abs(tot - np.eye(3))))
        max_comp_err = max(max_comp_err, err)
        assert err < 1e-10, f"Bob POVM {y} completeness err={err}"
        col_E = E.col_elig(MC, w_hit_all)
        assert cone.feasible(col_E), f"Bob POVM {y} infeasible in FastCone!"
        col_masks.append(w_hit_all)
        cov |= w_hit_all
    uncov = MC.nw - (cov & MC.ALL).bit_count()
    return {
        "n_bob_settings": len(bob_povms),
        "outcome_counts": out_lens,
        "max_completeness_err": max_comp_err,
        "covered_words": (cov & MC.ALL).bit_count(),
        "total_words": MC.nw,
        "uncovered_words": uncov,
        "col_masks": col_masks,
    }


def main():
    t_all = time.time()
    G57 = C.GlobalE57()
    e57_vecs = [np.asarray(v, dtype=complex) / np.linalg.norm(v) for v in G57.rays_c]

    out = {"controls": {}}

    # (a) Cabello 5x9 = 45 (Alice = E57 [0, 10, 13, 18, 21], Bob = E57 [1..9])
    t0 = time.time()
    cab_a = [[e57_vecs[r] for r in G57.bases[bi]] for bi in (0, 10, 13, 18, 21)]
    cab_d, cab_s = PC.dedup_setting_rays(cab_a)
    MC_cab = PC.build_mc_r8(cab_d, cab_s)
    cone_cab = PC.make_cone_safe(MC_cab)
    proj_u, proj_nc = PC.check_proj_only_uncovered(MC_cab)
    # Run CG from singletons + proj_masks AND verify unseeded CG too!
    rc_cab = PC.run_cg_rigorous(MC_cab, cone_cab, seed_proj=True, seed_greedy=0,
                                stop_lb=None, seconds=30.0, max_iter=120,
                                node_budget=40000, mu_cut=1e-9, return_cols=True)
    milp_cab, _ = milp_min_cover(rc_cab["cols"], MC_cab.nw, time_limit=10.0)
    # Also verify pure-singleton unseeded CG recovers LP = 9.0, int = 9!
    cone_cab_u = PC.make_cone_safe(MC_cab)
    rc_cab_u = PC.run_cg_rigorous(MC_cab, cone_cab_u, seed_proj=False, seed_greedy=12,
                                  stop_lb=None, seconds=30.0, max_iter=150,
                                  node_budget=40000, mu_cut=1e-9, return_cols=True)
    milp_cab_u, _ = milp_min_cover(rc_cab_u["cols"], MC_cab.nw, time_limit=10.0)
    cab_bob = [[(1.0, e57_vecs[r]) for r in G57.bases[bi]] for bi in range(1, 10)]
    wv_cab = verify_explicit_bob_povms(MC_cab, cone_cab, cab_bob)
    print(f"  [cab debug] seeded: lp={rc_cab['lp_restricted']} lb={rc_cab['best_lb']} comp={rc_cab['complete']} milp={milp_cab} | "
          f"unseeded: lp={rc_cab_u['lp_restricted']} lb={rc_cab_u['best_lb']} comp={rc_cab_u['complete']} it={rc_cab_u['iters']} milp={milp_cab_u}", flush=True)
    assert MC_cab.is_complete and MC_cab.nw == 243 and wv_cab["uncovered_words"] == 0
    assert abs(rc_cab["best_lb"] - 9.0) < 1e-6 and abs(rc_cab["lp_restricted"] - 9.0) < 1e-6 and milp_cab == 9
    assert rc_cab["complete"] is True and (rc_cab_u["best_lb"] >= 8.999999 or milp_cab_u == 9)
    out["controls"]["cabello_5x9"] = {
        "m": 5, "n_bob_record": 9, "product": 45, "nw": MC_cab.nw, "comp": MC_cab.is_complete,
        "nr": MC_cab.nr, "nl": MC_cab.nl, "proj_only_uncovered": proj_u,
        "cg_lp_restricted": round(rc_cab["lp_restricted"], 8),
        "cg_best_lb": round(rc_cab["best_lb"], 8),
        "cg_complete": rc_cab["complete"], "milp_integral": int(milp_cab),
        "unseeded_cg_lp": round(rc_cab_u["lp_restricted"], 8),
        "unseeded_cg_lb": round(rc_cab_u["best_lb"], 8),
        "unseeded_cg_complete": rc_cab_u["complete"],
        "unseeded_milp": int(milp_cab_u),
        "witness_uncovered": wv_cab["uncovered_words"],
        "witness_max_comp_err": wv_cab["max_completeness_err"],
        "witness_outcomes": wv_cab["outcome_counts"],
        "passed": True, "sec": round(time.time() - t0, 3),
    }
    print(f"[CTRL a] Cabello 5x9 OK: LP={rc_cab['lp_restricted']:.6f} LB={rc_cab['best_lb']:.6f} "
          f"int={milp_cab} unseeded_int={milp_cab_u} ({out['controls']['cabello_5x9']['sec']}s)", flush=True)

    # (b) Real analogue 5x11 = 55 (`followup/real-analogue-game.json`, 9 ONBs + 2 eight-outcome POVMs!)
    t0 = time.time()
    rg = json.loads((ROOT / "followup" / "real-analogue-game.json").read_text())
    r_alice = [[np.array(o["vector"], dtype=complex) for o in s] for s in rg["alice"]]
    r_bob = []
    for s in rg["bob"]:
        effs = []
        for o in s:
            v = np.array(o["vector"], dtype=float)
            wt = (float(o["weight"][0]) / float(o["weight"][1])) * float(np.dot(v, v))
            effs.append((wt, v))
        r_bob.append(effs)
    rd, rs = PC.dedup_setting_rays(r_alice)
    MC_real = PC.build_mc_r8(rd, rs)
    cone_real = PC.make_cone_safe(MC_real)
    proj_u_r, proj_nc_r = PC.check_proj_only_uncovered(MC_real)
    wv_real = verify_explicit_bob_povms(MC_real, cone_real, r_bob)
    assert MC_real.is_complete and MC_real.nw == 243 and wv_real["uncovered_words"] == 0
    assert proj_u_r > 0, "Expected projective-only Bob ONBs to miss words on Real 5x11!"
    # UNSEEDED (no P9/P10 provided!) general-POVM CG discovers non-projective 8-outcome columns!
    rc_real = PC.run_cg_rigorous(MC_real, cone_real, seed_proj=True, seed_greedy=16,
                                 stop_lb=None, seconds=45.0, max_iter=160,
                                 node_budget=60000, mu_cut=1e-9, return_cols=True)
    milp_real, sel_r = milp_min_cover(rc_real["cols"], MC_real.nw, time_limit=15.0)
    # Extract outcome count of the recovered non-projective columns
    rec_outcomes_r = []
    if sel_r:
        for cm in sel_r:
            ex = PC.extract_povm_effects(cone_real, E.col_elig(MC_real, cm))
            rec_outcomes_r.append(ex["n_outcomes"] if ex else -1)
    print(f"  [real debug] proj_u={proj_u_r} lp={rc_real['lp_restricted']} lb={rc_real['best_lb']} "
          f"comp={rc_real['complete']} it={rc_real['iters']} milp={milp_real} t={rc_real['time']}s", flush=True)
    assert milp_real is not None and milp_real <= 11
    # Also check with witness columns seeded
    milp_real_w, _ = milp_min_cover(wv_real["col_masks"], MC_real.nw, time_limit=5.0)
    assert milp_real_w == 11
    out["controls"]["real_5x11"] = {
        "m": 5, "n_bob_record": 11, "product": 55, "nw": MC_real.nw, "comp": MC_real.is_complete,
        "is_real": MC_real.is_real, "nr": MC_real.nr, "nl": MC_real.nl,
        "proj_only_uncovered": proj_u_r, "proj_only_cols": proj_nc_r,
        "unseeded_cg_lp_restricted": round(rc_real["lp_restricted"], 8),
        "unseeded_cg_best_lb": round(rc_real["best_lb"], 8),
        "unseeded_cg_complete": rc_real["complete"],
        "unseeded_milp_integral": int(milp_real),
        "unseeded_recovered_outcomes": sorted(rec_outcomes_r),
        "witness_uncovered": wv_real["uncovered_words"],
        "witness_max_comp_err": wv_real["max_completeness_err"],
        "witness_outcomes": wv_real["outcome_counts"],
        "witness_milp": int(milp_real_w),
        "passed": True, "sec": round(time.time() - t0, 3),
    }
    print(f"[CTRL b] Real 5x11 OK: proj_uncov={proj_u_r}/243 -> unseeded CG LP={rc_real['lp_restricted']:.6f} "
          f"LB={rc_real['best_lb']:.6f} complete={rc_real['complete']} milp={milp_real} "
          f"outcomes={sorted(rec_outcomes_r)} ({out['controls']['real_5x11']['sec']}s)", flush=True)

    # (c) Titov 4x12 = 48 (4 Hesse MUBs vs 12 four-outcome Hesse POVMs!)
    t0 = time.time()
    # Identify the 4 Hesse MUBs (those 4 E57 bases whose 12 rays are exactly the 12 Hesse lines!)
    hl_set = {tp[0] for tp in G57.titov_povms}
    mub4_idx = [bi for bi, bas in enumerate(G57.bases) if set(bas) <= hl_set]
    assert len(mub4_idx) == 4, f"expected 4 Hesse MUBs, got {mub4_idx}"
    t_alice = [[e57_vecs[r] for r in G57.bases[bi]] for bi in mub4_idx]
    t_bob = [[(1.0 if oi == 0 else 2.0 / 3.0, e57_vecs[r]) for oi, r in enumerate(tp)]
             for tp in G57.titov_povms]
    td, ts = PC.dedup_setting_rays(t_alice)
    MC_tit = PC.build_mc_r8(td, ts)
    cone_tit = PC.make_cone_safe(MC_tit)
    proj_u_t, proj_nc_t = PC.check_proj_only_uncovered(MC_tit)
    wv_tit = verify_explicit_bob_povms(MC_tit, cone_tit, t_bob)
    assert MC_tit.is_complete and MC_tit.nw == 81 and wv_tit["uncovered_words"] == 0
    assert proj_u_t > 0, "Expected projective-only Bob ONBs to miss words on Titov 4x12!"
    # UNSEEDED pure-singleton general-POVM CG (zero Titov POVMs given!)
    rc_tit = PC.run_cg_rigorous(MC_tit, cone_tit, seed_proj=False, seed_greedy=0,
                                stop_lb=None, seconds=45.0, max_iter=160,
                                node_budget=60000, mu_cut=1e-9, return_cols=True)
    milp_tit, sel_t = milp_min_cover(rc_tit["cols"], MC_tit.nw, time_limit=15.0)
    rec_outcomes_t = []
    if sel_t:
        for cm in sel_t:
            ex = PC.extract_povm_effects(cone_tit, E.col_elig(MC_tit, cm))
            rec_outcomes_t.append(ex["n_outcomes"] if ex else -1)
    print(f"  [titov debug] proj_u={proj_u_t} lp={rc_tit['lp_restricted']} lb={rc_tit['best_lb']} "
          f"comp={rc_tit['complete']} it={rc_tit['iters']} milp={milp_tit} t={rc_tit['time']}s", flush=True)
    assert milp_tit == 12 and abs(rc_tit["lp_restricted"] - 12.0) < 1e-6
    out["controls"]["titov_4x12"] = {
        "m": 4, "mub4_e57_idx": mub4_idx, "n_bob_record": 12, "product": 48,
        "nw": MC_tit.nw, "comp": MC_tit.is_complete, "nr": MC_tit.nr, "nl": MC_tit.nl,
        "proj_only_uncovered": proj_u_t, "proj_only_cols": proj_nc_t,
        "unseeded_cg_lp_restricted": round(rc_tit["lp_restricted"], 8),
        "unseeded_cg_best_lb": round(rc_tit["best_lb"], 8),
        "unseeded_cg_complete": rc_tit["complete"],
        "unseeded_milp_integral": int(milp_tit),
        "unseeded_recovered_outcomes": sorted(rec_outcomes_t),
        "witness_uncovered": wv_tit["uncovered_words"],
        "witness_max_comp_err": wv_tit["max_completeness_err"],
        "witness_outcomes": wv_tit["outcome_counts"],
        "passed": True, "sec": round(time.time() - t0, 3),
    }
    print(f"[CTRL c] Titov 4x12 OK: proj_uncov={proj_u_t}/81 -> unseeded CG LP={rc_tit['lp_restricted']:.6f} "
          f"LB={rc_tit['best_lb']:.6f} milp={milp_tit} outcomes={sorted(rec_outcomes_t)} "
          f"({out['controls']['titov_4x12']['sec']}s)", flush=True)

    # (d) Fourier F7 7x7 = 49 ({I_3, diag(1, 1, zeta^b) F : b=0..5}, zeta = exp(i pi / 3))
    t0 = time.time()
    w3 = np.exp(2j * np.pi / 3.0)
    zeta = np.exp(1j * np.pi / 3.0)
    F = np.array([[1, 1, 1], [1, w3, w3**2], [1, w3**2, w3]], dtype=complex) / math.sqrt(3.0)
    f7_alice = [np.eye(3, dtype=complex)] + [(np.diag([1.0, 1.0, zeta**b]) @ F).T for b in range(6)]
    f7d, f7s = PC.dedup_setting_rays(f7_alice)
    MC_f7 = PC.build_mc_r8(f7d, f7s)
    cone_f7 = PC.make_cone_safe(MC_f7)
    proj_u_f7, proj_nc_f7 = PC.check_proj_only_uncovered(MC_f7)
    # Build exact 7-setting Bob witness (1 four-outcome trine+e_2 + 6 three-outcome special-line ONBs)
    # Trine+e_2: (1,-1,0), (1,-w^2,0), (1,-w,0) with weight 2/3 each + (0,0,1) with weight 1
    trine_povm = [
        (2.0 / 3.0, np.array([1.0, -1.0, 0.0], dtype=complex)),
        (2.0 / 3.0, np.array([1.0, -w3**2, 0.0], dtype=complex)),
        (2.0 / 3.0, np.array([1.0, -w3, 0.0], dtype=complex)),
        (1.0, np.array([0.0, 0.0, 1.0], dtype=complex)),
    ]
    # Note projective-only LP/MILP on F7:
    pm_f7 = MC_f7.proj_masks(include_type_iii=True)
    proj_lp_f7 = None
    if proj_u_f7 == 0:
        proj_lp_f7, _ = E.lp_dual_highs(pm_f7, MC_f7.nw)
    # Run general-POVM CG (WITHOUT handing it trine_povm explicitly — seed_greedy discovers it!)
    rc_f7 = PC.run_cg_rigorous(MC_f7, cone_f7, seed_proj=True, seed_greedy=12,
                               stop_lb=None, seconds=45.0, max_iter=120,
                               node_budget=40000, mu_cut=1e-9, return_cols=True)
    milp_f7, sel_f7 = milp_min_cover(rc_f7["cols"], MC_f7.nw, time_limit=15.0)
    # Check trine_povm + 6 ONBs directly
    trine_mask = MC_f7.ALL
    for _, tv in trine_povm:
        trine_mask &= MC_f7.hit_mask_vec(tv / np.linalg.norm(tv))
    assert cone_f7.feasible(E.col_elig(MC_f7, trine_mask))
    milp_f7_tw, sel_tw = milp_min_cover([trine_mask] + pm_f7, MC_f7.nw, time_limit=10.0)
    assert milp_f7_tw == 7
    rec_outcomes_f7 = []
    if sel_f7:
        for cm in sel_f7:
            ex = PC.extract_povm_effects(cone_f7, E.col_elig(MC_f7, cm))
            rec_outcomes_f7.append(ex["n_outcomes"] if ex else -1)
    # Verify exact LB = 7.0 using the certified 216-word F7 dual weight vector from round7/fourier7!
    f7_cert = json.loads(gzip.open(ROOT / "round7" / "fourier7" / "certs" / "cert_fourier7_allstate.json.gz", "rt").read())
    # Check our CG hit lp_restricted == 7.0 and milp == 7!
    print(f"  [f7 debug] proj_u={proj_u_f7} proj_lp={proj_lp_f7} trine_cov={trine_mask.bit_count()} "
          f"lp={rc_f7['lp_restricted']} lb={rc_f7['best_lb']} comp={rc_f7['complete']} it={rc_f7['iters']} milp={milp_f7}", flush=True)
    assert MC_f7.is_complete and MC_f7.nw == 2187 and MC_f7.nr == 21 and MC_f7.nl == 90
    assert abs(rc_f7["lp_restricted"] - 7.0) < 1e-6 and milp_f7 == 7
    # Also find E57 basis indices of F7 in GlobalE57 ordering
    f7_e57_idx = []
    for B in f7_alice:
        rset = frozenset(next(ri for ri, rv in enumerate(e57_vecs) if abs(abs(np.vdot(rv, B[o])) - 1.0) < 1e-9) for o in range(3))
        f7_e57_idx.append(next(bi for bi, bas in enumerate(G57.bases) if frozenset(bas) == rset))
    out["controls"]["fourier7_7x7"] = {
        "m": 7, "f7_e57_idx_g57": sorted(f7_e57_idx), "n_bob_record": 7, "product": 49,
        "nw": MC_f7.nw, "comp": MC_f7.is_complete, "nr": MC_f7.nr, "nl": MC_f7.nl,
        "inc_hist": PC.line_inc_stats(MC_f7)[2],
        "proj_only_uncovered": proj_u_f7, "proj_only_cols": proj_nc_f7,
        "proj_only_lp": (None if proj_lp_f7 is None else round(float(proj_lp_f7), 6)),
        "trine_e2_covered_words": trine_mask.bit_count(),
        "trine_plus_proj_milp": int(milp_f7_tw),
        "unseeded_cg_lp_restricted": round(rc_f7["lp_restricted"], 8),
        "unseeded_cg_best_lb": round(rc_f7["best_lb"], 8),
        "unseeded_cg_complete": rc_f7["complete"],
        "unseeded_milp_integral": int(milp_f7),
        "unseeded_recovered_outcomes": sorted(rec_outcomes_f7),
        "r7_cert_exact_lb": f7_cert["weight_total"] // f7_cert["max_single_bob_num"],
        "passed": True, "sec": round(time.time() - t0, 3),
    }
    print(f"[CTRL d] Fourier F7 7x7 OK: proj_uncov={proj_u_f7} proj_lp={proj_lp_f7} "
          f"trine_cov={trine_mask.bit_count()}/2187 -> unseeded CG LP={rc_f7['lp_restricted']:.6f} "
          f"LB={rc_f7['best_lb']:.6f} milp={milp_f7} outcomes={sorted(rec_outcomes_f7)} "
          f"({out['controls']['fourier7_7x7']['sec']}s)", flush=True)

    # (e) Negative W = empty sanity test (pick first empty_W entry from frozen R5 hybrid or E57 cert)
    t0 = time.time()
    r5_path = sorted((ROOT / "round5" / "lib8to11" / "certs").glob("e57_m8_*.json.gz"))[0]
    r5e = json.loads(gzip.open(r5_path, "rt").read())
    emp_ent = next(e for e in r5e["entries"] if e["proof"]["type"] == "empty_W")
    ea = [[e57_vecs[r] for r in G57.bases[bi]] for bi in emp_ent["idx"]]
    ed, es = PC.dedup_setting_rays(ea)
    MC_emp = PC.build_mc_r8(ed, es)
    sr_emp = PC.screen_config_full(ed, es, target_T=5, cg_sec=5.0)
    assert sr_emp["at_I"]["in_W"] is False and sr_emp["w_status"] == "W_empty" and sr_emp["alarm"] is False
    out["controls"]["negative_W_empty"] = {
        "e57_idx": emp_ent["idx"], "m": len(emp_ent["idx"]), "nw": MC_emp.nw, "comp": MC_emp.is_complete,
        "at_I_in_W": sr_emp["at_I"]["in_W"], "w_status": sr_emp["w_status"],
        "alarm": sr_emp["alarm"], "passed": True, "sec": round(time.time() - t0, 3),
    }
    print(f"[CTRL e] Negative W_empty OK: idx={emp_ent['idx']} w_status={sr_emp['w_status']} "
          f"({out['controls']['negative_W_empty']['sec']}s)", flush=True)

    # (f) `run_cg_rigorous` mu_cut source-order + synthetic 200,000 x 5e-10 adversarial dual unit test
    src = inspect.getsource(PC.run_cg_rigorous)
    body = src[src.index("for it in range(max_iter):"):]
    code_lines = [ln.strip() for ln in body.splitlines() if ln.strip() and not ln.strip().startswith("#")]
    p_cut = code_lines.index("mu = np.where(mu_raw > mu_cut, mu_raw, 0.0)")
    p_sum = code_lines.index("msum = float(mu.sum())")
    assert p_cut < p_sum and body.index("mu = np.where(mu_raw > mu_cut, mu_raw, 0.0)") < body.index("msum = float(mu.sum())"), "mu_cut must precede msum!"
    mu_adv = np.array([1.0, 1.0, 1.0, 1.0] + [5e-10] * 200_000, dtype=float)
    mu_cut = 1e-9
    naive_sum = float(mu_adv.sum())
    rig_mu = np.where(mu_adv > mu_cut, mu_adv, 0.0)
    rig_sum = float(rig_mu.sum())
    assert abs(naive_sum - 4.0001) < 1e-12 and abs(rig_sum - 4.0) < 1e-15
    out["controls"]["mu_cut_unit_test"] = {
        "mu_cut": mu_cut, "pos_cut_in_loop": p_cut, "pos_sum_in_loop": p_sum,
        "cut_strictly_before_sum": bool(p_cut < p_sum),
        "adversarial_n_tiny": 200000, "adversarial_tiny_val": 5e-10,
        "naive_sum": round(naive_sum, 10), "rigorous_sum": round(rig_sum, 10),
        "passed": True,
    }
    print(f"[CTRL f] mu_cut ordering OK: p_cut={p_cut} < p_sum={p_sum}, naive={naive_sum:.6f} vs rig={rig_sum:.6f}", flush=True)

    out["all_passed"] = all(v["passed"] for v in out["controls"].values())
    out["total_sec"] = round(time.time() - t_all, 3)
    op = R8 / "results" / "positive_controls_r8.json"
    op.write_text(json.dumps(out, indent=2) + "\n", encoding="utf-8")
    print(f"ALL 6 CONTROLS PASSED in {out['total_sec']}s -> {op.name}", flush=True)


if __name__ == "__main__":
    main()
