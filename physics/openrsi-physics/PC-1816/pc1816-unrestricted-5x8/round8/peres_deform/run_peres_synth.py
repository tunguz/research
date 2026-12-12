#!/usr/bin/env python3
"""PC-1816 Round 8 Wave 2 (`round8/peres_deform/`):
Targeted continuous & alternating synthesis seeded directly from `Peres-33 7x7 = 49`
(real Q(sqrt(2))), `P7(i) 7x7 = 49` (complex Q(i*sqrt(2))), `Real 5x11 = 55` (Q), and
`Cabello 5x9 = 45` (Q(omega)) — hunting for ANY `< 45` game (or `< 49` all-real game!).

Proactively addresses every Wave 1 audit note (`#84`):
  - `strict_thresholds` explicitly includes `s3_min = 1e-3` alongside `w_min = 0.05`,
    `ov_max = 0.90`, `comp_err_max = 1e-12`.
  - Every Engine B batch reports BOTH `best_strict_max_zero_amp` / `best_strict_rms_zero_amp`
    AND `best_all_max_zero_amp` / `best_all_rms_zero_amp` cleanly separated!
  - Engine A adds smooth **cross-POVM distinct-ray repulsion** (`lam_cross`) preventing
    annealed runs from collapsing all bases onto the same 3 rays (`n_rays == 3`), and
    explicitly records `n_distinct_rays` and `n_collapsed_le6`.

Includes live recovery positive controls on BOTH `Peres-33 7x7 = 49` and `P7(i) 7x7 = 49`
from 0.12 and 0.20 rad unitary + state perturbations (both fixed I_3/3 and joint (A,B,G)),
plus central FD gradient verification of the new cross-POVM distinct-ray repulsion term!

Strictly UNTRUSTED offline search — never imported by `verify_peres_deform_r8.py`.
"""
import argparse
import hashlib
import itertools
import json
import math
import os
import sys
import time
from multiprocessing import Pool
from pathlib import Path

for _v in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "VECLIB_MAXIMUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[_v] = "1"

import numpy as np
from pysat.solvers import Solver
from scipy.optimize import minimize

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent
sys.path.insert(0, str(ROOT / "round8" / "synth_cont"))
import common_r8 as C  # noqa: E402
import run_controls_and_def_r8 as RC  # noqa: E402
import run_engine_b_r8 as RB  # noqa: E402

PERES_CERT = ROOT / "round8" / "hunt_alg_povm" / "certs" / "peres33_7x7_real_game_r8.json"
S2 = math.sqrt(2.0)

STRICT_W_MIN = 0.05
STRICT_OV_MAX = 0.90
STRICT_COMP_MAX = 1e-12
STRICT_S3_MIN = 1e-3


def load_peres_and_imag():
    d = json.loads(PERES_CERT.read_text(encoding="utf-8"))
    def mk(vecs, wts, z):
        out = []
        for pv, pw in zip(vecs, wts):
            rows = []
            for v, (wn, wd) in zip(pv, pw):
                rv = np.array([c[0] + c[1] * z * S2 for c in v], dtype=complex)
                rows.append(math.sqrt(wn / wd) * rv / np.linalg.norm(rv))
            out.append(np.array(rows, dtype=complex))
        return out
    A0 = mk(d["alice_z2"], d["alice_unit_weights"], 1.0)
    B0 = mk(d["bob_z2"], d["bob_unit_weights"], 1.0)
    Ai = mk(d["alice_z2"], d["alice_unit_weights"], 1j)
    e0, e1, e2 = np.eye(3, dtype=complex)
    Bi = []
    for sgn in (-1, 1):
        Bi.append(np.array([e0, C.unit_vec([0, sgn*1j*S2, 1]), C.unit_vec([0, 1, sgn*1j*S2])]).conj())
    for sgn in (-1, 1):
        Bi.append(np.array([e1, C.unit_vec([sgn*1j*S2, 0, 1]), C.unit_vec([1, 0, sgn*1j*S2])]).conj())
    for sgn in (-1, 1):
        Bi.append(np.array([e2, C.unit_vec([sgn*1j*S2, 1, 0]), C.unit_vec([1, sgn*1j*S2, 0])]).conj())
    tet = np.array([math.sqrt(0.75) * C.unit_vec(v) for v in [(1,1,1),(1,1,-1),(1,-1,1),(1,-1,-1)]], complex).conj()
    Bi.append(tet)
    return A0, B0, Ai, Bi


def cop_loss_distinct_and_grad(x_vec, a_sizes, sigma=0.18, lam_comp=20.0, lam_wmin=0.0,
                               w_floor=0.35, lam_orth=0.3, lam_ov=0.0, ov_cap=0.75,
                               lam_cross=30.0, cross_cap=0.92):
    """Differentiable coplanarity loss PLUS exact analytic cross-POVM distinct-ray repulsion
    preventing distinct bases from collapsing onto the same 3 rays (`n_rays == 3`)."""
    val, g = C.coplanarity_loss_and_grad(
        x_vec, a_sizes, sigma=sigma, lam_comp=lam_comp, lam_wmin=lam_wmin,
        w_floor=w_floor, lam_orth=lam_orth, lam_ov=lam_ov, ov_cap=ov_cap,
    )
    if lam_cross <= 0.0:
        return val, g
    pos = 0
    A_list = []
    for oa in a_sizes:
        n = oa * 3
        A_list.append(x_vec[pos:pos + n].reshape(oa, 3) + 1j * x_vec[pos + n:pos + 2 * n].reshape(oa, 3))
        pos += 2 * n
    R = np.vstack(A_list)
    povm_of = np.array([x for x, oa in enumerate(a_sizes) for _ in range(oa)], dtype=int)
    cross_mask = (povm_of[:, None] != povm_of[None, :]).astype(float)
    nw = np.sum(R.real ** 2 + R.imag ** 2, axis=1) + 1e-12
    G = R @ R.conj().T
    g2 = G.real ** 2 + G.imag ** 2
    den = nw[:, None] * nw[None, :]
    c = (g2 / den) * cross_mask
    h = np.maximum(0.0, c - (cross_cap * cross_cap)) * cross_mask
    if np.any(h > 0.0):
        val += (0.5 * lam_cross) * float(np.sum(h * h))
        W = (4.0 * lam_cross) * (h / den) * G
        dv = (4.0 * lam_cross) * np.sum(h * c, axis=1) / nw
        gR = W @ R - dv[:, None] * R
        gparts = []
        off = 0
        for oa in a_sizes:
            gx = gR[off:off + oa]; off += oa
            gparts.append(gx.real.ravel()); gparts.append(gx.imag.ravel())
        g = g + np.concatenate(gparts)
    return val, g


def anneal_distinct(init_rows, real_only=False, sigmas=(0.28, 0.12, 0.05), maxiter=95):
    a_sizes = [A.shape[0] for A in init_rows]
    has_np = max(a_sizes) > 3
    ntot = sum(a_sizes)
    sc = max(1.0, (ntot * ntot) / 100.0)
    cur = [A.real.astype(complex) if real_only else A.copy() for A in init_rows]
    x = C.pack_real_vec(cur, [])
    for sg in sigmas:
        def fg(xv):
            if real_only:
                xr = xv.copy(); pos = 0
                for oa in a_sizes:
                    k = oa * 3; xr[pos + k:pos + 2 * k] = 0.0; pos += 2 * k
            else:
                xr = xv
            lv, gr = cop_loss_distinct_and_grad(
                xr, a_sizes, sigma=sg,
                lam_comp=(500.0 * sc if has_np else 40.0 * sc),
                lam_wmin=(4000.0 * sc if has_np else 0.0), w_floor=0.35,
                lam_orth=0.3,
                lam_ov=(1600.0 * sc if has_np else 0.0), ov_cap=0.75,
                lam_cross=180.0 * sc, cross_cap=0.90,
            )
            if real_only:
                pos = 0
                for oa in a_sizes:
                    k = oa * 3; gr[pos + k:pos + 2 * k] = 0.0; pos += 2 * k
            return lv, gr
        res = minimize(fg, x, jac=True, method="L-BFGS-B", options={"maxiter": maxiter, "ftol": 1e-12})
        x = res.x
    pos = 0; out = []
    for oa in a_sizes:
        k = oa * 3
        M = x[pos:pos + k].reshape(oa, 3) + (0.0 if real_only else 1j * x[pos + k:pos + 2 * k].reshape(oa, 3))
        pos += 2 * k
        out.append(C.project_isometry_rows_real(M).astype(complex) if real_only else C.project_isometry_rows(M))
    return out, float(res.fun)


def _work_a(task):
    tag, fam, seed_rows, rad, real_only, do_ann, target_T, seed, lp_sec = task
    t0 = time.time()
    rng = np.random.default_rng(seed)
    rows = []
    for x, A in enumerate(seed_rows):
        if rad > 0.0 and x > 0:
            xi = rng.normal(size=(3 if real_only else 8))
            xi = rad * xi / max(float(np.linalg.norm(xi)), 1e-12)
            U = C.unitary_step(np.eye(3), xi, real_only=real_only)
            noise = (0.12 * rad) * (rng.normal(size=A.shape) + (0.0 if real_only else 1j * rng.normal(size=A.shape))) if A.shape[0] > 3 else 0.0
            M = A @ U.T + noise
            rows.append(C.project_isometry_rows_real(M).astype(complex) if real_only else C.project_isometry_rows(M))
        else:
            rows.append(A.real.astype(complex) if real_only else A.copy())
    cop_loss = None
    if do_ann:
        rows, cop_loss = anneal_distinct(rows, real_only=real_only)
    ce = C.povm_completeness_err(rows)
    w_min, ov_max = C.povm_strict_stats(rows)
    strict_valid = bool(w_min >= STRICT_W_MIN and ov_max <= STRICT_OV_MAX and ce <= STRICT_COMP_MAX)
    lp_i = C.eval_lp_general_povm(rows, ray_tol=1e-6, line_tol=1e-6, max_iter=55, time_cap=lp_sec, max_exact=4500)
    lp_v = lp_i["lp_val"]
    # Alarm if < 45 overall (lp_v <= 44/m + 0.15) OR all-real < 49 (lp_v <= 48/m + 0.15)
    m = len(rows)
    alarm_45 = bool(strict_valid and lp_v is not None and m * lp_v <= 44.15)
    alarm_real_49 = bool(real_only and strict_valid and lp_v is not None and m * lp_v <= 48.15)
    return {
        "tag": tag, "family": fam, "m": m, "alice_outcomes": [A.shape[0] for A in rows],
        "real_only": real_only, "target_T": target_T, "rad": rad, "annealed": do_ann,
        "strict_valid": strict_valid,
        "w_min": round(w_min, 6), "ov_max": round(ov_max, 6), "comp_err": float(f"{ce:.3e}"),
        "n_distinct_rays": lp_i["n_rays"], "n_lines": lp_i["n_lines"],
        "max_line_deg": max(lp_i["inc_hist"].keys()) if lp_i["inc_hist"] else 0,
        "at_I3_in_W": lp_i["in_W"],
        "at_I3_lp": round(lp_v, 5) if lp_v is not None else None,
        "at_I3_lb": round(lp_i["farley_lb"], 5) if lp_i["farley_lb"] is not None else None,
        "cop_loss": round(cop_loss, 4) if cop_loss is not None else None,
        "alarm_lt_45": alarm_45, "alarm_real_lt_49": alarm_real_49,
        "sec": round(time.time() - t0, 2),
    }


def _work_b(task):
    tag, m, bob_sizes, vary_state, real_only, allow_skew, n_pats, n_rest, seed, base_zeros, warm_AB = task
    t0 = time.time()
    pats = RB.sample_no_win_zero_pattern_sat(
        m, bob_sizes, allow_skew_3x3=allow_skew, forbid_bipartite_c4=True,
        seed=seed, n_patterns=n_pats, fixed_base_zeros=base_zeros,
    )
    runs = []
    for pi, Z in enumerate(pats):
        rec = RB.optimize_pattern_joint(
            [3] * m, bob_sizes, Z, vary_state=vary_state, real_only=real_only,
            seed=seed * 100 + pi, n_restarts=n_rest, maxiter=360,
            do_swap_repair=allow_skew, allow_skew_3x3=allow_skew,
            warm_start_AB=warm_AB,
        )
        # Re-verify strict_valid explicitly with STRICT_S3_MIN!
        sv_exact = bool(
            rec["alice_w_min"] >= STRICT_W_MIN and rec["bob_w_min"] >= STRICT_W_MIN
            and rec["alice_ov_max"] <= STRICT_OV_MAX and rec["bob_ov_max"] <= STRICT_OV_MAX
            and rec["comp_err"] <= STRICT_COMP_MAX and rec["schmidt"][-1] > STRICT_S3_MIN
        )
        rec["strict_valid"] = sv_exact
        rec["pat_id"] = pi
        prod = m * len(bob_sizes)
        rec["alarm_lt_45"] = bool(prod < 45 and rec["max_zero_amp"] < 1e-4)
        rec["alarm_real_lt_49"] = bool(real_only and prod < 49 and rec["max_zero_amp"] < 1e-4)
        runs.append(rec)

    strict_runs = [r for r in runs if r["strict_valid"]]
    b_all_max = min((r["max_zero_amp"] for r in runs), default=None)
    b_all_rms = min((r["rms_zero_amp"] for r in runs), default=None)
    b_str_max = min((r["max_zero_amp"] for r in strict_runs), default=None)
    b_str_rms = min((r["rms_zero_amp"] for r in strict_runs), default=None)
    return {
        "tag": tag, "m": m, "n": len(bob_sizes), "product": m * len(bob_sizes),
        "bob_outcomes": bob_sizes, "vary_state": vary_state, "real_only": real_only,
        "allow_skew_3x3": allow_skew, "warm_started": warm_AB is not None,
        "n_patterns_solved": len(runs),
        "n_strict_valid": len(strict_runs),
        "n_soft_only": len(runs) - len(strict_runs),
        "n_restarts_per_pattern": n_rest,
        "n_patterns_with_non_unitary_block": sum(1 for r in runs if r["has_non_unitary_block"]),
        "best_strict_max_zero_amp": round(b_str_max, 6) if b_str_max is not None else None,
        "best_strict_rms_zero_amp": round(b_str_rms, 6) if b_str_rms is not None else None,
        "best_all_max_zero_amp": round(b_all_max, 6) if b_all_max is not None else None,
        "best_all_rms_zero_amp": round(b_all_rms, 6) if b_all_rms is not None else None,
        "alarms_lt_45": sum(1 for r in runs if r["alarm_lt_45"]),
        "alarms_real_lt_49": sum(1 for r in runs if r["alarm_real_lt_49"]),
        "sec": round(time.time() - t0, 2),
        "patterns": runs,
    }


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--procs", type=int, default=2)
    args = ap.parse_args()
    assert 1 <= args.procs <= 6
    (HERE / "results").mkdir(parents=True, exist_ok=True)
    t0 = time.time()

    A0, B0, Ai, Bi = load_peres_and_imag()
    ac, bc = C.build_cabello_5x9()
    ar, br = C.build_real_5x11()
    tet = np.array([math.sqrt(0.75) * C.unit_vec(v) for v in [(1,1,1),(1,1,-1),(1,-1,1),(1,-1,-1)]], complex)
    w3 = np.exp(2j * math.pi / 3.0)
    trine_e2 = np.array([[0,0,1.0]] + [math.sqrt(2.0/3.0)*C.unit_vec([1,-(w3**k),0]) for k in range(3)], complex)

    # 1. Live recovery positive controls on Peres-33 7x7 = 49 & P7(i) 7x7 = 49 + FD check!
    print("=== Positive Controls: Peres-33 7x7 & P7(i) 7x7 ===", flush=True)
    ctrls = {}
    for nm, (Ar, Br, sd) in [("peres33_7x7_real", (A0, B0, 51)), ("p7_imag_7x7_complex", (Ai, Bi, 61))]:
        r_i3 = RC.recover_from_perturbation(Ar, Br, rad=0.12, seed=sd, vary_state=False, maxiter=1000)
        r_vg = RC.recover_from_perturbation(Ar, Br, rad=0.12, seed=sd + 10, vary_state=True, maxiter=1000)
        r_20 = RC.recover_from_perturbation(Ar, Br, rad=0.20, seed=sd + 20, vary_state=True, maxiter=1400)
        ctrls[nm] = {"fixed_I3_0p12": r_i3, "joint_G_0p12": r_vg, "joint_G_0p20": r_20}
        print(f"  [CTRL {nm:20s}] I3={r_i3['recovered_max_zero_amp']:.2e} "
              f"G={r_vg['recovered_max_zero_amp']:.2e}(d3G={r_vg['recovered_dist_3G_I']:.2e}) "
              f"w0.20={r_20['recovered_max_zero_amp']:.2e}(d3G={r_20['recovered_dist_3G_I']:.2e})", flush=True)
    # FD check for new cross-POVM distinct-ray repulsion gradient!
    rng = np.random.default_rng(909)
    a_fd = [C.project_isometry_rows(rng.normal(size=(o, 3)) + 1j * rng.normal(size=(o, 3))) for o in (3, 3, 4)]
    x_fd = C.pack_real_vec(a_fd, [])
    rel_cr, abs_cr, f_cr = C.check_fd_gradient(
        lambda x: cop_loss_distinct_and_grad(x, [3, 3, 4], sigma=0.25, lam_comp=5.0,
                                             lam_wmin=4.0, w_floor=0.8, lam_ov=8.0, ov_cap=0.25,
                                             lam_cross=15.0, cross_cap=0.25),
        x_fd, eps=1e-6, n_coords=40, seed=11,
    )
    print(f"  [FD cross_ray_repulsion] rel_err={rel_cr:.3e} max_abs={abs_cr:.3e}", flush=True)
    assert rel_cr < 1e-7

    # 2. Targeted Engine A (with cross-POVM distinct-ray repulsion!)
    a_tasks = []
    sid = 2000
    # Peres-33 p7 (m=7 -> T=6): real & complex perturbations + annealed
    for ro in (True, False):
        for rad in (0.04, 0.12, 0.25):
            a_tasks.append((f"p7_{'R' if ro else 'C'}_r{rad}", "deform_p7_m7", A0, rad, ro, True, 6, sid, 3.5)); sid += 1
    # P7(i) (m=7 -> T=6): complex
    for rad in (0.04, 0.12, 0.25):
        a_tasks.append((f"p7i_C_r{rad}", "deform_p7i_m7", Ai, rad, False, True, 6, sid, 3.5)); sid += 1
    # p7 drop-1 (m=6 -> T=7, real T=8): all 7 exact + real/complex annealed
    for dr in range(7):
        sub6 = [A0[j] for j in range(7) if j != dr]
        a_tasks.append((f"p7_d{dr}_exact", "p7_drop1_m6", sub6, 0.0, True, False, 7, sid, 3.5)); sid += 1
        a_tasks.append((f"p7_d{dr}_annR", "p7_drop1_m6", sub6, 0.14, True, True, 7, sid, 3.0)); sid += 1
        a_tasks.append((f"p7_d{dr}_annC", "p7_drop1_m6", sub6, 0.14, False, True, 7, sid, 3.0)); sid += 1
    # p7(i) drop-1 (m=6 -> T=7)
    for dr in (0, 1, 2):
        sub6 = [Ai[j] for j in range(7) if j != dr]
        a_tasks.append((f"p7i_d{dr}_exact", "p7i_drop1_m6", sub6, 0.0, False, False, 7, sid, 3.5)); sid += 1
        a_tasks.append((f"p7i_d{dr}_annC", "p7i_drop1_m6", sub6, 0.14, False, True, 7, sid, 3.0)); sid += 1
    # p7 drop-2 (m=5 -> T=8)
    for k, pair in enumerate(((0, 1), (1, 2), (1, 3), (2, 5))):
        sub5 = [A0[j] for j in range(7) if j not in pair]
        a_tasks.append((f"p7_d2_{k}_R", "p7_drop2_m5", sub5, 0.15, True, True, 8, sid, 3.0)); sid += 1
        a_tasks.append((f"p7_d2_{k}_C", "p7_drop2_m5", sub5, 0.15, False, True, 8, sid, 3.0)); sid += 1
    # Reversed b6 + tet (m=7, [3^6,4] -> T=6) & drop-1 (m=6, [3^5,4] -> T=7)
    for ro in (True, False):
        for rad in (0.05, 0.16):
            a_tasks.append((f"b6tet_{'R' if ro else 'C'}_r{rad}", "deform_b6tet_m7", B0, rad, ro, True, 6, sid, 3.5)); sid += 1
            a_tasks.append((f"b5tet_{'R' if ro else 'C'}_r{rad}", "deform_b5tet_m6", B0[1:], rad, ro, True, 7, sid, 3.0)); sid += 1
    # Cabello 5 + tetrahedron / trine+e2 (m=6 [3^5,4] -> T=7; m=5 [3^4,4] -> T=8)
    for nm, extra in (("tet", tet), ("trine", trine_e2)):
        a_tasks.append((f"cab5_{nm}_exact", "cab5_plus_4out_m6", ac + [extra], 0.0, False, False, 7, sid, 3.5)); sid += 1
        for rad in (0.08, 0.20):
            a_tasks.append((f"cab5_{nm}_r{rad}", "cab5_plus_4out_m6", ac + [extra], rad, False, True, 7, sid, 3.0)); sid += 1
            a_tasks.append((f"cab4_{nm}_r{rad}", "cab4_plus_4out_m5", ac[:4] + [extra], rad, False, True, 8, sid, 3.0)); sid += 1

    print(f"=== Targeted Engine A (distinct-ray guarded): {len(a_tasks)} runs on {args.procs} procs ===", flush=True)
    with Pool(args.procs) as pool:
        a_res = list(pool.map(_work_a, a_tasks))
    a_collapsed = sum(1 for r in a_res if r["n_distinct_rays"] <= 6)
    a_strict = sum(1 for r in a_res if r["strict_valid"])
    a_al45 = sum(1 for r in a_res if r["alarm_lt_45"])
    a_al49 = sum(1 for r in a_res if r["alarm_real_lt_49"])
    print(f"  [A DONE] n={len(a_res)} strict={a_strict} collapsed(<=6 rays)={a_collapsed} "
          f"min_rays={min(r['n_distinct_rays'] for r in a_res)} inW={sum(1 for r in a_res if r['at_I3_in_W'])} "
          f"al45={a_al45} ral49={a_al49}", flush=True)

    # 3. Targeted Engine B (warm-started from Peres-33 7x7, P7(i) 7x7, Real 5x11, Cabello 5x9!)
    Z_p7_donb = C.extract_zero_pattern(A0, B0[1:], zero_tol=1e-9)          # 7x6=42 [3^5, 4]
    Z_p7_dtet = C.extract_zero_pattern(A0, B0[:6], zero_tol=1e-9)          # 7x6=42 [3^6]
    Z_p6_7    = C.extract_zero_pattern(A0[1:], B0, zero_tol=1e-9)          # 6x7=42 [3^6, 4]
    Z_p6_7d1  = C.extract_zero_pattern(A0[:6], B0, zero_tol=1e-9)          # 6x7=42 [3^6, 4] (keep I_3!)
    Z_pi_donb = C.extract_zero_pattern(Ai, Bi[1:], zero_tol=1e-9)          # 7x6=42 [3^5, 4] complex
    Z_pi_6x7  = C.extract_zero_pattern(Ai[1:], Bi, zero_tol=1e-9)          # 6x7=42 [3^6, 4] complex
    # All-real 6x8 = 48 (beating 49!): keep Peres p7[:6] vs B0 + 1 extra ONB/4-out!
    cub6 = np.array([math.sqrt(0.5)*C.unit_vec(v) for v in [(1,1,0),(1,-1,0),(1,0,1),(1,0,-1),(0,1,1),(0,1,-1)]], complex)
    Z_p6_8r   = C.extract_zero_pattern(A0[1:], B0 + [np.eye(3, dtype=complex)], zero_tol=1e-9)
    # All-real 5x9 = 45 seeded from Real 5x11 (drop 2 ONBs, keep 7 ONBs + 2 eight-out!)
    br_9 = [B for B in br if B.shape[0] == 8] + [B for B in br if B.shape[0] == 3][:7]
    Z_r59 = C.extract_zero_pattern(ar, br_9, zero_tol=1e-9)
    # Cabello 5x9 -> replace last 2 ONBs with 1 four-out tet/trine -> 5x8 = 40 [3^7, 4]!
    Z_cab_7_4 = C.extract_zero_pattern(ac, bc[:7] + [trine_e2.conj()], zero_tol=1e-9)
    # Cabello 5x9 -> replace last 3 ONBs with 2 four-out -> 5x8 = 40 [3^6, 4, 4]!
    Z_cab_6_44 = C.extract_zero_pattern(ac, bc[:6] + [trine_e2.conj(), tet.conj()], zero_tol=1e-9)
    # Cabello 5x9 -> 5x8 = 40 [3^7, 6]!
    Z_cab_7_6 = C.extract_zero_pattern(ac, bc[:7] + [cub6.conj()], zero_tol=1e-9)

    b_tasks = [
        # Peres-33 7x7 -> 7x6 = 42 (real & complex, I3 & skew G!)
        ("p33_7x6_donb_R_I3",    7, [3,3,3,3,3,4], False, True,  False, 6, 3, 301, Z_p7_donb, (A0, B0[1:])),
        ("p33_7x6_donb_R_varG",  7, [3,3,3,3,3,4], True,  True,  True,  8, 3, 302, Z_p7_donb, (A0, B0[1:])),
        ("p33_7x6_donb_C_varG",  7, [3,3,3,3,3,4], True,  False, True,  8, 3, 303, Z_p7_donb, (A0, B0[1:])),
        ("p33_7x6_dtet_R_varG",  7, [3]*6,         True,  True,  True,  6, 3, 304, Z_p7_dtet, (A0, B0[:6])),
        ("p33_7x6_dtet_C_varG",  7, [3]*6,         True,  False, True,  6, 3, 305, Z_p7_dtet, (A0, B0[:6])),
        # Peres-33 7x7 -> 6x7 = 42 (drop 1 Alice!)
        ("p33_6x7_d0_R_varG",    6, [3,3,3,3,3,3,4], True, True,  True, 8, 3, 306, Z_p6_7,   (A0[1:], B0)),
        ("p33_6x7_d0_C_varG",    6, [3,3,3,3,3,3,4], True, False, True, 8, 3, 307, Z_p6_7,   (A0[1:], B0)),
        ("p33_6x7_d6_R_varG",    6, [3,3,3,3,3,3,4], True, True,  True, 6, 3, 308, Z_p6_7d1, (A0[:6], B0)),
        ("p33_6x7_mix46_C_varG", 6, [3,3,3,3,4,4,6], True, False, True, 6, 3, 309, None,     None),
        # P7(i) 7x7 -> 7x6 = 42 & 6x7 = 42 (complex!)
        ("p7i_7x6_donb_C_varG",  7, [3,3,3,3,3,4],   True, False, True, 8, 3, 310, Z_pi_donb, (Ai, Bi[1:])),
        ("p7i_6x7_d0_C_varG",    6, [3,3,3,3,3,3,4], True, False, True, 8, 3, 311, Z_pi_6x7,  (Ai[1:], Bi)),
        # ALL-REAL < 49 targets (6x8 = 48, 5x9 = 45, 5x8 = 40!)
        ("real_6x8_p33_I3",      6, [3,3,3,3,3,3,4,3], False, True, False, 6, 3, 312, Z_p6_8r, (A0[1:], B0 + [np.eye(3, dtype=complex)])),
        ("real_6x8_p33_varG",    6, [3,3,3,3,3,3,4,3], True,  True, True,  8, 3, 313, Z_p6_8r, (A0[1:], B0 + [np.eye(3, dtype=complex)])),
        ("real_6x8_4out_varG",   6, [4]*8,             True,  True, True,  6, 3, 314, None,    None),
        ("real_5x9_r511_varG",   5, [B.shape[0] for B in br_9], True, True, True, 8, 3, 315, Z_r59, (ar, br_9)),
        ("real_5x9_mix34_varG",  5, [3,3,3,3,3,4,4,4,4], True, True, True, 6, 3, 316, None,    None),
        ("real_5x8_mix34_varG",  5, [3,3,3,3,4,4,4,4], True,  True, True,  6, 3, 317, None,    None),
        # Cabello 5x9 compressed with 4-out / 6-out POVMs -> 5x8 = 40!
        ("cab_5x8_7onb_trine",   5, [3,3,3,3,3,3,3,4], True, False, True,  8, 3, 318, Z_cab_7_4,  (ac, bc[:7] + [trine_e2.conj()])),
        ("cab_5x8_6onb_2x4out",  5, [3,3,3,3,3,3,4,4], True, False, True,  8, 3, 319, Z_cab_6_44, (ac, bc[:6] + [trine_e2.conj(), tet.conj()])),
        ("cab_5x8_7onb_cub6",    5, [3,3,3,3,3,3,3,6], True, False, True,  6, 3, 320, Z_cab_7_6,  (ac, bc[:7] + [cub6.conj()])),
    ]
    print(f"=== Targeted Engine B: {len(b_tasks)} batches on {args.procs} procs ===", flush=True)
    with Pool(args.procs) as pool:
        b_res = list(pool.map(_work_b, b_tasks))

    tot_p = sum(r["n_patterns_solved"] for r in b_res)
    tot_s = sum(r["n_strict_valid"] for r in b_res)
    tot_nu = sum(r["n_patterns_with_non_unitary_block"] for r in b_res)
    tot_b45 = sum(r["alarms_lt_45"] for r in b_res)
    tot_b49 = sum(r["alarms_real_lt_49"] for r in b_res)
    for r in b_res:
        print(f"  [B {r['tag']:22s}] {r['m']}x{r['n']}={r['product']} {'R' if r['real_only'] else 'C'} "
              f"pats={r['n_patterns_solved']:2d}(str={r['n_strict_valid']:2d}) nonU={r['n_patterns_with_non_unitary_block']:2d} "
              f"str_max={r['best_strict_max_zero_amp']} all_max={r['best_all_max_zero_amp']} "
              f"str_rms={r['best_strict_rms_zero_amp']} al={r['alarms_lt_45']}/{r['alarms_real_lt_49']}", flush=True)

    out = {
        "round": 8,
        "wave": 2,
        "track": "peres_deform_synth",
        "mu_cut": C.MU_CUT_DEFAULT,
        "strict_thresholds": {
            "w_min": STRICT_W_MIN,
            "ov_max": STRICT_OV_MAX,
            "comp_err_max": STRICT_COMP_MAX,
            "s3_min": STRICT_S3_MIN,
        },
        "fd_cross_repulsion": {"rel_err": rel_cr, "max_abs_err": abs_cr, "f0": f_cr, "eps": 1e-6, "n_coords": 40},
        "live_recovery_controls": ctrls,
        "engine_a": {
            "n_runs": len(a_res),
            "n_strict_valid": a_strict,
            "n_soft_only": len(a_res) - a_strict,
            "n_collapsed_le6_rays": a_collapsed,
            "min_distinct_rays": min(r["n_distinct_rays"] for r in a_res),
            "alarms_lt_45": a_al45,
            "alarms_real_lt_49": a_al49,
            "runs": a_res,
        },
        "engine_b": {
            "n_batches": len(b_res),
            "total_patterns_optimized": tot_p,
            "total_strict_valid": tot_s,
            "total_soft_only": tot_p - tot_s,
            "total_patterns_with_non_unitary_3x3_block": tot_nu,
            "alarms_lt_45": tot_b45,
            "alarms_real_lt_49": tot_b49,
            "batches": b_res,
        },
        "total_sec": round(time.time() - t0, 2),
    }
    op = HERE / "results" / "peres_synth_r8.json"
    op.write_text(json.dumps(out, indent=2) + "\n", encoding="utf-8")
    print(f"SAVED {op.name}: A={len(a_res)}({a_strict} strict), B={tot_p}({tot_s} strict), "
          f"al45={a_al45+tot_b45}, ral49={a_al49+tot_b49} ({out['total_sec']}s)", flush=True)


if __name__ == "__main__":
    main()
