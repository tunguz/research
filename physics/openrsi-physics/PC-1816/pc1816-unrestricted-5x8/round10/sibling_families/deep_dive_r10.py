#!/usr/bin/env python3
"""Phase 2B Deep-Dive for Round 10 Line 2 (round10/sibling_families/):
1. Exact LP* / MILP / clique / W-dimension analysis of ALL standout algebraic & best viable hits:
   - H_3_0(F3) (Hesse 4x12 control), H_4_1(F3) (Cabello 5x9 control), H_4_1(H0) (Real 5x11 control),
     H_6_0(F3) (F7 7x7 control)
   - H_4_0(F3), H_4_2(F3) (m=5 cyclic C_4 at Fourier F_3!)
   - H_5_0(F3), H_5_1(F3), H_5_1(U_peres_p1) (m=6 cyclic C_5!)
   - H_6_1(F3), H_6_1(H0), H_6_2(U_peres_p2), H_6_2(U_ico_p1), H_6_2(F3slice_d180) (m=7 C_6!)
   - Non-maximal-only viable standouts in H_5_0, H_5_1, H_6_0, H_6_1, H_6_2!
2. Local continuous optimization of viability margin (Nelder-Mead on max_w (-margin(G, K(w))))
   hunting for:
   - ANY non-Hesse viable m=4 in H_3_0 (away from F_3) or H_3_1 (anywhere!)
   - Viable islands in H_4_0 and H_4_2 (around F_3 and from best near-viable starts!)
   - High-incidence / low-cover points in H_5_0, H_5_1, H_6_0, H_6_1, H_6_2 (testing small perturbations
     around F_3 and searching for any <= 44 game or new 5x9 / 6x8 / 7x7 game!).
"""
import itertools
import json
import math
import os
import sys
import time
import warnings
from concurrent.futures import ProcessPoolExecutor

for _v in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "VECLIB_MAXIMUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[_v] = "1"
warnings.filterwarnings("ignore")

import numpy as np
from scipy.optimize import minimize

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
for p in (
    os.path.join(ROOT, "round4", "lib8to11"),
    os.path.join(ROOT, "round5", "lib8to11"),
    os.path.join(ROOT, "round8", "hunt_alg_povm"),
    os.path.join(ROOT, "search"),
):
    if p not in sys.path:
        sys.path.insert(0, p)

import engine as E
import povm_core_r8 as PC
from cover import milp_min_cover

sys.path.insert(0, HERE)
import classify_and_scan_r10 as CS


def analyze_standout(H_class, label, U, G_override=None, cg_sec=18.0):
    """Detailed analysis of a single (H_class, U): W extent, exact LP*, clique LB, MILP UB."""
    t0 = time.time()
    distinct, s_ridx, nb = CS.build_FH_U(H_class, U)
    m = H_class["m"]
    if nb < m:
        return {"id": H_class["id"], "label": label, "degenerate": True, "nb": nb}
    MC = PC.build_mc_r8(distinct, s_ridx, max_exact=20000)
    coneI = PC.make_cone_safe(MC)
    in_I = all(coneI.in_K(rm) for rm in MC.rset_masks)
    G_use = None
    w_status = "live_at_I" if in_I else "dead_at_I"
    if not in_I:
        if G_override is not None:
            G_use = G_override
            w_status = "dead_at_I_live_W"
        else:
            rw = E.solve_W_active(MC, objective_D=None, max_rounds=35, batch_add=14, tol=1e-9)
            if rw["feasible"] is True:
                G0 = rw["G"]; G0 = (G0 + G0.conj().T) / 2.0; G0 /= np.trace(G0).real
                if E.check_in_W(MC, G0, tol=1e-9)[0]:
                    G_use = G0; w_status = "dead_at_I_live_W"
                else:
                    return {"id": H_class["id"], "label": label, "w_status": "W_empty_or_bnd"}
            else:
                return {"id": H_class["id"], "label": label, "w_status": "W_empty"}

    # Check W extent (sample extreme G in W!)
    wst, gs = PC.sample_extreme_W(MC, n_dirs=8, seed=7)
    max_dI = max((float(np.linalg.norm(G - np.eye(3)/3.0, "fro")) for G in gs), default=0.0)

    cone = PC.make_cone_safe(MC, G=G_use)
    eligs = [MC.elig_word(w) for w in range(MC.nw)]
    hard = sorted(range(MC.nw), key=lambda w: (eligs[w].bit_count(), w))
    clq = E.find_clique(MC, cone, hard[:min(MC.nw, 100)], 25, budget=35000)
    rc = PC.run_cg_rigorous(
        MC, cone, seed_proj=(G_use is None), filter_seeds=(G_use is not None),
        seed_greedy=24, stop_lb=None, seconds=cg_sec, max_iter=150,
        node_budget=40000, multi_col=5, check_singletons=True, mu_cut=1e-9, return_cols=True,
    )
    cols = rc.get("cols", [])
    milp_val = None
    if len(cols) <= 3000 and rc["lp_restricted"] is not None:
        kv, _ = milp_min_cover(cols, MC.nw, time_limit=8.0)
        if kv is not None:
            milp_val = int(kv)
    max_inc, n_ge3, inc_hist = PC.line_inc_stats(MC)
    res = {
        "id": H_class["id"], "group": H_class["group_type"], "gen": H_class["generator"],
        "m": m, "label": label, "w_status": w_status,
        "nr": MC.nr, "nl": MC.nl, "nw": MC.nw, "comp": MC.is_complete,
        "max_inc": max_inc, "n_inc_ge3": n_ge3, "inc_hist": inc_hist,
        "n_extreme_G": len(gs), "max_W_dist_I": round(max_dI, 6),
        "clique_lb": len(clq),
        "lp_lb": round(float(rc["best_lb"]), 6),
        "lp_ub": round(float(rc["lp_restricted"]), 6) if rc["lp_restricted"] is not None else None,
        "cg_complete": bool(rc["complete"]),
        "milp_ub": milp_val,
        "n_cols": len(cols),
        "sec": round(time.time() - t0, 2),
    }
    print(f"  [{H_class['id']} | {label}] m={m} nr={MC.nr} nl={MC.nl} max_inc={max_inc} | "
          f"W_ext={len(gs)} (max_dI={res['max_W_dist_I']}) | clq={len(clq)} "
          f"LP=[{res['lp_lb']}, {res['lp_ub']}] (comp={res['cg_complete']}) MILP={milp_val} | {res['sec']}s", flush=True)
    return res


def viability_loss_at_U(H_class, params, at_I_only=False):
    """Continuous nonnegative viability objective for U = ckm(a,b,c,delta):
    0 iff G in W_C(F_H(U)) (using worst-word margin via word_margin_dual at G = I_3/3
    or best G from active W-SOCP)!"""
    a, b, c, d = params
    # Keep inside valid box smoothly via reflection/wrapping
    a = abs(a) % (math.pi / 2)
    b = abs(b) % (math.pi / 2)
    c = abs(c) % (math.pi / 2)
    d = abs(d) % math.pi
    U = CS.ckm_unitary(a, b, c, d)
    distinct, s_ridx, nb = CS.build_FH_U(H_class, U, tol=1e-7)
    if nb < H_class["m"]:
        return 10.0  # penalize degenerate collapse!
    MC = PC.build_mc_r8(distinct, s_ridx, max_exact=8500)
    coneI = PC.make_cone_safe(MC)
    # Count dead words + worst margin at I_3/3 (fast smooth surrogate!)
    worst = 0.0
    n_dead = 0
    for rm in MC.rset_masks:
        if not coneI.in_K(rm):
            n_dead += 1
            val, _ = coneI.word_margin_dual(rm)
            if -val > worst:
                worst = -val
    if n_dead == 0:
        return 0.0
    if at_I_only:
        return worst + 1e-4 * (n_dead / MC.nw)
    # Also test whether ANY non-max G is feasible (if close at I_3/3!)
    if n_dead / MC.nw < 0.25:
        rw = E.solve_W_active(MC, objective_D=None, max_rounds=25, batch_add=14, tol=1e-9)
        if rw["feasible"] is True:
            G0 = rw["G"]; G0 = (G0 + G0.conj().T) / 2.0; G0 /= np.trace(G0).real
            if E.check_in_W(MC, G0, tol=1e-9)[0]:
                return 0.0
    return worst + 1e-4 * (n_dead / MC.nw)


def run_viability_opt_worker(args):
    H_class, start_label, p0, maxiter = args
    t0 = time.time()
    best_val = [1e9]
    best_p = [list(p0)]
    evals = [0]
    def obj(x):
        evals[0] += 1
        v = viability_loss_at_U(H_class, x, at_I_only=False)
        if v < best_val[0]:
            best_val[0] = v
            best_p[0] = [float(z) for z in x]
        return v
    res = minimize(obj, np.array(p0, dtype=float), method="Nelder-Mead",
                   options={"maxiter": maxiter, "xatol": 1e-4, "fatol": 1e-6})
    # Final exact W check on best_p
    a, b, c, d = [abs(z) % (math.pi / 2) for z in best_p[0][:3]] + [abs(best_p[0][3]) % math.pi]
    U = CS.ckm_unitary(a, b, c, d)
    distinct, s_ridx, nb = CS.build_FH_U(H_class, U)
    w_live = False
    if nb == H_class["m"]:
        MC = PC.build_mc_r8(distinct, s_ridx, max_exact=8500)
        rw = E.solve_W_active(MC, objective_D=None, max_rounds=35, batch_add=14, tol=1e-9)
        w_live = (rw["feasible"] is True)
    return {
        "id": H_class["id"], "start": start_label,
        "best_loss": round(best_val[0], 7), "best_params": [round(z, 6) for z in (a, b, c, d)],
        "nb": nb, "W_nonempty": bool(w_live), "evals": evals[0], "sec": round(time.time() - t0, 2),
    }


def main():
    cls_map = CS.classify_diagonal_subgroups((3, 4, 5, 6))
    H_by_id = {c["id"]: c for n in (3, 4, 5, 6) for c in cls_map[n]["classes"]}

    w = np.exp(2j * np.pi / 3.0)
    F3 = np.array([[1, 1, 1], [1, w, w**2], [1, w**2, w]], dtype=complex) / math.sqrt(3.0)
    H0 = np.array([[1, 2, 2], [2, 1, -2], [2, -2, 1]], dtype=complex) / 3.0
    phi = (1.0 + math.sqrt(5.0)) / 2.0
    U_ico = np.array([[1, -1/phi, phi], [phi, 1, -1/phi], [-1/phi, phi, 1]], dtype=complex) / 2.0
    s2 = math.sqrt(2.0)
    U_peres1 = np.array([[1/s2, 1/s2, 0], [1/2, -1/2, 1/s2], [1/2, -1/2, -1/s2]], dtype=complex).T
    b_f3 = math.asin(1.0 / math.sqrt(3.0))

    print("=== 1. Exact Cover & W-Extent Analysis of Standout Algebraic & Viable Hits ===", flush=True)
    standouts = [
        # Positive controls
        ("H_3_0", "F3 (Hesse 4x12 ctrl)", F3),
        ("H_4_1", "F3 (Cabello 5x9 ctrl)", F3),
        ("H_4_1", "H0 (Real 5x11 ctrl)", H0),
        ("H_6_0", "F3 (Fourier F7 7x7 ctrl)", F3),
        # Cyclic C_4 (m=5)
        ("H_4_0", "F3 (C4_1axis)", F3),
        ("H_4_2", "F3 (C4_1i-1)", F3),
        # Cyclic C_5 (m=6 — sum-14 / 6x7 targets!)
        ("H_5_0", "F3 (C5_1axis)", F3),
        ("H_5_0", "F3slice_d75 (nonmax)", CS.ckm_unitary(math.pi/4, b_f3, math.pi/4, math.radians(75))),
        ("H_5_0", "sym_eq_0.30 (nonmax)", CS.ckm_unitary(math.pi/4, 0.30, math.pi/4, math.pi/2)),
        ("H_5_1", "F3 (C5_12)", F3),
        ("H_5_1", "U_peres_p1", U_peres1[[1, 2, 0], :]),
        ("H_5_1", "H0 (nonmax)", H0),
        # Cyclic C_6 (m=7)
        ("H_6_0", "F3slice_d75 (nonmax)", CS.ckm_unitary(math.pi/4, b_f3, math.pi/4, math.radians(75))),
        ("H_6_1", "F3 (Hesse4+3 E57!)", F3),
        ("H_6_1", "F3slice_d0 (real)", CS.ckm_unitary(math.pi/4, b_f3, math.pi/4, 0.0)),
        ("H_6_1", "H0", H0),
        ("H_6_2", "U_peres_p2", U_peres1[[2, 0, 1], :]),
        ("H_6_2", "U_ico_p1", U_ico[[1, 2, 0], :]),
        ("H_6_2", "F3slice_d180 (real)", CS.ckm_unitary(math.pi/4, b_f3, math.pi/4, math.pi)),
    ]
    standout_results = []
    for hid, lbl, U in standouts:
        standout_results.append(analyze_standout(H_by_id[hid], lbl, U, cg_sec=14.0))

    print("\n=== 2. Check Neighboring Viability Around F3 for H_3_0, H_4_0, H_4_2, H_5_0, H_6_0 ===", flush=True)
    # Test small radial perturbations eps = 0.01, 0.03, 0.08 around F3 = (pi/4, asin(1/sqrt(3)), pi/4, pi/2)
    f3_p = np.array([math.pi/4, b_f3, math.pi/4, math.pi/2])
    rng = np.random.default_rng(77)
    f3_nbhd = {}
    for hid in ("H_3_0", "H_4_0", "H_4_2", "H_5_0", "H_6_0"):
        Hc = H_by_id[hid]
        rows = []
        for eps in (0.005, 0.02, 0.05, 0.12):
            live_I = 0; live_W = 0; dead = 0
            for t in range(10):
                dv = rng.normal(size=4); dv /= np.linalg.norm(dv)
                p = f3_p + eps * dv
                U = CS.ckm_unitary(*p)
                dist, sr, nb = CS.build_FH_U(Hc, U)
                MC = PC.build_mc_r8(dist, sr, max_exact=8500)
                cI = PC.make_cone_safe(MC)
                if all(cI.in_K(rm) for rm in MC.rset_masks):
                    live_I += 1
                else:
                    rw = E.solve_W_active(MC, objective_D=None, max_rounds=30, batch_add=14, tol=1e-9)
                    if rw["feasible"] is True:
                        G0 = rw["G"]; G0 = (G0 + G0.conj().T)/2.0; G0 /= np.trace(G0).real
                        if E.check_in_W(MC, G0, tol=1e-9)[0]:
                            live_W += 1
                        else:
                            dead += 1
                    else:
                        dead += 1
            rows.append({"eps": eps, "live_I": live_I, "live_W_only": live_W, "W_empty": dead})
        f3_nbhd[hid] = rows
        print(f"  {hid} F3-nbhd: {rows}", flush=True)

    print("\n=== 3. Continuous Viability Optimization (Nelder-Mead, 4 workers) for H_3_0, H_3_1, H_4_0, H_4_2 ===", flush=True)
    opt_jobs = []
    rng2 = np.random.default_rng(2026)
    for hid in ("H_3_0", "H_3_1", "H_4_0", "H_4_2"):
        Hc = H_by_id[hid]
        # 4 random starts + 2 structured starts (avoiding F3 for H_3_0/H_4_0/H_4_2!)
        starts = [
            ("real_sym", [math.pi/4, b_f3, math.pi/4, 0.0]),
            ("mid_cplx", [0.6, 0.5, 0.9, 1.1]),
        ]
        for k in range(4):
            starts.append((f"rand_{k}", [rng2.uniform(0.15, 1.4), rng2.uniform(0.15, 1.4),
                                         rng2.uniform(0.15, 1.4), rng2.uniform(0.1, 3.0)]))
        for sl, p0 in starts:
            opt_jobs.append((Hc, sl, p0, 55))
    with ProcessPoolExecutor(max_workers=4) as ex:
        opt_results = list(ex.map(run_viability_opt_worker, opt_jobs))
    for r in opt_results:
        print(f"  OPT [{r['id']}/{r['start']}]: loss={r['best_loss']} W_nonempty={r['W_nonempty']} "
              f"params={r['best_params']} evals={r['evals']} {r['sec']}s", flush=True)

    out = {
        "standout_results": standout_results,
        "f3_neighborhood": f3_nbhd,
        "viability_opt": opt_results,
    }
    p_out = os.path.join(HERE, "results", "sibling_deep_dive_r10.json")
    with open(p_out, "w") as f:
        json.dump(out, f, indent=2)
    print(f"\nSaved {p_out}")


if __name__ == "__main__":
    main()
