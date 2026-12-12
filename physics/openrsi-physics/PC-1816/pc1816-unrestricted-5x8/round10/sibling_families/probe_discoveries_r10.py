#!/usr/bin/env python3
"""Targeted follow-up probe for Round 10 Line 2 discoveries:
1. Full analysis of the newly discovered H_4_2 (C_4 [0,1,2]) real/near-real viable island!
2. True non-maximal W-feasibility optimization for H_3_0 (away from F3), H_3_1, H_4_0 (away from F3).
3. Exact W-polytope extent (all 8 traceless Hermitian directions) for H_4_0(F3), H_4_2(F3), H_5_0(F3).
4. Stronger lower/upper cover checks on H_4_2(F3) extreme nonmax G, H_4_2 real island, H_5_0(F3),
   H_5_1(F3), H_6_2(U_peres_p2).
5. Search for clean small-field algebraic non-maximal-only viable witnesses in H_6_0 (and H_5_0)!
"""
import json
import math
import os
import sys
import time
import warnings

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


def exact_w_box(MC):
    """Maximize and minimize all 8 traceless Hermitian Gell-Mann directions over W(MC)."""
    dirs = [
        ("G00-1/3", np.diag([1.0, 0.0, 0.0])),
        ("G11-1/3", np.diag([0.0, 1.0, 0.0])),
        ("G22-1/3", np.diag([0.0, 0.0, 1.0])),
        ("ReG01", np.array([[0, 1, 0], [1, 0, 0], [0, 0, 0]], dtype=complex)),
        ("ImG01", np.array([[0, -1j, 0], [1j, 0, 0], [0, 0, 0]], dtype=complex)),
        ("ReG02", np.array([[0, 0, 1], [0, 0, 0], [1, 0, 0]], dtype=complex)),
        ("ImG02", np.array([[0, 0, -1j], [0, 0, 0], [1j, 0, 0]], dtype=complex)),
        ("ReG12", np.array([[0, 0, 0], [0, 0, 1], [0, 1, 0]], dtype=complex)),
        ("ImG12", np.array([[0, 0, 0], [0, 0, -1j], [0, 1j, 0]], dtype=complex)),
    ]
    out = {}
    Gs = []
    for name, D in dirs:
        vals = []
        for sgn in (+1.0, -1.0):
            rw = E.solve_W_active(MC, objective_D=sgn * D, max_rounds=40, batch_add=16, tol=1e-9)
            if rw["feasible"] is True and rw["G"] is not None:
                G = rw["G"]; G = (G + G.conj().T) / 2.0; G /= np.trace(G).real
                v = float(np.real(np.trace(D @ G)))
                vals.append(round(v, 7))
                Gs.append((f"{name}_{'+' if sgn>0 else '-'}", G))
            else:
                vals.append(None)
        out[name] = {"max": vals[0], "min": vals[1]}
    return out, Gs


def main():
    cls_map = CS.classify_diagonal_subgroups((3, 4, 5, 6))
    H_by_id = {c["id"]: c for n in (3, 4, 5, 6) for c in cls_map[n]["classes"]}
    w = np.exp(2j * np.pi / 3.0)
    F3 = np.array([[1, 1, 1], [1, w, w**2], [1, w**2, w]], dtype=complex) / math.sqrt(3.0)
    b_f3 = math.asin(1.0 / math.sqrt(3.0))

    out = {}

    print("=== 1. Inspect Newly Discovered H_4_2 Real/Near-Real Viable Island ===", flush=True)
    H42 = H_by_id["H_4_2"]
    h42_probes = [
        ("opt_hit", CS.ckm_unitary(0.653737, 0.610771, 0.780235, 0.000868)),
        ("opt_real_d0", CS.ckm_unitary(0.653737, 0.610771, 0.780235, 0.0)),
        ("real_a0p65_bF3_c45", CS.ckm_unitary(0.65, b_f3, math.pi/4, 0.0)),
        ("real_a0p60_bF3_c45", CS.ckm_unitary(0.60, b_f3, math.pi/4, 0.0)),
        ("real_a0p70_bF3_c45", CS.ckm_unitary(0.70, b_f3, math.pi/4, 0.0)),
        ("real_a0p55_bF3_c45", CS.ckm_unitary(0.55, b_f3, math.pi/4, 0.0)),
        ("real_a0p75_bF3_c45", CS.ckm_unitary(0.75, b_f3, math.pi/4, 0.0)),
        ("real_a0p65_b0p60_c45", CS.ckm_unitary(0.65, 0.60, math.pi/4, 0.0)),
        # Clean exact rational / algebraic real orthogonal matrices near a=0.65, b=0.61, c=pi/4!
        # Note tan(0.65) ~ 0.76, try rational Pythagorean: cos(a)=4/5, sin(a)=3/5 (a=0.643501!)
        # cos(c)=1/sqrt(2), sin(c)=1/sqrt(2) (c=pi/4=0.785398)
        # sin(b)=1/sqrt(3) or sin(b)=4/7 (0.6082) or sin(b)=3/5 (0.6435) or sin(b)=5/9 (0.5890)
        ("alg_345_bF3_c45", CS.ckm_unitary(math.atan2(3, 4), b_f3, math.pi/4, 0.0)),
        ("alg_345_345_c45", CS.ckm_unitary(math.atan2(3, 4), math.atan2(3, 4), math.pi/4, 0.0)),
        ("alg_345_47_c45", CS.ckm_unitary(math.atan2(3, 4), math.asin(4/7), math.pi/4, 0.0)),
        ("alg_345_47_345", CS.ckm_unitary(math.atan2(3, 4), math.asin(4/7), math.atan2(3, 4), 0.0)),
        # Exact rational SO(3) via quaternion (1, x, y, z)!
        ("F3_exact", F3),
    ]
    h42_res = []
    for lbl, U in h42_probes:
        dist, sr, nb = CS.build_FH_U(H42, U)
        MC = PC.build_mc_r8(dist, sr, max_exact=20000)
        cI = PC.make_cone_safe(MC)
        in_I = all(cI.in_K(rm) for rm in MC.rset_masks)
        G_use = None
        w_stat = "live_at_I" if in_I else "dead_at_I"
        if not in_I:
            rw = E.solve_W_active(MC, objective_D=None, max_rounds=35, batch_add=14, tol=1e-9)
            if rw["feasible"] is True and rw["G"] is not None:
                G0 = rw["G"]; G0 = (G0 + G0.conj().T)/2.0; G0 /= np.trace(G0).real
                if E.check_in_W(MC, G0, tol=1e-9)[0]:
                    G_use = G0; w_stat = "dead_at_I_live_W"
                else:
                    w_stat = "W_empty"
            else:
                w_stat = "W_empty"
        row = {"label": lbl, "w_status": w_stat, "nr": MC.nr, "nl": MC.nl}
        if w_stat != "W_empty":
            if G_use is not None:
                row["G_diag"] = [round(float(G_use[i, i].real), 6) for i in range(3)]
                row["G_dist_I"] = round(float(np.linalg.norm(G_use - np.eye(3)/3.0, "fro")), 6)
            cone = PC.make_cone_safe(MC, G=G_use)
            eligs = [MC.elig_word(w0) for w0 in range(MC.nw)]
            hard = sorted(range(MC.nw), key=lambda w0: (eligs[w0].bit_count(), w0))
            clq = E.find_clique(MC, cone, hard[:min(MC.nw, 100)], 25, budget=30000)
            rc = PC.run_cg_rigorous(
                MC, cone, seed_proj=(G_use is None), filter_seeds=(G_use is not None),
                seed_greedy=20, stop_lb=None, seconds=10.0, max_iter=120,
                node_budget=30000, multi_col=4, check_singletons=True, mu_cut=1e-9, return_cols=True,
            )
            row["clq"] = len(clq)
            row["lp_lb"] = round(float(rc["best_lb"]), 6)
            row["lp_ub"] = round(float(rc["lp_restricted"]), 6) if rc["lp_restricted"] is not None else None
            row["cg_comp"] = bool(rc["complete"])
        h42_res.append(row)
        print(f"  H_4_2 [{lbl}]: {row}", flush=True)
    out["h42_island"] = h42_res

    print("\n=== 2. Exact W-Box Extent for H_4_0(F3), H_4_2(F3), H_5_0(F3), H_4_2(alg_345_bF3_c45) ===", flush=True)
    w_boxes = {}
    for hid, lbl, U in [
        ("H_4_0", "F3", F3),
        ("H_4_2", "F3", F3),
        ("H_5_0", "F3", F3),
        ("H_6_0", "F3", F3),
    ]:
        dist, sr, nb = CS.build_FH_U(H_by_id[hid], U)
        MC = PC.build_mc_r8(dist, sr, max_exact=20000)
        box, Gs = exact_w_box(MC)
        w_boxes[f"{hid}_{lbl}"] = box
        print(f"  W-box [{hid}({lbl})]:", flush=True)
        for k, v in box.items():
            print(f"    {k:8s}: min={v['min']}  max={v['max']}", flush=True)
        # For H_4_2(F3), check cover at extreme nonmax state if any!
        if hid == "H_4_2" and lbl == "F3":
            for gname, G in Gs:
                dI = float(np.linalg.norm(G - np.eye(3)/3.0, "fro"))
                if dI > 1e-3:
                    cone = PC.make_cone_safe(MC, G=G)
                    eligs = [MC.elig_word(w0) for w0 in range(MC.nw)]
                    hard = sorted(range(MC.nw), key=lambda w0: (eligs[w0].bit_count(), w0))
                    clq = E.find_clique(MC, cone, hard[:80], 25, budget=25000)
                    rc = PC.run_cg_rigorous(MC, cone, seed_proj=False, filter_seeds=True,
                                            seed_greedy=16, stop_lb=None, seconds=8.0, max_iter=100,
                                            node_budget=25000, multi_col=4, check_singletons=True, mu_cut=1e-9)
                    print(f"    Extreme G ({gname}, dI={dI:.5f}, diag={[round(G[i,i].real,5) for i in range(3)]}): "
                          f"clq={len(clq)} LP=[{rc['best_lb']:.4f}, {rc['lp_restricted']}] comp={rc['complete']}", flush=True)
                    break
    out["w_boxes"] = w_boxes

    print("\n=== 3. Check Clean Exact Algebraic Non-Maximal-Only Viable Witnesses in H_5_0 & H_6_0 ===", flush=True)
    # Remember our exact theorem: for 1-axis H_{n,0}, G_22 >= max(G_00, G_11), and I_3/3 in W <=> U ~ F_3!
    # Look for a super clean algebraic U != F_3 (e.g. over Q(sqrt(3), i) or Q(sqrt(2), i) or Q(i) or rational SO(3)!)
    # with I_3/3 not in W yet some simple diagonal G = diag(p, p, 1-2p) IN W!
    nonmax_cands = [
        # Perturb b from asin(1/sqrt(3)) while keeping a=pi/4, c=pi/4, delta=pi/2 -> U over Q(sqrt(2), i, sqrt(d))!
        # Wait: at a=pi/4, c=pi/4, delta=pi/2:
        # Row 0: (cos(b)/sqrt(2), cos(b)/sqrt(2), sin(b))
        # Let sin(b) = 1/2, cos(b) = sqrt(3)/2 -> ALL entries in Q(sqrt(2), sqrt(3), i) or even better:
        # Let sin(b) = 3/5, cos(b) = 4/5 -> b=0.6435 (very close to b_f3=0.6155!)
        # Wait: with a=pi/4, c=pi/4, sin(b)=3/5, cos(b)=4/5, delta=pi/2 -> only sqrt(2) and i!
        ("b_3_5_d90", CS.ckm_unitary(math.pi/4, math.asin(3/5), math.pi/4, math.pi/2)),
        ("b_1_2_d90", CS.ckm_unitary(math.pi/4, math.asin(1/2), math.pi/4, math.pi/2)),
        ("b_5_9_d90", CS.ckm_unitary(math.pi/4, math.asin(5/9), math.pi/4, math.pi/2)),
        ("b_7_12_d90", CS.ckm_unitary(math.pi/4, math.asin(7/12), math.pi/4, math.pi/2)),
        # Keep sin(b)=1/sqrt(3) (same as F3!), shift delta from pi/2 to e.g. 2pi/3 (still in Q(sqrt(-3))!!):
        # WAIT A SECOND! If a=pi/4, c=pi/4, sin(b)=1/sqrt(3), and e^{i delta} = (1+i*sqrt(3))/2 or (-1+i*sqrt(3))/2
        # -> stays inside Q(sqrt(2), sqrt(3), i)! Wait: at delta = pi/3 (60 deg) or 2pi/3 (120 deg):
        ("F3_d60", CS.ckm_unitary(math.pi/4, b_f3, math.pi/4, math.pi/3)),
        ("F3_d120", CS.ckm_unitary(math.pi/4, b_f3, math.pi/4, 2*math.pi/3)),
        # What about shifting column 2 / row 2 amplitude directly with a=pi/4, c=pi/4, delta=pi/2, sin(b)=1/sqrt(2)?
        ("b_1_s2_d90", CS.ckm_unitary(math.pi/4, math.pi/4, math.pi/4, math.pi/2)),
        # Pure Q(sqrt(3), i) (NO sqrt(2)!): take F3 and rotate rows (0, 2) or (1, 2) by a small rational angle?
        # Even simpler: multiply F3 on the RIGHT by a real rational rotation R_12(theta) in Q(i)? Wait: right rotation changes basis!
        # Multiply F3 on the LEFT by a small rational rotation R_01(theta) or R_02(theta):
        # Wait: left R_02(theta) with cos=12/13, sin=5/13 or cos=4/5, sin=3/5 keeps U in Q(sqrt(3), i) = Q(zeta_12)!!
        ("L_R02_5_13_F3", np.array([[12/13, 0, 5/13], [0, 1, 0], [-5/13, 0, 12/13]]) @ F3),
        ("L_R02_1_10_F3", np.array([[99/101, 0, 20/101], [0, 1, 0], [-20/101, 0, 99/101]]) @ F3),
        # Pure Q(sqrt(-3)) / Q(sqrt(3), i): U = L_R01? No, left R_01 leaves |c_k|^2 = 1/3!
        # What about pure Q(i) unitary (NO sqrt(2), NO sqrt(3)!!)?
        # E.g. U = (1/5) * ... or (1/3) * [[...]]?
        # Wait: U_q_i = (1/3) * [[1+i, 1+i, 1], ...] check norm: 2+2+1=5!
        # (1/sqrt(5))? Better: (1/3) * [[2, 2, 1], ...] (real H0 has norm 3!):
        # Try H0_cplx = diag(1, 1, 1) * H0? No, H0 is real; add i to H0?
        # Try U = (1/3) * [[2, 1, 2i], ...]: wait make unitary in Q(i):
        # v0 = (2, 2, 1)/3, v1 = (2, -1, -2)/3, v2 = (1, -2, 2)/3 (that's H0!). Permute rows so row 2 has (2, -2, 1)?
        # No, in Q(i) with |c_k| all equal? Need |a_k|^2+|b_k|^2+|c_k|^2 = 1 and |c_k| large so G_22 > max(G_00, G_11)!
        # Take U_sym_qi: c_k = (2/3, 2/3, 1/3)? No, check Q(sqrt(-3)) with |c_k|^2 > 1/3!
        # Take B = [[3, 0, 0], [0, 3, 0], [0, 0, 4]]? Wait: apply Gram-Schmidt to F3 with row 2 scaled by t!
        # Wait: if row 2 of F3 is scaled by t -> (1, 1, t), (1, w, t*w^2), (1, w^2, t*w) are NOT orthogonal unless
        # we adjust phases: inner prod = 1 + w + t^2 w^2 = 0 impossible for real t!=1.
        # INSTEAD: scale (row 0, row 1, row 2) of a 3x3 unitary with ALL |c_k| slightly > 1/sqrt(3) using
        # CKM with a=pi/4, c=pi/4, delta=pi/2: |U_{2k}|^2 = (1/2, (1/2)*sin^2(b), (1/2)*cos^2(b))? Wait check!
        ("ckm_35_35_d90", CS.ckm_unitary(math.pi/4, math.asin(3/5), math.pi/4, math.pi/2)),
        ("ckm_45_45_d90", CS.ckm_unitary(math.pi/4, math.asin(1/math.sqrt(3)), math.pi/4, math.pi/2)),
        # Rational ckm with sin(a)=sin(c)=3/5 or 1/sqrt(2), sin(b)=3/5, cos(d)=0 (delta=pi/2):
        # Check exact rational entries in Q(i):
        # cos(a)=3/5, sin(a)=4/5; cos(b)=4/5, sin(b)=3/5; cos(c)=3/5, sin(c)=4/5; delta=pi/2 -> U in Q(i)!!
        ("Qi_345_345_345_d90", CS.ckm_unitary(math.atan2(4, 3), math.atan2(3, 4), math.atan2(4, 3), math.pi/2)),
        ("Qi_345_512_345_d90", CS.ckm_unitary(math.atan2(4, 3), math.atan2(5, 12), math.atan2(4, 3), math.pi/2)),
        ("Qi_345_724_345_d90", CS.ckm_unitary(math.atan2(4, 3), math.atan2(7, 24), math.atan2(4, 3), math.pi/2)),
        ("Qi_435_345_435_d90", CS.ckm_unitary(math.atan2(3, 4), math.atan2(3, 4), math.atan2(3, 4), math.pi/2)),
        ("Qi_435_512_435_d90", CS.ckm_unitary(math.atan2(3, 4), math.atan2(5, 12), math.atan2(3, 4), math.pi/2)),
        ("Qi_2021_1235_2021_d90", CS.ckm_unitary(math.atan2(20, 21), math.atan2(12, 35), math.atan2(20, 21), math.pi/2)),
        ("Qi_2021_2021_2021_d90", CS.ckm_unitary(math.atan2(20, 21), math.atan2(20, 21), math.atan2(20, 21), math.pi/2)),
        # Near F3 = (0.7854, 0.6155, 0.7854, pi/2) in Q(i):
        # atan2(20, 21) = 0.7610! atan2(3, 4) = 0.6435! atan2(21, 20) = 0.8098!
        ("Qi_2021_345_2021_d90", CS.ckm_unitary(math.atan2(20, 21), math.atan2(3, 4), math.atan2(20, 21), math.pi/2)),
        ("Qi_2120_345_2120_d90", CS.ckm_unitary(math.atan2(21, 20), math.atan2(3, 4), math.atan2(21, 20), math.pi/2)),
        ("Qi_2021_512_2120_d90", CS.ckm_unitary(math.atan2(20, 21), math.atan2(5, 12), math.atan2(21, 20), math.pi/2)),
    ]
    nm_res = []
    for hid in ("H_5_0", "H_6_0"):
        Hc = H_by_id[hid]
        for lbl, U in nonmax_cands:
            dist, sr, nb = CS.build_FH_U(Hc, U)
            if nb < Hc["m"]:
                continue
            MC = PC.build_mc_r8(dist, sr, max_exact=8500)
            cI = PC.make_cone_safe(MC)
            in_I = all(cI.in_K(rm) for rm in MC.rset_masks)
            if in_I:
                continue  # we want STRICTLY non-maximal-only (I_3/3 not in W, W != empty)!
            rw = E.solve_W_active(MC, objective_D=None, max_rounds=35, batch_add=14, tol=1e-9)
            if rw["feasible"] is True and rw["G"] is not None:
                G0 = rw["G"]; G0 = (G0 + G0.conj().T)/2.0; G0 /= np.trace(G0).real
                if E.check_in_W(MC, G0, tol=1e-9)[0]:
                    # Also check if a simple diagonal G = diag(p, p, 1-2p) works!
                    diag_hit = None
                    for p_num, q_den in [(1, 4), (3, 10), (7, 24), (2, 7), (5, 18), (4, 15), (9, 32), (11, 36)]:
                        Gd = np.diag([p_num/q_den, p_num/q_den, 1.0 - 2*p_num/q_den]).astype(complex)
                        if E.check_in_W(MC, Gd, tol=1e-9)[0]:
                            diag_hit = f"diag({p_num}/{q_den}, {p_num}/{q_den}, {q_den-2*p_num}/{q_den})"
                            break
                    # Check min margin at G0
                    m_G0 = E.check_in_W(MC, G0, tol=1e-9)[1]
                    row = {
                        "id": hid, "label": lbl, "nr": MC.nr, "nl": MC.nl,
                        "G0_diag": [round(float(G0[i, i].real), 6) for i in range(3)],
                        "G0_off": round(float(np.linalg.norm(G0 - np.diag(np.diag(G0)))), 6),
                        "G0_margin": round(float(m_G0), 7) if m_G0 is not None else None,
                        "diag_hit": diag_hit,
                    }
                    nm_res.append(row)
                    print(f"  NONMAX-ONLY [{hid} | {lbl}]: {row}", flush=True)
    out["nonmax_only_algebraic"] = nm_res

    print("\n=== 4. True Non-Maximal W-Search (Sampling Diagonal + General G) for H_3_0, H_3_1, H_4_0 ===", flush=True)
    # Test 150 dense perturbations / random points across U(3) specifically checking solve_W_active!
    rng = np.random.default_rng(314159)
    true_w_scan = {}
    for hid in ("H_3_0", "H_3_1", "H_4_0"):
        Hc = H_by_id[hid]
        live = 0; checked = 0; min_bad_frac = 1.0
        for t in range(80):
            if t < 20:
                # Near F3 with eps in [0.002, 0.25]
                dv = rng.normal(size=4); dv /= np.linalg.norm(dv)
                p = np.array([math.pi/4, b_f3, math.pi/4, math.pi/2]) + rng.uniform(0.002, 0.25) * dv
                U = CS.ckm_unitary(*p)
            elif t < 50:
                # Haar complex U(3)
                Z = rng.normal(size=(3, 3)) + 1j * rng.normal(size=(3, 3))
                Q, R = np.linalg.qr(Z)
                U = Q @ np.diag(np.diag(R) / np.abs(np.diag(R)))
            else:
                # Haar real SO(3)
                Z = rng.normal(size=(3, 3))
                Q, R = np.linalg.qr(Z)
                U = Q @ np.diag(np.sign(np.diag(R)))
                if np.linalg.det(U) < 0:
                    U[:, 0] *= -1
            dist, sr, nb = CS.build_FH_U(Hc, U)
            if nb < Hc["m"]:
                continue
            checked += 1
            MC = PC.build_mc_r8(dist, sr, max_exact=8500)
            rw = E.solve_W_active(MC, objective_D=None, max_rounds=30, batch_add=14, tol=1e-9)
            if rw["feasible"] is True and rw["G"] is not None:
                G0 = rw["G"]; G0 = (G0 + G0.conj().T)/2.0; G0 /= np.trace(G0).real
                if E.check_in_W(MC, G0, tol=1e-9)[0]:
                    live += 1
                    print(f"  !!! ALERT: {hid} t={t} W_NONEMPTY! diag={[round(G0[i,i].real,5) for i in range(3)]}", flush=True)
        true_w_scan[hid] = {"checked": checked, "W_nonempty": live}
        print(f"  True-W scan [{hid}]: checked={checked}, W_nonempty={live}", flush=True)
    out["true_w_scan_nonmax"] = true_w_scan

    p_out = os.path.join(HERE, "results", "sibling_probe_discoveries_r10.json")
    with open(p_out, "w") as f:
        json.dump(out, f, indent=2)
    print(f"\nSaved {p_out}")


if __name__ == "__main__":
    main()
