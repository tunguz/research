#!/usr/bin/env python3
"""Round 11 Line 3 (round11/order5_m6/) — Phase A:
Dense 4D/3D/boundary/F3-nbhd mapping + clique-minimization optimization + all-state diagnostics
for BOTH unique S_3-inequivalent order-5 diagonal phase families (m = 6, target 6x7 = 42 < 45):
  - H_5_0 = <diag(1, 1, zeta_5)>   (1-axis order-5; Thm S2 proves I_3/3 in W_C => U ~ F_3)
  - H_5_1 = <diag(1, zeta_5, zeta_5^2)>  (non-1-axis order-5; G_24 fundamental domain Q_+ U Q_-)

Runs on <= 4 processes (single-threaded BLAS). Immediately flags any alarm (omega <= 7 or min_POVM <= 7).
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

import cvxpy as cp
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

Z5 = np.exp(2j * np.pi / 5.0)
H50_ELEMS = [(0, 0, k) for k in range(5)]
H51_ELEMS = [(0, k, (2 * k) % 5) for k in range(5)]


def u_from_half_angles(t1, t2, t3, t4, sc, swap01=False):
    """Exact rational half-angle CKM unitary:
    c(t)=(1-t^2)/(1+t^2), s(t)=2t/(1+t^2), cos(d)=sc*c(t4), sin(d)=s(t4).
    If swap01=True (for H_5_1 fundamental domain), swaps rows 0 <-> 1 so row 1 is the canonical fixed row!"""
    c1, s1 = (1 - t1*t1)/(1 + t1*t1), 2*t1/(1 + t1*t1)
    c2, s2 = (1 - t2*t2)/(1 + t2*t2), 2*t2/(1 + t2*t2)
    c3, s3 = (1 - t3*t3)/(1 + t3*t3), 2*t3/(1 + t3*t3)
    cd = sc * (1 - t4*t4)/(1 + t4*t4)
    sd = 2*t4/(1 + t4*t4)
    e = complex(cd, sd)
    R12 = np.array([[c1, s1, 0], [-s1, c1, 0], [0, 0, 1]], dtype=complex)
    R13 = np.array([[c2, 0, s2], [0, 1, 0], [-s2, 0, c2]], dtype=complex)
    D = np.diag([1.0, e, 1.0])
    R23 = np.array([[1, 0, 0], [0, c3, s3], [0, -s3, c3]], dtype=complex)
    U = R23 @ D @ R13 @ R12
    if swap01:
        U = U[[1, 0, 2], :]
    return U


def build_FH5(fam, U, tol=1e-7):
    """Build 6 bases {I_3} U {D U : D in H} for fam in ('H_5_0', 'H_5_1')."""
    elems = H50_ELEMS if fam == "H_5_0" else H51_ELEMS
    bases = [np.eye(3, dtype=complex)]
    for e in elems:
        D = np.diag([Z5 ** e[0], Z5 ** e[1], Z5 ** e[2]])
        bases.append(D @ U)
    distinct = []
    s_ridx = []
    for B in bases:
        ri = []
        for col in range(3):
            v = B[:, col]
            v = v / np.linalg.norm(v)
            found = -1
            for idx, u in enumerate(distinct):
                if abs(np.vdot(u, v)) > 1.0 - tol:
                    found = idx
                    break
            if found < 0:
                found = len(distinct)
                distinct.append(v)
            ri.append(found)
        s_ridx.append(ri)
    nb = len({frozenset(r) for r in s_ridx})
    return distinct, s_ridx, nb


def eval_point_worker(args):
    """Evaluate a single (fam, cat, label, U) point: viability (I_3/3 and W_C), clique omega, kpart(7) if needed."""
    fam, cat, label, U = args
    dist, sr, nb = build_FH5(fam, U)
    if nb < 6:
        return {"fam": fam, "cat": cat, "label": label, "status": "degenerate", "nb": nb}
    MC = PC.build_mc_r8(dist, sr, max_exact=12000)
    coneI = PC.make_cone_safe(MC)
    dead_I = sum(1 for rm in MC.rset_masks if not coneI.in_K(rm))
    G_use = None
    if dead_I == 0:
        status = "live_I"
    else:
        # Check arbitrary G in W_C!
        rw = E.solve_W_active(MC, objective_D=None, max_rounds=30, batch_add=16, tol=1e-9)
        if rw["feasible"] is True and rw["G"] is not None:
            G0 = rw["G"]
            G0 = (G0 + G0.conj().T) / 2.0
            G0 /= float(np.trace(G0).real)
            if E.check_in_W(MC, G0, tol=1e-9)[0]:
                G_use = G0
                status = "live_W_only"
            else:
                return {"fam": fam, "cat": cat, "label": label, "status": "W_empty", "dead_I": dead_I, "nl": MC.nl}
        else:
            return {"fam": fam, "cat": cat, "label": label, "status": "W_empty", "dead_I": dead_I, "nl": MC.nl}

    # Viable! Compute clique LB (target >= 8 closes 6x7 immediately!)
    cone = PC.make_cone_safe(MC, G=G_use)
    eligs = [MC.elig_word(w) for w in range(MC.nw)]
    hard = sorted(range(MC.nw), key=lambda w: (eligs[w].bit_count(), w))
    # Search for clique up to cap=20!
    clq = E.find_clique(MC, cone, hard[:140], 20, budget=35000)
    omega = len(clq)
    excluded_K7 = (omega >= 8)
    kpart_ok = None
    lp_lb = float(omega)
    if not excluded_K7:
        # Try wider clique search across ALL 729 words, then kpart_refute(7) + CG!
        clq2 = E.find_clique(MC, cone, hard, 20, budget=80000)
        omega = max(omega, len(clq2))
        lp_lb = float(omega)
        if omega >= 8:
            excluded_K7 = True
        else:
            kp = PC.kpart_refute_r8(MC, cone, K=7, max_nodes=40000, sec_limit=15.0)
            kpart_ok = bool(kp.get("refuted", False))
            if kpart_ok:
                excluded_K7 = True
            else:
                rc = PC.run_cg_rigorous(
                    MC, cone, seed_proj=(G_use is None), filter_seeds=(G_use is not None),
                    seed_greedy=24, stop_lb=7.01, seconds=18.0, max_iter=150,
                    node_budget=40000, multi_col=5, check_singletons=True, mu_cut=1e-9,
                )
                lp_lb = max(lp_lb, float(rc["best_lb"]))
                if lp_lb > 7.0 + 1e-6:
                    excluded_K7 = True

    dI = 0.0 if G_use is None else float(np.linalg.norm(G_use - np.eye(3) / 3.0, "fro"))
    return {
        "fam": fam, "cat": cat, "label": label, "status": status,
        "nr": MC.nr, "nl": MC.nl, "omega": omega, "lp_lb": round(lp_lb, 5),
        "excluded_K7": excluded_K7, "kpart_refuted": kpart_ok,
        "alarm": (not excluded_K7), "dI": round(dI, 6),
        "G_diag": [round(float((np.eye(3)/3 if G_use is None else G_use)[i, i].real), 5) for i in range(3)],
    }


def make_test_grid(fam):
    """Build dense reproducible test grid on the exact fundamental domain for fam in ('H_5_0', 'H_5_1')."""
    swap01 = (fam == "H_5_1")
    rng = np.random.default_rng(11050 if fam == "H_5_0" else 11051)
    pts = []

    # 1. Algebraic seeds (F3, H0, Peres, Ico, Fourier 1-param slice)
    w = np.exp(2j * np.pi / 3.0)
    F3 = np.array([[1, 1, 1], [1, w, w**2], [1, w**2, w]], dtype=complex) / math.sqrt(3.0)
    H0 = np.array([[1, 2, 2], [2, 1, -2], [2, -2, 1]], dtype=complex) / 3.0
    phi = (1.0 + math.sqrt(5.0)) / 2.0
    U_ico = np.array([[1, -1/phi, phi], [phi, 1, -1/phi], [-1/phi, phi, 1]], dtype=complex) / 2.0
    s2 = math.sqrt(2.0)
    U_peres = np.array([[1/s2, 1/s2, 0], [1/2, -1/2, 1/s2], [1/2, -1/2, -1/s2]], dtype=complex).T
    pts.append((fam, "algebraic", "F3", F3))
    pts.append((fam, "algebraic", "H0", H0))
    for p_idx, perm in enumerate([(0, 1, 2), (1, 2, 0), (2, 0, 1)]):
        pts.append((fam, "algebraic", f"U_ico_p{p_idx}", U_ico[list(perm), :]))
        pts.append((fam, "algebraic", f"U_peres_p{p_idx}", U_peres[list(perm), :]))
    # Fourier / Hadamard 1-param delta slice at F3 moduli (t1=sqrt(2)-1, t2=(sqrt(3)-1)/sqrt(2)? No, tan(asin(1/sqrt(3))/2) = sqrt(3)-sqrt(2)!)
    t_45 = math.sqrt(2.0) - 1.0
    t_b = math.tan(math.asin(1.0 / math.sqrt(3.0)) / 2.0)
    for deg in range(0, 181, 10):
        ang = math.radians(deg)
        # Convert ang in [0, pi] to (t4, sc)
        if deg <= 90:
            t4, sc = math.tan(ang / 2.0), 1
        else:
            t4, sc = math.tan((math.pi - ang) / 2.0), -1
        pts.append((fam, "fourier_slice", f"F3_d{deg}", u_from_half_angles(t_45, t_b, t_45, t4, sc, swap01=swap01)))

    # 2. F_3 neighborhood zoom (40 random 4D directions at eps in {0.01, 0.04, 0.10, 0.20})
    f3_t = np.array([t_45, t_b, t_45, 1.0])
    for eps in (0.01, 0.04, 0.10, 0.20):
        for k in range(10):
            dv = rng.normal(size=4)
            dv /= np.linalg.norm(dv)
            # For t4 near 1, handle sc flip smoothly
            nt = f3_t + eps * dv
            t1 = float(np.clip(nt[0], 0.001, 0.416))
            t2 = float(np.clip(nt[1], 0.001, 0.333))
            t3 = float(np.clip(nt[2], 0.001, 0.416))
            if nt[3] <= 1.0:
                t4, sc = float(np.clip(nt[3], 0.0, 1.0)), 1
            else:
                t4, sc = float(np.clip(2.0 - nt[3], 0.0, 1.0)), -1
            pts.append((fam, "f3_nbhd", f"eps{eps}_{k}", u_from_half_angles(t1, t2, t3, t4, sc, swap01=swap01)))

    # 3. Dense 4D complex U(3) fundamental domain (360 random + structured grid points)
    # Structured 3x3x3x3x2 = 162 interior grid + 240 uniform random in Q_+ U Q_-!
    for t1 in (0.12, 0.26, 0.39):
        for t2 in (0.09, 0.20, 0.30):
            for t3 in (0.12, 0.26, 0.39):
                for t4 in (0.25, 0.65, 0.95):
                    for sc in (+1, -1):
                        pts.append((fam, "grid_4d", f"g_{t1}_{t2}_{t3}_{t4}_{sc}",
                                    u_from_half_angles(t1, t2, t3, t4, sc, swap01=swap01)))
    for k in range(240):
        t1 = rng.uniform(0.0, 5.0 / 12.0)
        t2 = rng.uniform(0.0, 1.0 / 3.0)
        t3 = rng.uniform(0.0, 5.0 / 12.0)
        t4 = rng.uniform(0.0, 1.0)
        sc = 1 if k % 2 == 0 else -1
        pts.append((fam, "rand_4d", f"r4d_{k}", u_from_half_angles(t1, t2, t3, t4, sc, swap01=swap01)))

    # 4. Dense 3D real O(3) slice (t4 = 0, sc in {+1, -1}: 250 points!)
    for t1 in (0.08, 0.18, 0.28, 0.36, 0.41):
        for t2 in (0.06, 0.14, 0.22, 0.29, 0.325):
            for t3 in (0.08, 0.20, 0.32, 0.40):
                for sc in (+1, -1):
                    pts.append((fam, "real_3d_grid", f"r3g_{t1}_{t2}_{t3}_{sc}",
                                u_from_half_angles(t1, t2, t3, 0.0, sc, swap01=swap01)))
    for k in range(100):
        t1 = rng.uniform(0.0, 5.0 / 12.0)
        t2 = rng.uniform(0.0, 1.0 / 3.0)
        t3 = rng.uniform(0.0, 5.0 / 12.0)
        sc = 1 if k % 2 == 0 else -1
        pts.append((fam, "real_3d_rand", f"r3r_{k}", u_from_half_angles(t1, t2, t3, 0.0, sc, swap01=swap01)))

    # 5. Boundary / zero-entry strata (t1=0 or t2=0 or t3=0: 60 points)
    for k in range(60):
        btype = k % 3
        t1 = 0.0 if btype == 0 else rng.uniform(0.02, 5.0 / 12.0)
        t2 = 0.0 if btype == 1 else rng.uniform(0.02, 1.0 / 3.0)
        t3 = 0.0 if btype == 2 else rng.uniform(0.02, 5.0 / 12.0)
        t4 = rng.uniform(0.0, 1.0)
        sc = 1 if (k // 3) % 2 == 0 else -1
        pts.append((fam, "boundary", f"bnd_{btype}_{k}", u_from_half_angles(t1, t2, t3, t4, sc, swap01=swap01)))

    return pts


def detailed_f3_allstate_diagnostic(fam):
    """Deep diagnostic on H_5_0(F_3) and H_5_1(F_3):
    W_C box extent, extreme states, omega(bar J) at I_3/3 AND every extreme state,
    AND check simultaneous all-state clique size across ALL extreme states of W_C!"""
    w = np.exp(2j * np.pi / 3.0)
    F3 = np.array([[1, 1, 1], [1, w, w**2], [1, w**2, w]], dtype=complex) / math.sqrt(3.0)
    dist, sr, nb = build_FH5(fam, F3)
    MC = PC.build_mc_r8(dist, sr, max_exact=20000)
    coneI = PC.make_cone_safe(MC)
    eligs = [MC.elig_word(i) for i in range(MC.nw)]
    hard = sorted(range(MC.nw), key=lambda i: (eligs[i].bit_count(), i))
    clqI = E.find_clique(MC, coneI, hard[:200], 30, budget=60000)

    # Sample extreme states in W_C across 18 directions (all 9 Hermitian basis +- dirs)
    dirs = [
        ("G00", np.diag([1.0, 0.0, 0.0])),
        ("G11", np.diag([0.0, 1.0, 0.0])),
        ("G22", np.diag([0.0, 0.0, 1.0])),
        ("Re01", np.array([[0, 1, 0], [1, 0, 0], [0, 0, 0]], dtype=complex)),
        ("Im01", np.array([[0, -1j, 0], [1j, 0, 0], [0, 0, 0]], dtype=complex)),
        ("Re02", np.array([[0, 0, 1], [0, 0, 0], [1, 0, 0]], dtype=complex)),
        ("Im02", np.array([[0, 0, -1j], [0, 0, 0], [1j, 0, 0]], dtype=complex)),
        ("Re12", np.array([[0, 0, 0], [0, 0, 1], [0, 1, 0]], dtype=complex)),
        ("Im12", np.array([[0, 0, 0], [0, 0, -1j], [0, 1j, 0]], dtype=complex)),
    ]
    w_box = {}
    ext_Gs = [np.eye(3, dtype=complex) / 3.0]
    ext_clqs = []
    for dname, D in dirs:
        vals = []
        for sgn in (+1.0, -1.0):
            rw = E.solve_W_active(MC, objective_D=sgn * D, max_rounds=40, batch_add=16, tol=1e-9)
            if rw["feasible"] is True and rw["G"] is not None:
                G = rw["G"]
                G = (G + G.conj().T) / 2.0
                G /= float(np.trace(G).real)
                v = float(np.real(np.trace(D @ G)))
                vals.append(round(v, 6))
                ext_Gs.append(G)
                cg = PC.make_cone_safe(MC, G=G)
                clqg = E.find_clique(MC, cg, hard[:140], 25, budget=30000)
                ext_clqs.append(len(clqg))
            else:
                vals.append(None)
        w_box[dname] = {"max": vals[0], "min": vals[1]}

    # Check if there exists a SINGLE simultaneous clique across ALL 19 extreme states of W_C!
    # Build exact perp bases for MC
    bases_np = []
    elems = H50_ELEMS if fam == "H_5_0" else H51_ELEMS
    bases_np.append([np.eye(3, dtype=complex)[:, j] for j in range(3)])
    for e in elems:
        D = np.diag([Z5 ** e[0], Z5 ** e[1], Z5 ** e[2]])
        B = D @ F3
        bases_np.append([B[:, j] for j in range(3)])
    np_perp = {(bi, ai): np.column_stack([bases_np[bi][j] for j in range(3) if j != ai]) for bi in range(6) for ai in range(3)}
    all_w6 = list(itertools.product(range(3), repeat=6))

    def sim_sep_all_ext(u_idx, v_idx, G_list):
        em = MC.elig_word(u_idx) & MC.elig_word(v_idx)
        Hv = cp.Variable((3, 3), hermitian=True)
        tv = cp.Variable()
        cons = [tv >= 0, cp.norm(Hv, "fro") <= 1.0]
        for G in G_list:
            cons.append(cp.real(cp.trace(Hv @ G)) <= -tv)
        for g in range(MC.nl + MC.nr):
            if (em >> g) & 1:
                if g < MC.nl:
                    u = MC.lines[g]
                    cons.append(cp.real(cp.quad_form(u, Hv)) >= tv)
                else:
                    r = g - MC.nl
                    bi, ai = divmod(r, 3)
                    B2 = np_perp[(bi, ai)]
                    cons.append(B2.conj().T @ Hv @ B2 >> tv * np.eye(2))
        prob = cp.Problem(cp.Maximize(tv), cons)
        prob.solve(solver=cp.SCS, eps=1e-8, max_iters=3500)
        return (prob.status in ("optimal", "optimal_inaccurate") and tv.value is not None and float(tv.value) > 1e-5)

    # Greedy simultaneous clique across ALL 19 extreme states (using candidates from clqI + hard!)
    cands = list(clqI) + [w0 for w0 in hard[:60] if w0 not in clqI]
    sim_clq = []
    for w0 in cands:
        if all(sim_sep_all_ext(w0, prev, ext_Gs) for prev in sim_clq):
            sim_clq.append(w0)
            if len(sim_clq) >= 10:
                break

    # Also test CG at I_3/3 (12s) to check LP*/MILP!
    rc = PC.run_cg_rigorous(
        MC, coneI, seed_proj=True, filter_seeds=False,
        seed_greedy=24, stop_lb=None, seconds=12.0, max_iter=120,
        node_budget=35000, multi_col=5, check_singletons=True, mu_cut=1e-9, return_cols=True,
    )
    cols = rc.get("cols", [])
    milp_ub = None
    if len(cols) <= 3000 and rc["lp_restricted"] is not None:
        kv, _ = milp_min_cover(cols, MC.nw, time_limit=6.0)
        if kv is not None:
            milp_ub = int(kv)

    return {
        "fam": fam, "nr": MC.nr, "nl": MC.nl, "nw": MC.nw,
        "clq_at_I": len(clqI), "min_clq_ext": min(ext_clqs) if ext_clqs else None,
        "max_clq_ext": max(ext_clqs) if ext_clqs else None,
        "sim_allstate_clq_size": len(sim_clq),
        "sim_allstate_clq_words": [list(all_w6[w0]) for w0 in sim_clq],
        "lp_lb_I": round(float(rc["best_lb"]), 5),
        "lp_ub_I": round(float(rc["lp_restricted"]), 5) if rc["lp_restricted"] is not None else None,
        "milp_ub_I": milp_ub,
        "w_box": w_box,
    }


def main():
    t0 = time.time()
    print("=== Round 11 Line 3 Phase A: Dense 4D/3D/Boundary Scan of H_5_0 and H_5_1 ===", flush=True)
    summary_by_fam = {}
    all_alarms = []

    for fam in ("H_5_0", "H_5_1"):
        tf = time.time()
        pts = make_test_grid(fam)
        print(f"\n[{fam}] Scanning {len(pts)} points across 4 workers...", flush=True)
        with ProcessPoolExecutor(max_workers=4) as ex:
            results = list(ex.map(eval_point_worker, pts, chunksize=8))

        counts = {"total": len(results), "degenerate": 0, "W_empty": 0, "live_I": 0, "live_W_only": 0, "alarms": 0}
        by_cat = {}
        viable = []
        for r in results:
            st = r["status"]
            counts[st] = counts.get(st, 0) + 1
            cat = r["cat"]
            bc = by_cat.setdefault(cat, {"total": 0, "degen": 0, "W_empty": 0, "live_I": 0, "live_W_only": 0, "min_omega": None, "alarms": 0})
            bc["total"] += 1
            if st == "degenerate":
                bc["degen"] += 1
            elif st == "W_empty":
                bc["W_empty"] += 1
            else:
                bc[st] += 1
                om = r["omega"]
                if bc["min_omega"] is None or om < bc["min_omega"]:
                    bc["min_omega"] = om
                if r.get("alarm"):
                    bc["alarms"] += 1
                    counts["alarms"] += 1
                    all_alarms.append(r)
                viable.append(r)

        viable.sort(key=lambda x: (x["lp_lb"], x["omega"], x["nl"]))
        omegas = [v["omega"] for v in viable]
        print(f"  [{fam}] Done in {time.time()-tf:.1f}s: counts={counts}", flush=True)
        if omegas:
            print(f"  [{fam}] Viable={len(viable)}: omega min={min(omegas)}, median={int(np.median(omegas))}, max={max(omegas)} | "
                  f"min lp_lb={min(v['lp_lb'] for v in viable)} | alarms={counts['alarms']}", flush=True)
            print(f"  [{fam}] Lowest-lb viable hits (top 6):", flush=True)
            for v in viable[:6]:
                print(f"    {v['cat']}/{v['label']}: status={v['status']} nl={v['nl']} omega={v['omega']} lb={v['lp_lb']} kpart={v['kpart_refuted']} dI={v['dI']}", flush=True)
        for cname, bc in sorted(by_cat.items()):
            print(f"    cat {cname:14s}: tot={bc['total']:3d} deg={bc['degen']:2d} liveI={bc['live_I']:3d} liveW={bc['live_W_only']:3d} Wemp={bc['W_empty']:3d} min_om={bc['min_omega']} al={bc['alarms']}", flush=True)

        summary_by_fam[fam] = {
            "counts": counts, "by_cat": by_cat,
            "n_viable": len(viable),
            "omega_min": min(omegas) if omegas else None,
            "omega_median": int(np.median(omegas)) if omegas else None,
            "omega_max": max(omegas) if omegas else None,
            "min_lp_lb": min(v["lp_lb"] for v in viable) if viable else None,
            "lowest_15_viable": viable[:15],
        }

    print("\n=== Phase A.2: Deep All-State & W_C Diagnostics for H_5_0(F_3) and H_5_1(F_3) ===", flush=True)
    f3_diag = {}
    for fam in ("H_5_0", "H_5_1"):
        t1 = time.time()
        d = detailed_f3_allstate_diagnostic(fam)
        f3_diag[fam] = d
        print(f"  [{fam}(F_3)] nr={d['nr']} nl={d['nl']} clq_I={d['clq_at_I']} ext_clq=[{d['min_clq_ext']},{d['max_clq_ext']}] "
              f"sim_allstate_clq={d['sim_allstate_clq_size']} LP=[{d['lp_lb_I']},{d['lp_ub_I']}] MILP={d['milp_ub_I']} ({time.time()-t1:.1f}s)", flush=True)

    # Phase A.3: Targeted Nelder-Mead clique-minimization from the lowest-omega viable hits of H_5_0 and H_5_1!
    print("\n=== Phase A.3: Targeted Clique-Minimization Local Search on H_5_0 & H_5_1 ===", flush=True)
    opt_runs = []
    t_45 = math.sqrt(2.0) - 1.0
    t_b = math.tan(math.asin(1.0 / math.sqrt(3.0)) / 2.0)
    # 6 diverse starts: (fam, label, [t1, t2, t3, t4], sc, at_I_only)
    starts = [
        ("H_5_0", "near_F3_nonmax_1", [t_45 + 0.02, t_b - 0.02, t_45, 0.90], 1),
        ("H_5_0", "near_F3_nonmax_2", [t_45 - 0.03, t_b + 0.02, t_45 + 0.01, 0.85], -1),
        ("H_5_1", "near_F3_I", [t_45, t_b, t_45, 0.99], 1),
        ("H_5_1", "real_sym_1", [0.30, 0.20, 0.30, 0.0], 1),
        ("H_5_1", "real_sym_2", [0.25, 0.25, 0.25, 0.0], -1),
        ("H_5_1", "cplx_mid", [0.32, 0.24, 0.32, 0.55], 1),
    ]
    for fam, lbl, p0, sc0 in starts:
        swap01 = (fam == "H_5_1")
        best = {"omega": 999, "status": "none", "params": p0, "sc": sc0, "nl": 999, "evals": 0}
        def obj(x):
            best["evals"] += 1
            t1 = float(np.clip(x[0], 0.005, 0.415))
            t2 = float(np.clip(x[1], 0.005, 0.332))
            t3 = float(np.clip(x[2], 0.005, 0.415))
            t4 = float(np.clip(x[3], 0.0, 1.0))
            U = u_from_half_angles(t1, t2, t3, t4, sc0, swap01=swap01)
            dist, sr, nb = build_FH5(fam, U)
            if nb < 6:
                return 100.0
            MC = PC.build_mc_r8(dist, sr, max_exact=10000)
            cI = PC.make_cone_safe(MC)
            dead_I = sum(1 for rm in MC.rset_masks if not cI.in_K(rm))
            G_use = None
            st = "live_I"
            if dead_I > 0:
                rw = E.solve_W_active(MC, objective_D=None, max_rounds=22, batch_add=16, tol=1e-9)
                if rw["feasible"] is True and rw["G"] is not None:
                    G0 = (rw["G"] + rw["G"].conj().T) / 2.0
                    G0 /= float(np.trace(G0).real)
                    if E.check_in_W(MC, G0, tol=1e-9)[0]:
                        G_use = G0
                        st = "live_W_only"
                    else:
                        return 50.0 + dead_I / 729.0
                else:
                    return 50.0 + dead_I / 729.0
            cone = PC.make_cone_safe(MC, G=G_use)
            eligs = [MC.elig_word(w0) for w0 in range(MC.nw)]
            hard = sorted(range(MC.nw), key=lambda w0: (eligs[w0].bit_count(), w0))
            clq = E.find_clique(MC, cone, hard[:90], 20, budget=20000)
            om = len(clq)
            # Smooth tie-breaker using nl (fewer lines = higher incidence = potentially smaller cover)
            val = float(om) + 1e-3 * MC.nl
            if om < best["omega"] or (om == best["omega"] and MC.nl < best["nl"]):
                best.update({"omega": om, "status": st, "params": [round(t1, 5), round(t2, 5), round(t3, 5), round(t4, 5)], "nl": MC.nl})
            return val
        minimize(obj, np.array(p0, dtype=float), method="Nelder-Mead", options={"maxiter": 35, "xatol": 5e-3, "fatol": 1e-2})
        # Check if best hit has omega <= 7 -> run kpart(7)!
        if best["omega"] <= 7 and best["status"] != "none":
            U = u_from_half_angles(*best["params"], sc0, swap01=swap01)
            r_chk = eval_point_worker((fam, "opt_best", lbl, U))
            best["full_check"] = r_chk
            if r_chk.get("alarm"):
                all_alarms.append(r_chk)
        opt_runs.append({"fam": fam, "label": lbl, **best})
        print(f"  OPT [{fam}/{lbl}]: best_omega={best['omega']} status={best['status']} nl={best['nl']} evals={best['evals']} params={best['params']}", flush=True)

    out = {
        "total_sec": round(time.time() - t0, 2),
        "n_alarms": len(all_alarms),
        "all_alarms": all_alarms,
        "summary_by_fam": summary_by_fam,
        "f3_allstate_diagnostic": f3_diag,
        "clique_min_opt": opt_runs,
    }
    p_out = os.path.join(HERE, "results", "phaseA_order5_scan_r11.json")
    with open(p_out, "w") as f:
        json.dump(out, f, indent=2)
    print(f"\nSaved {p_out} | total_sec={out['total_sec']}s | ALARMS={len(all_alarms)}", flush=True)


if __name__ == "__main__":
    main()
