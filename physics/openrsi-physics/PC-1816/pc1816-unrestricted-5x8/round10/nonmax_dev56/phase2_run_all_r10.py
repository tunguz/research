#!/usr/bin/env python3
"""
Round 10 — Line 3 (`round10/nonmax_dev56/`): Phase 2 Production Suite —
Unconstrained Maximization of State Deviation dev(G) for Viable m = 5 and m = 6 Settings!

Runs 36 diverse multi-start exact Clarabel interior-margin + Cayley L-BFGS-B trials across:
  - Case A1: m = 5 Real ONBs SO(3)^5 (measuring BOTH W_R and W_C!)
  - Case A2: m = 5 Complex ONBs U(3)^5
  - Case B1: m = 6 Real ONBs SO(3)^6 (measuring BOTH W_R and W_C!)
  - Case B2: m = 6 Complex ONBs U(3)^6
  - Case C : General rank-1 POVMs for m = 5 & m = 6 (mixed ONB+4-POVM and pure 4-POVM,
             real & complex Stiefel St(3,4), from split-ONB seeds, Titov seeds, AND cold starts!)

Every single reported viable witness (V_list, G) is verified on ALL prod(k_x) words via
Clarabel E.check_in_W(MC, G, tol=1e-9) == True, with completeness ||V_x V_x^dag - I_3|| < 1e-6
and strictly positive POVM column norms >= 0.05.

Concurrency strictly <= 4 processes (single-threaded BLAS).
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
import e57_exact_core as C  # noqa: E402
import phase1_library_baseline_r10 as P1  # noqa: E402
import phase2_optimize_dev56_r10 as P2  # noqa: E402
import phase2_margin_opt_r10 as PM  # noqa: E402


def fast_jump_W(V_list, G_hint, is_real_A=False, full=False):
    """Fast 1-direction + 3-FW jump (or full 21-direction sweep when full=True) in W_C (or W_R)."""
    if full:
        return PM.jump_to_extreme_W_full(V_list, G_hint, is_real_A=is_real_A)
    MC = P2.vlist_to_MC(V_list)
    if MC is None:
        return None, None
    i3 = np.eye(3, dtype=complex) / 3.0
    fc = not is_real_A
    best_G = G_hint if E.check_in_W(MC, G_hint, tol=1e-9)[0] else None
    if best_G is None:
        w0 = E.solve_W_active(MC, objective_D=None, max_rounds=40, batch_add=18, tol=1e-9, force_complex=fc)
        if not w0["feasible"] or w0["G"] is None or not E.check_in_W(MC, w0["G"], tol=1e-9)[0]:
            return None, MC
        best_G = w0["G"]
    best_dF = P1.dev_metrics(best_G)["d_F"]
    # 3 fast directions: current direction + prolate + oblate
    D0 = best_G - i3
    dirs = []
    if np.linalg.norm(D0) > 1e-8:
        dirs.append(D0 / np.linalg.norm(D0))
    else:
        for d in ([2, -1, -1], [-2, 1, 1], [1, 0, -1]):
            M = np.diag(d).astype(complex); dirs.append(M / np.linalg.norm(M))
    for D in dirs:
        w = E.solve_W_active(MC, objective_D=D, max_rounds=35, batch_add=20, tol=1e-9, force_complex=fc)
        if w["feasible"] and w["G"] is not None:
            Gn = w["G"]
            if not E.check_in_W(MC, Gn, tol=1e-9)[0]:
                for eps in (1e-5, 1e-4, 1e-3):
                    Gt = (1.0 - eps) * Gn + eps * best_G
                    if E.check_in_W(MC, Gt, tol=1e-9)[0]:
                        Gn = Gt; break
            if E.check_in_W(MC, Gn, tol=1e-9)[0] and P1.dev_metrics(Gn)["d_F"] > best_dF + 1e-7:
                best_G = Gn; best_dF = P1.dev_metrics(Gn)["d_F"]
    # 2 Frank-Wolfe polish steps
    for _ in range(2):
        D = best_G - i3; nrm = np.linalg.norm(D)
        if nrm < 1e-8: break
        w = E.solve_W_active(MC, objective_D=D / nrm, max_rounds=35, batch_add=20, tol=1e-9, force_complex=fc)
        if not w["feasible"] or w["G"] is None: break
        Gn = w["G"]
        if not E.check_in_W(MC, Gn, tol=1e-9)[0]:
            for eps in (1e-5, 1e-4, 1e-3):
                Gt = (1.0 - eps) * Gn + eps * best_G
                if E.check_in_W(MC, Gt, tol=1e-9)[0]:
                    Gn = Gt; break
        if E.check_in_W(MC, Gn, tol=1e-9)[0] and P1.dev_metrics(Gn)["d_F"] > best_dF + 1e-7:
            best_G = Gn; best_dF = P1.dev_metrics(Gn)["d_F"]
        else:
            break
    return best_G, MC


def split_onb_to_4povm(U3, rng, angle=math.pi / 4.0, pert=0.04, is_real=False):
    """Exact Stiefel lift of a 3x3 ONB [u0, u1, u2] -> 3x4 rank-1 POVM [u0, u1, c*u2, s*u2] + tiny pert!"""
    c, s = math.cos(angle), math.sin(angle)
    V4 = np.column_stack([U3[:, 0], U3[:, 1], c * U3[:, 2], s * U3[:, 2]])
    if pert > 0:
        dM = pert * (rng.standard_normal((3, 4)) + (0.0 if is_real else 1j * rng.standard_normal((3, 4))))
        V4 = P2.retract_stiefel_rows(V4 + dM, is_real=is_real)
    return V4


def build_seed_V(seed_spec, ks, is_real, rng):
    """Construct starting V_list according to seed_spec."""
    kind = seed_spec["kind"]
    pert = seed_spec.get("pert", 0.0)
    m = len(ks)
    if kind in ("random", "equatorial_skew"):
        return P2.make_seed(kind, ks, is_real, rng)
    elif kind == "lib_onb":
        rs, bs = E.load_lib(seed_spec["lib"])
        idxs = seed_spec["idx"]
        out = []
        for x, k in enumerate(ks):
            U = np.column_stack([E.normalize(np.asarray(rs[r], complex)) for r in bs[idxs[x]]])
            if is_real:
                U = U.real.astype(complex)
            if k == 3:
                if pert > 0:
                    dM = pert * (rng.standard_normal((3, 3)) + (0.0 if is_real else 1j * rng.standard_normal((3, 3))))
                    U = P2.retract_stiefel_rows(U + dM, is_real=is_real)
                out.append(U)
            else:
                out.append(split_onb_to_4povm(U, rng, pert=max(pert, 0.05), is_real=is_real))
        return out
    elif kind == "peres_b6":
        pr, pb, _ = P1.build_peres33()
        b6_idx = [bi for bi, b in enumerate(pb) if all(sum(abs(x) > 1e-7 for x in pr[r]) >= 2 for r in b)]
        out = []
        for x, k in enumerate(ks):
            U = np.column_stack([pr[r].real.astype(complex) for r in pb[b6_idx[x]]])
            if pert > 0:
                dM = pert * (rng.standard_normal((3, 3)) + (0.0 if is_real else 1j * rng.standard_normal((3, 3))))
                U = P2.retract_stiefel_rows(U + dM, is_real=is_real)
            out.append(U if k == 3 else split_onb_to_4povm(U, rng, pert=max(pert, 0.05), is_real=is_real))
        return out
    elif kind == "titov_hybrid":
        G57 = C.GlobalE57()
        rc = [E.normalize(np.asarray(r, complex)) for r in G57.rays_c]
        bs = [tuple(b) for b in G57.bases]
        tps = [tuple(p) for p in G57.titov_povms]
        out = []
        for b in seed_spec["b_idx"]:
            U = np.column_stack([rc[r] for r in bs[b]])
            if pert > 0:
                U = P2.retract_stiefel_rows(U + pert * (rng.standard_normal((3, 3)) + 1j * rng.standard_normal((3, 3))))
            out.append(U)
        for ti in seed_spec["t_idx"]:
            # Titov 4-outcome equal-weight POVM: each ray has weight 3/4 -> scale by sqrt(3/4)!
            V4 = np.column_stack([math.sqrt(0.75) * rc[r] for r in tps[ti]])
            V4 = P2.retract_stiefel_rows(V4 + pert * (rng.standard_normal((3, 4)) + 1j * rng.standard_normal((3, 4))))
            out.append(V4)
        return out
    elif kind == "tetra_4povm":
        tet = np.array([[1, 1, -1, -1], [1, -1, 1, -1], [1, -1, -1, 1]], dtype=complex) / 2.0
        out = []
        for x, k in enumerate(ks):
            A = rng.standard_normal((3, 3)) + (0.0 if is_real else 1j * rng.standard_normal((3, 3)))
            U = P2.retract_stiefel_rows(A, is_real=is_real)
            if k == 3:
                out.append(U)
            else:
                V4 = U @ tet
                if pert > 0:
                    V4 = P2.retract_stiefel_rows(V4 + pert * (rng.standard_normal((3, 4)) + (0.0 if is_real else 1j * rng.standard_normal((3, 4)))), is_real=is_real)
                out.append(V4)
        return out
    raise ValueError(kind)


def run_one_trial(task):
    """Run one full climb trial (up to max_climbs cycles of EXPAND + PUSH + Clarabel jump)."""
    case_name, trial_name, ks, is_real, seed_spec, target_ev, max_climbs, active_k, seed_int = task
    t0 = time.time()
    rng = np.random.default_rng(seed_int)
    wa = np.array(list(itertools.product(*[range(k) for k in ks])), dtype=int)
    V_cur = build_seed_V(seed_spec, ks, is_real, rng)
    G_cur = np.diag(np.asarray(target_ev, dtype=complex))
    i3 = np.array([1.0 / 3.0, 1.0 / 3.0, 1.0 / 3.0])

    # 1. Establish initial viability (try target_ev, then midpoint, then I_3/3!)
    ok0, _ = P2.verify_viable_clarabel(V_cur, G_cur, tol=1e-9)
    if not ok0:
        for ev_try in (target_ev, 0.5 * (np.array(target_ev) + i3), i3):
            Gt = np.diag(np.asarray(ev_try, dtype=complex))
            Vt, ms = PM.maximize_min_margin(V_cur, Gt, ks, wa, is_real=is_real,
                                            n_outer=4, inner_iters=45, active_k=active_k, stop_pos=2e-4)
            okt, _ = P2.verify_viable_clarabel(Vt, Gt, tol=1e-9)
            if okt:
                V_cur = Vt; G_cur = Gt; ok0 = True; break
    if not ok0:
        return {
            "case": case_name, "trial": trial_name, "ks": list(ks), "is_real": is_real,
            "viable": False, "best_d_F": 0.0, "sec": round(time.time() - t0, 2),
        }

    # Initial full jump to extreme of W
    G_ext, _ = fast_jump_W(V_cur, G_cur, is_real_A=is_real, full=True)
    if G_ext is not None and P1.dev_metrics(G_ext)["d_F"] > P1.dev_metrics(G_cur)["d_F"]:
        G_cur = G_ext

    # If still at I_3/3 (d_F ~ 0), nudge along target_ev direction!
    if P1.dev_metrics(G_cur)["d_F"] < 1e-4:
        ev_n = i3 + 0.12 * (np.array(target_ev) - i3)
        Gt = np.diag(ev_n.astype(complex))
        Vt, _ = PM.maximize_min_margin(V_cur, Gt, ks, wa, is_real=is_real,
                                       n_outer=4, inner_iters=40, active_k=active_k, stop_pos=2e-4)
        if P2.verify_viable_clarabel(Vt, Gt, tol=1e-9)[0]:
            V_cur = Vt; G_cur = Gt
            G_ext, _ = fast_jump_W(V_cur, G_cur, is_real_A=is_real, full=False)
            if G_ext is not None and P1.dev_metrics(G_ext)["d_F"] > P1.dev_metrics(G_cur)["d_F"]:
                G_cur = G_ext

    # 2. Main alternating EXPAND-then-JUMP + PUSH loop!
    step_frac = 0.22
    stalls = 0
    history = [P1.dev_metrics(G_cur)["d_F"]]
    for cyc in range(1, max_climbs + 1):
        V_d, G_d = P2.diagonalize_pair(V_cur, G_cur, is_real=is_real)
        ev = np.diag(G_d).real
        dv = ev - i3
        if np.linalg.norm(dv) < 1e-5:
            dv = np.array(target_ev) - i3
        cur_dF = P1.dev_metrics(G_cur)["d_F"]
        improved = False

        # Strategy A: Direct PUSH along ev + step_frac * dv (fast when expanding!)
        ev_try = ev + step_frac * dv
        if ev_try[0] < 0.664 and ev_try[2] > 0.002:
            G_try = np.diag(ev_try.astype(complex))
            V_n, ms = PM.maximize_min_margin(V_d, G_try, ks, wa, is_real=is_real,
                                             n_outer=3, inner_iters=38, active_k=active_k, stop_pos=2e-4)
            if P2.verify_viable_clarabel(V_n, G_try, tol=1e-9)[0]:
                G_j, _ = fast_jump_W(V_n, G_try, is_real_A=is_real, full=(cyc % 6 == 0))
                cand_G = G_j if (G_j is not None and P1.dev_metrics(G_j)["d_F"] > P1.dev_metrics(G_try)["d_F"]) else G_try
                if P1.dev_metrics(cand_G)["d_F"] > cur_dF + 1e-4:
                    V_cur = V_n; G_cur = cand_G; improved = True
                    step_frac = min(0.42, step_frac * 1.25)

        # Strategy B: Interior-margin EXPAND at current G_d -> Clarabel extreme-point JUMP!
        if not improved:
            V_exp, ms_e = PM.maximize_min_margin(V_d, G_d, ks, wa, is_real=is_real,
                                                 n_outer=3, inner_iters=42, active_k=active_k)
            G_je, _ = fast_jump_W(V_exp, G_d, is_real_A=is_real, full=(cyc % 4 == 0))
            if G_je is not None and P1.dev_metrics(G_je)["d_F"] > cur_dF + 2e-4:
                V_cur = V_exp; G_cur = G_je; improved = True
                step_frac = max(0.03, step_frac * 0.75)
            else:
                step_frac *= 0.50

        new_dF = P1.dev_metrics(G_cur)["d_F"]
        history.append(new_dF)
        if improved and (new_dF - cur_dF) > 3e-4:
            stalls = 0
        else:
            stalls += 1
            if stalls >= 3 or step_frac < 0.008:
                break

    # Final global full-direction extreme jump over W_C (and W_R separately if real!)
    G_wc, MC_fin = PM.jump_to_extreme_W_full(V_cur, G_cur, is_real_A=False)
    if G_wc is not None and P1.dev_metrics(G_wc)["d_F"] > P1.dev_metrics(G_cur)["d_F"]:
        G_best_C = G_wc
    else:
        G_best_C = G_cur
    ok_c, MC_fin = P2.verify_viable_clarabel(V_cur, G_best_C, tol=1e-9)
    assert ok_c, "Final W_C Clarabel check failed!"
    m_C = P1.dev_metrics(G_best_C)

    m_R = None
    G_best_R = None
    if is_real:
        G_wr, _ = PM.jump_to_extreme_W_full(V_cur, G_cur, is_real_A=True)
        if G_wr is not None and P2.verify_viable_clarabel(V_cur, G_wr, tol=1e-9)[0]:
            G_best_R = G_wr
            m_R = P1.dev_metrics(G_wr)

    # Check whether I_3/3 is still in W_C(V_cur) (did we detach from I_3/3?!)
    in_I3 = bool(E.check_in_W(MC_fin, np.eye(3, dtype=complex) / 3.0, tol=1e-9)[0])

    return {
        "case": case_name, "trial": trial_name, "ks": list(ks), "is_real": is_real,
        "viable": True, "nr": MC_fin.nr, "nw": MC_fin.nw, "in_I3": in_I3,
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
    (HERE / "results").mkdir(parents=True, exist_ok=True)

    assert PM.verify_exact_margin_fd()
    print("[OK] Exact C_0(w)-normalized Clarabel interior-margin + Cayley FD check passed!", flush=True)

    PROL = [0.55, 0.225, 0.225]
    OBL  = [0.46, 0.46, 0.08]
    SKEW = [0.52, 0.34, 0.14]
    MILD_P = [0.42, 0.29, 0.29]
    MILD_O = [0.39, 0.39, 0.22]

    tasks = [
        # ---- Case A1: m = 5 Real ONBs SO(3)^5 ----
        ("A1_m5_SO3", "real5_free",       (3,)*5, True,  {"kind": "lib_onb", "lib": "real2", "idx": [0,22,23,24,25], "pert": 0.0},   MILD_O, 18, 48, 101),
        ("A1_m5_SO3", "real5_pert_prol",  (3,)*5, True,  {"kind": "lib_onb", "lib": "real2", "idx": [0,22,23,24,25], "pert": 0.03},  MILD_P, 18, 48, 102),
        ("A1_m5_SO3", "real5_pert_obl",   (3,)*5, True,  {"kind": "lib_onb", "lib": "real2", "idx": [0,22,23,24,25], "pert": 0.03},  MILD_O, 18, 48, 103),
        ("A1_m5_SO3", "skew_cold_prol",   (3,)*5, True,  {"kind": "equatorial_skew"},                                                 MILD_P, 18, 48, 104),
        ("A1_m5_SO3", "skew_cold_obl",    (3,)*5, True,  {"kind": "equatorial_skew"},                                                 MILD_O, 18, 48, 105),
        ("A1_m5_SO3", "random_cold_skew", (3,)*5, True,  {"kind": "random"},                                                          SKEW,   18, 48, 106),

        # ---- Case A2: m = 5 Complex ONBs U(3)^5 ----
        ("A2_m5_U3",  "e57_top_pert_obl", (3,)*5, False, {"kind": "lib_onb", "lib": "e57", "idx": [0,10,11,16,21], "pert": 0.025},    [4/11,4/11,3/11], 22, 48, 201),
        ("A2_m5_U3",  "e57_top_pert_prol",(3,)*5, False, {"kind": "lib_onb", "lib": "e57", "idx": [0,10,11,16,21], "pert": 0.03},     MILD_P, 22, 48, 202),
        ("A2_m5_U3",  "cab5_pert",     (3,)*5, False, {"kind": "lib_onb", "lib": "e57", "idx": [0,10,13,18,21], "pert": 0.025},    MILD_O, 22, 48, 203),
        ("A2_m5_U3",  "hesse_b1_pert_prol",   (3,)*5, False, {"kind": "lib_onb", "lib": "e57", "idx": [0,1,10,12,14],  "pert": 0.04},     MILD_P, 22, 48, 204),
        ("A2_m5_U3",  "skew_cold_prol",   (3,)*5, False, {"kind": "equatorial_skew"},                                                 MILD_P, 22, 48, 205),
        ("A2_m5_U3",  "skew_cold_obl",    (3,)*5, False, {"kind": "equatorial_skew"},                                                 MILD_O, 22, 48, 206),
        ("A2_m5_U3",  "random_cold_1",    (3,)*5, False, {"kind": "random"},                                                          SKEW,   22, 48, 207),
        ("A2_m5_U3",  "random_cold_2",    (3,)*5, False, {"kind": "random"},                                                          PROL,   22, 48, 208),

        # ---- Case B1: m = 6 Real ONBs SO(3)^6 ----
        ("B1_m6_SO3", "real2_m6_top",     (3,)*6, True,  {"kind": "lib_onb", "lib": "real2", "idx": [0,1,22,23,24,25], "pert": 0.02}, MILD_O, 20, 64, 301),
        ("B1_m6_SO3", "real2_m6_prol",    (3,)*6, True,  {"kind": "lib_onb", "lib": "real2", "idx": [0,2,22,23,24,25], "pert": 0.02}, PROL,   20, 64, 302),
        ("B1_m6_SO3", "peres_b6_pert",    (3,)*6, True,  {"kind": "peres_b6", "pert": 0.04},                                          MILD_P, 20, 64, 303),
        ("B1_m6_SO3", "skew_cold_prol",   (3,)*6, True,  {"kind": "equatorial_skew"},                                                 PROL,   20, 64, 304),
        ("B1_m6_SO3", "skew_cold_obl",    (3,)*6, True,  {"kind": "equatorial_skew"},                                                 OBL,    20, 64, 305),

        # ---- Case B2: m = 6 Complex ONBs U(3)^6 ----
        ("B2_m6_U3",  "e57_nonI3_free",   (3,)*6, False, {"kind": "lib_onb", "lib": "e57", "idx": [1,4,11,12,16,17], "pert": 0.0},    [31/80,31/80,18/80], 24, 64, 401),
        ("B2_m6_U3",  "e57_nonI3_prol",   (3,)*6, False, {"kind": "lib_onb", "lib": "e57", "idx": [1,4,11,12,16,17], "pert": 0.03},   PROL,   24, 64, 402),
        ("B2_m6_U3",  "e57_top2_pert",    (3,)*6, False, {"kind": "lib_onb", "lib": "e57", "idx": [1,4,10,11,15,18], "pert": 0.025},  OBL,    24, 64, 403),
        ("B2_m6_U3",  "f7m1_pert_prol",   (3,)*6, False, {"kind": "lib_onb", "lib": "e57", "idx": [0,10,11,12,13,14], "pert": 0.04},  PROL,   24, 64, 404),
        ("B2_m6_U3",  "skew_cold_prol",   (3,)*6, False, {"kind": "equatorial_skew"},                                                 PROL,   24, 64, 405),
        ("B2_m6_U3",  "skew_cold_obl",    (3,)*6, False, {"kind": "equatorial_skew"},                                                 OBL,    24, 64, 406),
        ("B2_m6_U3",  "random_cold_skew", (3,)*6, False, {"kind": "random"},                                                          SKEW,   24, 64, 407),

        # ---- Case C: General 4-outcome & Mixed Rank-1 POVMs (m = 5 and m = 6) ----
        ("C1_m5_mix_C",  "e57_split_33334",   (3,3,3,3,4), False, {"kind": "lib_onb", "lib": "e57", "idx": [0,10,11,16,21], "pert": 0.03}, [4/11,4/11,3/11], 18, 56, 501),
        ("C1_m5_mix_C",  "e57_split_33344",   (3,3,3,4,4), False, {"kind": "lib_onb", "lib": "e57", "idx": [0,10,11,16,21], "pert": 0.03}, [4/11,4/11,3/11], 18, 64, 502),
        ("C1_m5_mix_C",  "4mub_1T_pert",      (3,3,3,3,4), False, {"kind": "titov_hybrid", "b_idx": [0,10,12,14], "t_idx": [0], "pert": 0.04}, MILD_P, 18, 56, 503),
        ("C2_m5_4POVM_C","e57_split_44444",   (4,4,4,4,4), False, {"kind": "lib_onb", "lib": "e57", "idx": [0,10,11,16,21], "pert": 0.04}, [4/11,4/11,3/11], 16, 72, 504),
        ("C2_m5_4POVM_C","tetra_cold_prol",   (4,4,4,4,4), False, {"kind": "tetra_4povm", "pert": 0.05},                              MILD_P, 16, 72, 505),
        ("C3_m5_4POVM_R","real5_split_44444", (4,4,4,4,4), True,  {"kind": "lib_onb", "lib": "real2", "idx": [0,22,23,24,25], "pert": 0.03}, MILD_O, 16, 72, 506),
        ("C4_m6_mix_C",  "e57_split_333334",  (3,3,3,3,3,4), False, {"kind": "lib_onb", "lib": "e57", "idx": [1,4,11,12,16,17], "pert": 0.03}, [31/80,31/80,18/80], 18, 72, 507),
        ("C4_m6_mix_C",  "e57_split_333344",  (3,3,3,3,4,4), False, {"kind": "lib_onb", "lib": "e57", "idx": [1,4,11,12,16,17], "pert": 0.03}, [31/80,31/80,18/80], 18, 72, 508),
        ("C4_m6_mix_C",  "4mub_2T_pert",      (3,3,3,3,4,4), False, {"kind": "titov_hybrid", "b_idx": [0,10,12,14], "t_idx": [0,1], "pert": 0.04}, MILD_O, 18, 72, 509),
        ("C5_m6_mix_R",  "real2_split_333334",(3,3,3,3,3,4), True,  {"kind": "lib_onb", "lib": "real2", "idx": [0,1,22,23,24,25], "pert": 0.03}, MILD_O, 16, 72, 510),
    ]

    print(f"=== Phase 2 Production Max-Dev Suite: {len(tasks)} trials on {args.procs} cores ===", flush=True)
    results = []
    with ProcessPoolExecutor(max_workers=args.procs) as ex:
        futs = [ex.submit(run_one_trial, t) for t in tasks]
        for i, fut in enumerate(as_completed(futs), 1):
            r = fut.result()
            results.append(r)
            if r["viable"]:
                mc = r["metrics_W_C"]
                mr_s = f" W_R={r['metrics_W_R']['d_F']:.5f}" if r["metrics_W_R"] else ""
                print(f"  [{i:2d}/{len(tasks)}] {r['case']:14s} {r['trial']:18s} "
                      f"d_F={mc['d_F']:.6f}{mr_s} trG2={mc['trG2']:.5f} d_inf={mc['d_inf']:.5f} "
                      f"lmax={mc['lmax']:.4f} lmin={mc['lmin']:.4f} s3/s1={mc['s3_s1']:.4f} "
                      f"inI3={str(r['in_I3']):5s} cyc={r['n_cycles']:2d} ({r['sec']}s)", flush=True)
            else:
                print(f"  [{i:2d}/{len(tasks)}] {r['case']:14s} {r['trial']:18s} NOT_VIABLE ({r['sec']}s)", flush=True)

    results.sort(key=lambda r: (r["case"], -r["best_d_F"], r["trial"]))
    cases_order = sorted({t[0] for t in tasks})
    by_case_summary = {}
    record_witnesses = {}
    for cn in cases_order:
        sub = [r for r in results if r["case"] == cn and r["viable"]]
        sub.sort(key=lambda r: -r["best_d_F"])
        top = sub[0] if sub else None
        by_case_summary[cn] = {
            "n_trials": sum(1 for r in results if r["case"] == cn),
            "n_viable": len(sub),
            "max_d_F_W_C": top["best_d_F"] if top else 0.0,
            "max_d_F_W_R": max((r["metrics_W_R"]["d_F"] for r in sub if r["metrics_W_R"]), default=None),
            "best_trial": top["trial"] if top else None,
            "best_in_I3": top["in_I3"] if top else None,
            "best_metrics_W_C": top["metrics_W_C"] if top else None,
            "best_metrics_W_R": top["metrics_W_R"] if top else None,
        }
        record_witnesses[cn] = sub[:2]

    compact = [{k: v for k, v in r.items() if k not in ("V_re", "V_im")} for r in results]
    summary = {
        "kind": "round10_phase2_unconstrained_max_dev56",
        "claim_label": "numerical (Clarabel-verified tol=1e-9 on ALL prod(k_x) words)",
        "total_trials": len(results),
        "total_viable": sum(1 for r in results if r["viable"]),
        "by_case": by_case_summary,
        "elapsed_sec": round(time.time() - t0, 2),
    }
    (HERE / "results" / "phase2_all_dev56_r10.json").write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")
    (HERE / "results" / "phase2_record_witnesses_r10.json").write_text(json.dumps(record_witnesses, indent=2) + "\n", encoding="utf-8")
    with open(HERE / "results" / "phase2_all_dev56_r10.jsonl", "w", encoding="utf-8") as fh:
        for r in compact:
            fh.write(json.dumps(r) + "\n")

    print(f"\n=== PHASE 2 PRODUCTION COMPLETE in {summary['elapsed_sec']}s ===", flush=True)
    for cn, info in by_case_summary.items():
        bm = info["best_metrics_W_C"]
        if bm:
            print(f"  {cn:14s}: viab={info['n_viable']}/{info['n_trials']} "
                  f"max_dF(W_C)={bm['d_F']:.6f} trG2={bm['trG2']:.5f} d_inf={bm['d_inf']:.5f} "
                  f"lmax={bm['lmax']:.4f} lmin={bm['lmin']:.4f} s3/s1={bm['s3_s1']:.4f} "
                  f"W_R={info['max_d_F_W_R']} [{info['best_trial']}]", flush=True)


if __name__ == "__main__":
    main()
