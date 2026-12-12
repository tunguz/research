#!/usr/bin/env python3
"""Fast initial probe for Round 8 Wave 2 `round8/mubf6_exact/`:
  1. `mubf6_75_m7` = E57 [0, 10, 11, 12, 14, 16, 19] (m=7, K=6): Stab in G432,
     exact LP / dual mu at I_3/3, W span, and union-family max mu over W!
  2. Reversed `Peres-33 7x7 = 49` (`b6 + tet`, 6 ONBs + 4-outcome tetrahedron,
     m=7, K=6): exact LP / MILP / K=6 refutation at I_3/3, W_R span, 12 extreme
     non-maximal vertices G in W_R, root 7-clique check, and O(3,Z)-symmetrized
     LP dual mu at I_3/3 + union-family check!
"""
import itertools
import json
import math
import os
import sys
import time
from pathlib import Path

for _v in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "VECLIB_MAXIMUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[_v] = "1"

import numpy as np

M6 = Path(__file__).resolve().parent
ROOT = M6.parents[1]
for _p in (
    str(ROOT / "round8" / "hunt_alg_povm"),
    str(ROOT / "round5" / "lib8to11"),
    str(ROOT / "round4" / "lib8to11"),
    str(ROOT / "search"),
):
    if _p not in sys.path:
        sys.path.insert(0, _p)

import engine as E  # noqa: E402
import e57_exact_core as C  # noqa: E402
import run_e57_kpart as RK  # noqa: E402
import povm_core_r8 as PC  # noqa: E402
import cover as COV  # noqa: E402

S2 = math.sqrt(2.0)


def probe_mubf6():
    print("=== [1] PROBE mubf6_75_m7 = E57 [0, 10, 11, 12, 14, 16, 19] ===", flush=True)
    t0 = time.time()
    G57 = C.GlobalE57()
    bt = [0, 10, 11, 12, 14, 16, 19]
    sgr = [G57.bases[b] for b in bt]
    bset = set(bt)
    stab = [gi for gi, bp in enumerate(G57.g432_bperms) if {bp[b] for b in bset} == bset]
    print(f"  |Stab_G432| = {len(stab)}", flush=True)

    s_vecs = [[np.asarray(G57.rays_c[r], complex) / np.linalg.norm(G57.rays_c[r]) for r in bas] for bas in sgr]
    dv, sr = PC.dedup_setting_rays(s_vecs, tol=1e-9)
    MC = PC.build_mc_r8(dv, sr, max_exact=5000)
    mx_i, ng3, ih = PC.line_inc_stats(MC)
    print(f"  nr={MC.nr} nl={MC.nl} nw={MC.nw} comp={MC.is_complete} inc_hist={ih}", flush=True)

    i3 = np.eye(3, dtype=complex) / 3.0
    cone = PC.make_cone_safe(MC, G=i3)
    cg = PC.run_cg_rigorous(
        MC, cone, seed_proj=True, filter_seeds=False, seed_greedy=35,
        stop_lb=10.0, seconds=35.0, max_iter=80, node_budget=25000, multi_col=6, return_cols=True,
    )
    print(f"  I_3/3 CG: status={cg['status']} lp={cg['lp_restricted']} lb={cg['best_lb']:.6f} "
          f"iters={cg['iters']} n_cols={cg['n_cols']} ({cg['time']}s)", flush=True)
    cols = cg.get("cols", [])
    if cols:
        kv, ch = COV.milp_min_cover(cols, MC.nw, time_limit=15.0)
        print(f"  I_3/3 MILP upper bound on harvested cols: {kv}", flush=True)

    # Check W span across 30 random traceless Hermitian directions
    rng = np.random.default_rng(7)
    dirs = []
    for i in range(3):
        D = np.zeros((3, 3), complex); D[i, i] = 1.0
        dirs.append(D); dirs.append(-D)
    for _ in range(24):
        A = rng.normal(size=(3, 3)) + 1j * rng.normal(size=(3, 3))
        D = 0.5 * (A + A.conj().T); D -= np.trace(D).real * np.eye(3) / 3.0
        dirs.append(D / np.linalg.norm(D, "fro"))
    act = None; max_d = 0.0; min_eig = 1.0; g_diag_min = [1, 1, 1]; g_diag_max = [0, 0, 0]
    for D in dirs:
        r = E.solve_W_active(MC, objective_D=D, init_words=act, max_rounds=35, batch_add=14, tol=1e-9, force_complex=True)
        if r["feasible"] is True:
            act = r["active"]
            G = 0.5 * (r["G"] + r["G"].conj().T); G /= np.trace(G).real
            max_d = max(max_d, float(np.linalg.norm(G - i3, "fro")))
            min_eig = min(min_eig, float(np.linalg.eigvalsh(G)[0]))
            for k in range(3):
                g_diag_min[k] = min(g_diag_min[k], float(G[k, k].real))
                g_diag_max[k] = max(g_diag_max[k], float(G[k, k].real))
    print(f"  W(mubf6_75): max_dI={max_d:.5f} min_eig={min_eig:.5f} "
          f"diag_ranges={[(round(a,4), round(b,4)) for a,b in zip(g_diag_min, g_diag_max)]} ({time.time()-t0:.1f}s)", flush=True)

    # Extreme non-max vertex LP probes
    wst, verts = PC.sample_extreme_W(MC, n_dirs=10, seed=42, force_complex=True)
    nm_res = []
    for vi, Gv in enumerate(verts):
        sr_g = PC.screen_state_povm(MC, 6, G=Gv, cg_sec=5.0, escalate_sec=15.0, seed=100 + vi)
        nm_res.append((round(float(np.linalg.norm(Gv - i3, "fro")), 4), sr_g["method"], sr_g["excluded"], round(float(sr_g["best_lb"] or 0), 4), sr_g.get("lp_restricted")))
    print(f"  nonmax ({wst}, {len(verts)}): {nm_res}", flush=True)

    # Save best_mu_vec orbits count
    mu = cg.get("best_mu_vec")
    mu_nz = int(np.sum(np.asarray(mu) > 1e-8)) if mu is not None else 0
    return {
        "stab_size": len(stab), "nr": MC.nr, "nl": MC.nl, "nw": MC.nw, "inc_hist": ih,
        "cg_lp": cg["lp_restricted"], "cg_lb": cg["best_lb"], "cg_complete": cg["complete"],
        "milp_ub": kv if cols else None, "mu_nz": mu_nz,
        "w_max_dI": round(max_d, 6), "w_min_eig": round(min_eig, 6),
        "w_diag_ranges": [(round(a, 5), round(b, 5)) for a, b in zip(g_diag_min, g_diag_max)],
        "nonmax_probes": nm_res,
    }


def probe_b6_plus_tet():
    print("\n=== [2] PROBE REVERSED Peres-33 7x7 (`b6 + tet`, m=7, K=6) ===", flush=True)
    t0 = time.time()
    wcert = json.loads((ROOT / "round8" / "hunt_alg_povm" / "certs" / "peres33_7x7_real_game_r8.json").read_text())
    def z2f(v):
        a = np.array([c[0] + c[1] * S2 for c in v], dtype=float)
        return a / np.linalg.norm(a)
    s_vecs = [[z2f(v) for v in s] for s in wcert["bob_z2"]]
    dv, sr = PC.dedup_setting_rays(s_vecs, tol=1e-9)
    MC = PC.build_mc_r8(dv, sr, max_exact=5000)
    mx_i, ng3, ih = PC.line_inc_stats(MC)
    print(f"  nr={MC.nr} nl={MC.nl} nw={MC.nw} (raw=2916) comp={MC.is_complete} inc_hist={ih}", flush=True)

    i3 = np.eye(3, dtype=complex) / 3.0
    in_w, _ = E.check_in_W(MC, i3, tol=1e-9)
    print(f"  I_3/3 in W: {in_w}", flush=True)

    # Check W_R span across 40 traceless real symmetric directions (and complex W_C!)
    rng = np.random.default_rng(17)
    r_dirs = []
    for i in range(3):
        D = np.zeros((3, 3), complex); D[i, i] = 1.0
        r_dirs.append(D); r_dirs.append(-D)
    for i, j in ((0, 1), (0, 2), (1, 2)):
        D = np.zeros((3, 3), complex); D[i, j] = D[j, i] = 1.0 / S2
        r_dirs.append(D); r_dirs.append(-D)
    for _ in range(28):
        A = rng.normal(size=(3, 3)); D = 0.5 * (A + A.T); D -= np.trace(D) * np.eye(3) / 3.0
        r_dirs.append((D / np.linalg.norm(D, "fro")).astype(complex))
    act = None; max_d = 0.0; min_eig = 1.0; g_diag_min = [1, 1, 1]; g_diag_max = [0, 0, 0]
    for D in r_dirs:
        r = E.solve_W_active(MC, objective_D=D, init_words=act, max_rounds=35, batch_add=14, tol=1e-9, force_complex=False)
        if r["feasible"] is True:
            act = r["active"]
            G = np.real(0.5 * (r["G"] + r["G"].conj().T)); G /= np.trace(G)
            max_d = max(max_d, float(np.linalg.norm(G - i3, "fro")))
            min_eig = min(min_eig, float(np.linalg.eigvalsh(G)[0]))
            for k in range(3):
                g_diag_min[k] = min(g_diag_min[k], float(G[k, k]))
                g_diag_max[k] = max(g_diag_max[k], float(G[k, k]))
    print(f"  W_R(b6+tet): max_dI={max_d:.6f} min_eig={min_eig:.6f} "
          f"diag_ranges={[(round(a,5), round(b,5)) for a,b in zip(g_diag_min, g_diag_max)]}", flush=True)

    # Check imaginary skew part in W_C(b6+tet)
    D_im = np.array([[0, 1j, 0], [-1j, 0, 0], [0, 0, 0]], complex) / S2
    ri = E.solve_W_active(MC, objective_D=D_im, max_rounds=25, batch_add=14, tol=1e-9, force_complex=True)
    im_max = float(np.max(np.abs(np.imag(ri["G"])))) if ri["feasible"] is True else None
    print(f"  W_C(b6+tet) skew-imag test: feas={ri['feasible']} max|Im(G)|={im_max}", flush=True)

    # Clique check at I_3/3
    cone = PC.make_cone_safe(MC, G=i3)
    hard = sorted(range(MC.nw), key=lambda w: (MC.elig_word(w).bit_count(), w))
    clq = E.find_clique(MC, cone, hard[:min(MC.nw, 100)], 8, budget=25000)
    print(f"  Max clique found at I_3/3 (target 7): len={len(clq)}", flush=True)

    # Exact CG at I_3/3 (do NOT stop early so we see exact f_cov!)
    cg = PC.run_cg_rigorous(
        MC, cone, seed_proj=True, filter_seeds=False, seed_greedy=35,
        stop_lb=10.0, seconds=45.0, max_iter=100, node_budget=30000, multi_col=6, return_cols=True,
    )
    print(f"  I_3/3 CG: status={cg['status']} lp={cg['lp_restricted']} lb={cg['best_lb']:.6f} "
          f"iters={cg['iters']} n_cols={cg['n_cols']} ({cg['time']}s)", flush=True)
    cols = cg.get("cols", [])
    kv = None
    if cols:
        kv, ch = COV.milp_min_cover(cols, MC.nw, time_limit=15.0)
        print(f"  I_3/3 MILP upper bound on harvested cols: {kv}  (NOTE: <=6 would be a 6x7=42 GAME!!)", flush=True)

    # K=6 refutation at I_3/3
    ok6, S6, nd6 = RK.refute_kpart(MC, cone, K=6, seed_wis=hard[:12], max_steps=50, node_cap=40000, time_cap=10.0)
    print(f"  I_3/3 K=6 refute_kpart: ok={ok6} |S|={len(S6)} nodes={nd6}", flush=True)

    # Extreme non-maximal vertices in W_R(b6+tet)
    wst, verts = PC.sample_extreme_W(MC, n_dirs=14, seed=77, force_complex=False)
    nm_res = []
    for vi, Gv in enumerate(verts):
        sr_g = PC.screen_state_povm(MC, 6, G=Gv, cg_sec=5.0, escalate_sec=18.0, seed=200 + vi)
        nm_res.append((round(float(np.linalg.norm(Gv - i3, "fro")), 5), sr_g["method"], sr_g["excluded"], round(float(sr_g["best_lb"] or 0), 4), sr_g.get("lp_restricted")))
    print(f"  nonmax ({wst}, {len(verts)}): {nm_res} ({time.time()-t0:.1f}s)", flush=True)

    return {
        "nr": MC.nr, "nl": MC.nl, "nw": MC.nw, "raw_words": 2916, "inc_hist": ih,
        "w_R_max_dI": round(max_d, 6), "w_R_min_eig": round(min_eig, 6),
        "w_R_diag_ranges": [(round(a, 5), round(b, 5)) for a, b in zip(g_diag_min, g_diag_max)],
        "w_C_max_imag_probe": im_max,
        "clique_at_I": len(clq),
        "cg_lp": cg["lp_restricted"], "cg_lb": cg["best_lb"], "cg_complete": cg["complete"],
        "milp_ub": kv, "k6_ref_at_I": ok6, "k6_S": len(S6), "k6_nodes": int(nd6),
        "nonmax_probes": nm_res,
    }


def main():
    r1 = probe_mubf6()
    r2 = probe_b6_plus_tet()
    out = {"mubf6_75_m7": r1, "b6_plus_tet": r2}
    op = M6 / "results" / "initial_probe_r8w2.json"
    op.write_text(json.dumps(out, indent=2) + "\n", encoding="utf-8")
    print(f"\nSAVED {op.name}", flush=True)


if __name__ == "__main__":
    main()
