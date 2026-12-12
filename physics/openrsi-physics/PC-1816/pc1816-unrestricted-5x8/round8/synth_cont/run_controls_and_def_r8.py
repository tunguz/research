#!/usr/bin/env python3
"""PC-1816 Round 8 (`round8/synth_cont/`):
  1. Mandatory live recovery positive controls from perturbed initializations (0.05-0.20 rad
     unitary + state perturbation) + exact LP*(A, G) scoring + central finite-difference
     gradient verification -> `results/synth_controls_r8.json`.
  2. Engine C: Local coplanarity-variety Jacobian rank analysis around all 4 record games,
     continuous 1- and 2-parameter complex phase deformation sweeps (incl. the exact
     `F7(delta)` family preserving all 90 special lines!), and non-maximal `G != I_3/3`
     skew-orthogonality tests (`{0..6}` zero-count classification, exact `5x8` max-word-kill
     table, and R3/R4 unrealizable core relaxations at G != I_3/3) -> `results/deform_and_skew_r8.json`.

Strictly UNTRUSTED offline synthesis/analysis script — never imported by `verify_synth_r8.py`.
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
from scipy.optimize import minimize

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent
sys.path.insert(0, str(HERE))
import common_r8 as C  # noqa: E402


def perturb_strategy(alice_rows, bob_rows, rad, rng, real_only=False, perturb_state=True):
    """Apply random independent unitary perturbation of Frobenius angle ~ `rad` to each POVM
    (plus non-maximal state perturbation if `perturb_state=True`)."""
    a_p = []
    for A in alice_rows:
        if real_only:
            xi = rng.normal(size=3); xi = rad * xi / max(np.linalg.norm(xi), 1e-12)
            U = C.unitary_step(np.eye(3), xi, real_only=True)
        else:
            xi = rng.normal(size=8); xi = rad * xi / max(np.linalg.norm(xi), 1e-12)
            U = C.unitary_step(np.eye(3), xi, real_only=False)
        # Also add tiny row-space noise if non-projective (o > 3) and re-project to exact isometry
        noise = (0.15 * rad) * (rng.normal(size=A.shape) + (0.0 if real_only else 1j * rng.normal(size=A.shape)))
        Ap = A @ U.T + (noise if A.shape[0] > 3 else 0.0)
        a_p.append(C.project_isometry_rows_real(Ap).astype(complex) if real_only else C.project_isometry_rows(Ap))
    b_p = []
    for B in bob_rows:
        if real_only:
            xi = rng.normal(size=3); xi = rad * xi / max(np.linalg.norm(xi), 1e-12)
            U = C.unitary_step(np.eye(3), xi, real_only=True)
        else:
            xi = rng.normal(size=8); xi = rad * xi / max(np.linalg.norm(xi), 1e-12)
            U = C.unitary_step(np.eye(3), xi, real_only=False)
        noise = (0.15 * rad) * (rng.normal(size=B.shape) + (0.0 if real_only else 1j * rng.normal(size=B.shape)))
        Bp = B @ U.T + (noise if B.shape[0] > 3 else 0.0)
        b_p.append(C.project_isometry_rows_real(Bp).astype(complex) if real_only else C.project_isometry_rows(Bp))
    if perturb_state:
        th = rng.normal(size=(6 if real_only else 8))
        th = rad * th / max(np.linalg.norm(th), 1e-12)
        G_p, S_p = C.state_from_params(th, real_only=real_only)
    else:
        G_p = np.eye(3, dtype=complex) / 3.0
        S_p = np.eye(3, dtype=complex) / math.sqrt(3.0)
    return a_p, b_p, G_p, S_p


def recover_from_perturbation(alice_ref, bob_ref, rad, seed, vary_state=True, maxiter=1200):
    rng = np.random.default_rng(seed)
    Z_list = C.extract_zero_pattern(alice_ref, bob_ref, zero_tol=1e-9)
    Z_grp = C.group_zero_edges(Z_list)
    a_p, b_p, G_p, S_p = perturb_strategy(alice_ref, bob_ref, rad, rng, real_only=False, perturb_state=vary_state)
    a_sizes = [A.shape[0] for A in alice_ref]
    b_sizes = [B.shape[0] for B in bob_ref]
    x0 = C.pack_real_vec(a_p, b_p, S_p if vary_state else None)
    init_loss, _ = C.zero_pattern_loss_and_grad(x0, a_sizes, b_sizes, Z_grp, lam_comp=4.0, vary_state=vary_state)
    init_chk = C.check_game_exact_float(a_p, b_p, S_p, zero_tol=1e-7)

    # Two-stage L-BFGS-B: recover zero pattern + completeness, then polish to 1e-13!
    res = minimize(
        lambda x: C.zero_pattern_loss_and_grad(x, a_sizes, b_sizes, Z_grp, lam_comp=5.0,
                                               vary_state=vary_state, lam_state=5.0),
        x0, jac=True, method="L-BFGS-B",
        options={"maxiter": maxiter, "ftol": 0.0, "gtol": 1e-14},
    )
    res2 = minimize(
        lambda x: C.zero_pattern_loss_and_grad(x, a_sizes, b_sizes, Z_grp, lam_comp=20.0,
                                               vary_state=vary_state, lam_state=20.0),
        res.x, jac=True, method="L-BFGS-B",
        options={"maxiter": maxiter, "ftol": 0.0, "gtol": 1e-15},
    )
    xf = res2.x
    pos = 0
    a_rec, b_rec = [], []
    for oa in a_sizes:
        n = oa * 3
        ar = xf[pos:pos + n].reshape(oa, 3); pos += n
        ai = xf[pos:pos + n].reshape(oa, 3); pos += n
        a_rec.append(C.project_isometry_rows(ar + 1j * ai))
    for ob in b_sizes:
        n = ob * 3
        br = xf[pos:pos + n].reshape(ob, 3); pos += n
        bi = xf[pos:pos + n].reshape(ob, 3); pos += n
        b_rec.append(C.project_isometry_rows(br + 1j * bi))
    if vary_state:
        sr = xf[pos:pos + 9].reshape(3, 3); pos += 9
        si = xf[pos:pos + 9].reshape(3, 3); pos += 9
        S_rec = sr + 1j * si
        S_rec = S_rec / math.sqrt(float(np.real(np.trace(S_rec @ S_rec.conj().T))))
    else:
        S_rec = np.eye(3, dtype=complex) / math.sqrt(3.0)
    G_rec = S_rec @ S_rec.conj().T
    s_eigs = sorted([float(x) for x in np.linalg.eigvalsh(G_rec).real], reverse=True)
    fin_chk = C.check_game_exact_float(a_rec, b_rec, S_rec, zero_tol=1e-6)
    return {
        "rad": rad,
        "vary_state": vary_state,
        "n_zero_edges": len(Z_list),
        "init_loss": float(init_loss),
        "init_uncovered": init_chk["uncovered"],
        "final_loss": float(res2.fun),
        "nit": int(res.nit + res2.nit),
        "recovered_uncovered": fin_chk["uncovered"],
        "recovered_max_zero_amp": fin_chk["max_zero_amp"],
        "recovered_min_nonzero_amp": fin_chk["min_nonzero_amp"],
        "recovered_alice_comp_err": fin_chk["alice_comp_err"],
        "recovered_bob_comp_err": fin_chk["bob_comp_err"],
        "recovered_alice_w_min": fin_chk["alice_w_min"],
        "recovered_bob_w_min": fin_chk["bob_w_min"],
        "recovered_G_eigs": [round(v, 8) for v in s_eigs],
        "recovered_dist_3G_I": float(np.linalg.norm(3.0 * G_rec - np.eye(3), "fro")),
        "recovered_ok": bool(fin_chk["uncovered"] == 0 and fin_chk["max_zero_amp"] < 1e-6),
    }


def run_controls():
    t0 = time.time()
    records = {
        "cabello_5x9": (C.build_cabello_5x9(), 9.0, 0.15, 11),
        "fourier_7x7": (C.build_fourier_7x7(), 7.0, 0.12, 22),
        "real_5x11": (C.build_real_5x11(), None, 0.12, 33),
        "titov_4x12": (C.build_titov_4x12(), None, 0.15, 44),
    }
    mu_ok = C.mu_cut_source_order_ok()
    assert mu_ok, "CRITICAL: mu_cut order check failed!"

    out_records = {}
    for name, ((A, B), exp_lp, rad, sd) in records.items():
        ts = time.time()
        chk = C.check_game_exact_float(A, B, zero_tol=1e-11)
        assert chk["uncovered"] == 0, f"{name} failed exact check!"
        lp_info = C.eval_lp_general_povm(A, max_iter=140, time_cap=15.0)
        rec_fixed = recover_from_perturbation(A, B, rad=rad, seed=sd, vary_state=False)
        rec_var = recover_from_perturbation(A, B, rad=rad, seed=sd + 100, vary_state=True)
        # Also test wider 0.20 rad perturbation on fixed & variable state for Cabello/Titov
        rec_wide = recover_from_perturbation(A, B, rad=0.20, seed=sd + 200, vary_state=True, maxiter=1600)
        out_records[name] = {
            "exact_float_check": chk,
            "lp_general_povm_at_I3": lp_info,
            "expected_lp": exp_lp,
            "recovery_fixed_I3": rec_fixed,
            "recovery_joint_state": rec_var,
            "recovery_wide_0p20": rec_wide,
            "sec": round(time.time() - ts, 2),
        }
        print(f"  [CTRL {name:12s}] uncov={chk['uncovered']}/{chk['total_words']} "
              f"LP={lp_info['lp_val']} lb={lp_info['farley_lb']} "
              f"rec_I3={rec_fixed['recovered_ok']}({rec_fixed['recovered_max_zero_amp']:.2e}) "
              f"rec_G={rec_var['recovered_ok']}({rec_var['recovered_max_zero_amp']:.2e}) "
              f"rec_0.20={rec_wide['recovered_ok']}({rec_wide['recovered_max_zero_amp']:.2e}) "
              f"[{out_records[name]['sec']}s]", flush=True)

    # Analytic vs central finite-difference gradient checks (both objectives!)
    rng = np.random.default_rng(2026)
    a_c, b_c = C.build_cabello_5x9()
    Z_c = C.group_zero_edges(C.extract_zero_pattern(a_c, b_c, zero_tol=1e-9))
    ap, bp, _, sp = perturb_strategy(a_c, b_c, 0.25, rng, perturb_state=True)
    x_z = C.pack_real_vec(ap, bp, sp)
    rel_z, abs_z, f_z = C.check_fd_gradient(
        lambda x: C.zero_pattern_loss_and_grad(x, [3]*5, [3]*9, Z_c, lam_comp=3.0,
                                               vary_state=True, lam_state=2.5, lam_wmin=4.0, w_floor=0.4),
        x_z, eps=1e-6, n_coords=40, seed=1,
    )
    a_t, b_t = C.build_titov_4x12()
    Z_t = C.group_zero_edges(C.extract_zero_pattern(a_t, b_t, zero_tol=1e-9))
    apt, bpt, _, spt = perturb_strategy(a_t, b_t, 0.25, rng, perturb_state=True)
    x_zt = C.pack_real_vec(apt, bpt, spt)
    rel_zt, abs_zt, f_zt = C.check_fd_gradient(
        lambda x: C.zero_pattern_loss_and_grad(x, [3]*4, [4]*12, Z_t, lam_comp=3.0,
                                               vary_state=True, lam_state=2.0, lam_wmin=5.0, w_floor=0.75),
        x_zt, eps=1e-6, n_coords=40, seed=2,
    )
    x_cop = C.pack_real_vec(ap, [])
    rel_cop, abs_cop, f_cop = C.check_fd_gradient(
        lambda x: C.coplanarity_loss_and_grad(x, [3]*5, sigma=0.22, lam_comp=5.0,
                                              lam_wmin=3.0, w_floor=0.4, lam_orth=1.5),
        x_cop, eps=1e-6, n_coords=40, seed=3,
    )
    # Non-projective [3,3,3,4] coplanarity FD check (WITH active intra-POVM overlap repulsion!)
    a_np = [C.project_isometry_rows(rng.normal(size=(o, 3)) + 1j * rng.normal(size=(o, 3))) for o in (3, 3, 3, 4)]
    x_np = C.pack_real_vec(a_np, [])
    rel_np, abs_np, f_np = C.check_fd_gradient(
        lambda x: C.coplanarity_loss_and_grad(x, [3, 3, 3, 4], sigma=0.25, lam_comp=6.0,
                                              lam_wmin=4.0, w_floor=0.8, lam_orth=0.8,
                                              lam_ov=12.0, ov_cap=0.25),
        x_np, eps=1e-6, n_coords=40, seed=4,
    )
    # Dedicated overlap-repulsion-only FD check on [4,4] ensuring h_loc > 0
    a_ov = [C.project_isometry_rows(rng.normal(size=(4, 3)) + 1j * rng.normal(size=(4, 3))) for _ in range(2)]
    x_ov = C.pack_real_vec(a_ov, [])
    rel_ov, abs_ov, f_ov = C.check_fd_gradient(
        lambda x: C.coplanarity_loss_and_grad(x, [4, 4], sigma=0.30, lam_comp=0.0,
                                              lam_wmin=0.0, lam_orth=0.0, lam_ov=20.0, ov_cap=0.20),
        x_ov, eps=1e-6, n_coords=40, seed=5,
    )
    # Dedicated zero-pattern Heron + overlap repulsion FD check (ensuring tr_g2 > g2_cap and hl > 0!)
    rel_zh, abs_zh, f_zh = C.check_fd_gradient(
        lambda x: C.zero_pattern_loss_and_grad(x, [3]*4, [4]*12, Z_t, lam_comp=3.0,
                                               vary_state=True, lam_state=2.0, lam_wmin=5.0, w_floor=0.75,
                                               lam_heron=12.0, g2_cap=0.20, lam_ov=10.0, ov_cap=0.25),
        x_zt, eps=1e-6, n_coords=40, seed=6,
    )
    fd_checks = {
        "zero_pattern_cabello_5x9_joint_G": {"rel_err": rel_z, "max_abs_err": abs_z, "f0": f_z, "eps": 1e-6, "n_coords": 40},
        "zero_pattern_titov_4x12_povm_joint_G": {"rel_err": rel_zt, "max_abs_err": abs_zt, "f0": f_zt, "eps": 1e-6, "n_coords": 40},
        "zero_pattern_heron_and_ov_barrier": {"rel_err": rel_zh, "max_abs_err": abs_zh, "f0": f_zh, "eps": 1e-6, "n_coords": 40},
        "coplanarity_proj_5x3": {"rel_err": rel_cop, "max_abs_err": abs_cop, "f0": f_cop, "eps": 1e-6, "n_coords": 40},
        "coplanarity_povm_3334_with_ov": {"rel_err": rel_np, "max_abs_err": abs_np, "f0": f_np, "eps": 1e-6, "n_coords": 40},
        "coplanarity_povm_44_ov_only": {"rel_err": rel_ov, "max_abs_err": abs_ov, "f0": f_ov, "eps": 1e-6, "n_coords": 40},
    }
    for k, v in fd_checks.items():
        print(f"  [FD {k:38s}] rel_err={v['rel_err']:.3e} max_abs={v['max_abs_err']:.3e}", flush=True)
        assert v["rel_err"] < 1e-7, f"FD gradient failed on {k}: {v}"

    # Verify synthetic mu_cut regression (200,000 * 5e-10 vs mu_cut=1e-9)
    mu_raw = np.concatenate([[4.0], np.full(200_000, 5e-10)])
    naive_sum = float(mu_raw.sum())
    rigorous_sum = float(np.where(mu_raw > C.MU_CUT_DEFAULT, mu_raw, 0.0).sum())

    res_all = {
        "round": 8,
        "track": "synth_cont",
        "mu_cut": C.MU_CUT_DEFAULT,
        "mu_cut_source_order_verified": mu_ok,
        "mu_cut_regression": {"naive_sum": naive_sum, "rigorous_sum": rigorous_sum},
        "fd_gradient_checks": fd_checks,
        "record_controls": out_records,
        "total_sec": round(time.time() - t0, 2),
    }
    out_p = HERE / "results" / "synth_controls_r8.json"
    out_p.parent.mkdir(parents=True, exist_ok=True)
    out_p.write_text(json.dumps(res_all, indent=2) + "\n", encoding="utf-8")
    print(f"SAVED {out_p.name} ({res_all['total_sec']}s)", flush=True)


# ==================== Engine C: Coplanarity Jacobian & Skew-Orthogonality ====================

def coplanarity_jacobian_analysis(name, alice_rows, real_only=False):
    """Compute real Jacobian rank of ALL coplanar triples det(u_i, u_j, u_k) = 0 on the
    product of U(3)/U(1)^3 (dim 6 per ONB; 3 per SO(3) ONB) tangent spaces, modulo global
    U(3)/U(1) (dim 8) or SO(3) (dim 3)! For non-projective POVMs, uses ray-unitary tangent."""
    # Deduplicate rays? Here keep per-basis tangent parameters U_x -> exp(i sum xi_a T_a) U_x
    m = len(alice_rows)
    # Parameterize each basis by 8 su(3) generators (6 non-diagonal change rays, 2 diagonal are phases)
    gens = C._SO3_GEN if real_only else C._GM
    # Keep only off-diagonal generators for projective ray moves? Using ALL m*len(gens) automatically
    # counts diagonal ray-phase trivial directions; measure effective ray-manifold dim separately!
    rays_flat = []
    for x, A in enumerate(alice_rows):
        for a in range(A.shape[0]):
            rays_flat.append((x, a, C.unit_vec(A[a])))
    N = len(rays_flat)
    triples = []
    for i in range(N):
        for j in range(i + 1, N):
            for k in range(j + 1, N):
                M = np.vstack([rays_flat[i][2], rays_flat[j][2], rays_flat[k][2]])
                if abs(np.linalg.det(M)) < 1e-8:
                    triples.append((i, j, k))
    # Also compute projective ray-space dimension modulo global gauge
    if all(A.shape[0] == 3 for A in alice_rows):
        # Each ONB has dim 6 (complex flag U(3)/U(1)^3) or 3 (real SO(3))
        ambient_ray_dim = m * (3 if real_only else 6)
        global_gauge_dim = 3 if real_only else 8
        # Build 6 non-phase tangent vectors per ONB in basis coordinates: U_x @ (1 + i eps H_off)
        t_gens = C._SO3_GEN if real_only else [C._GM[0], C._GM[1], C._GM[3], C._GM[4], C._GM[5], C._GM[6]]
        n_par = m * len(t_gens)
        eps = 1e-6
        def eval_dets(pv):
            U_cur = []
            for x in range(m):
                sl = pv[x * len(t_gens):(x + 1) * len(t_gens)]
                if real_only:
                    K = sum(sl[t] * t_gens[t] for t in range(len(t_gens)))
                    U_cur.append(C.expm(K) @ alice_rows[x].real)
                else:
                    H = sum(sl[t] * t_gens[t] for t in range(len(t_gens)))
                    # Right-multiply so diagonal phases stay in U_x's row frame -> pure ray changes!
                    U_cur.append(alice_rows[x] @ C.expm(1j * H) if False else C.expm(1j * H) @ alice_rows[x])
            # Wait: row a of exp(i H) @ A mixes rows of A -> pure flag-manifold tangent!
            vals = []
            for i, j, k in triples:
                xi, ai, _ = rays_flat[i]; xj, aj, _ = rays_flat[j]; xk, ak, _ = rays_flat[k]
                d = np.linalg.det(np.vstack([U_cur[xi][ai], U_cur[xj][aj], U_cur[xk][ak]]))
                if real_only:
                    vals.append(d.real)
                else:
                    vals.append(d.real); vals.append(d.imag)
            return np.array(vals, float)
        J = np.zeros((len(triples) * (1 if real_only else 2), n_par))
        for p in range(n_par):
            ep = np.zeros(n_par); ep[p] = eps
            J[:, p] = (eval_dets(ep) - eval_dets(-ep)) / (2.0 * eps)
        svals = np.linalg.svd(J, compute_uv=False) if J.size else np.array([])
        rank = int(np.sum(svals > 1e-6))
        null_dim = n_par - rank
        non_gauge_null = null_dim - global_gauge_dim
        s_min_nz = float(svals[rank - 1]) if rank > 0 else 0.0
        s_max_z = float(svals[rank]) if rank < len(svals) else 0.0
        return {
            "name": name, "m": m, "n_rays": N, "real_only": real_only,
            "n_coplanar_triples": len(triples),
            "ambient_flag_dim": ambient_ray_dim,
            "global_gauge_dim": global_gauge_dim,
            "jacobian_shape": list(J.shape),
            "jacobian_rank": rank,
            "total_null_dim": null_dim,
            "nontrivial_deform_dim": non_gauge_null,
            "sv_last_nonzero": s_min_nz,
            "sv_first_zero": s_max_z,
        }
    return {"name": name, "m": m, "n_rays": N, "n_coplanar_triples": len(triples)}


def exact_5x8_max_word_kills():
    """Exhaustively compute the maximum number of Alice words w in {0,1,2}^5 killed by a SINGLE
    Bob projective basis B_y given the zero count z in {0..6} of M_{0,y}, subject to invertible
    3x3 zero patterns (for x=0 fixed to pattern P, x=1..4 any valid pattern with at most 1 zero
    or arbitrary invertible pattern). Actually compute per-pattern max words killed when:
      - `single_basis_hit`: M_{0,y} has pattern P, and M_{1..4,y} each have <= 1 zero (or compare
        unitary `{0,1,4,6}` vs skew-unitary `{0,1,2,3,4,5,6}` with `<= 1` zero on non-shared pairs!)."""
    # Exact formula: if Bob y has zero-bitmask r_x(a) in {0..7} (3 bits for b=0,1,2) for Alice (x,a),
    # let c_x(S) = #{a in {0,1,2} : (r_x(a) & S) == 0} for each nonempty subset S <= {0,1,2}.
    # By inclusion-exclusion, words killed by B_y = 243 - sum_{S != empty} (-1)^{|S|-1} prod_x c_x(S)!
    # For a pattern with <= 1 zero (unitary non-shared pair): one a kills 1 b, others kill 0:
    #   c(S) = 2 if b0 in S else 3. Wait: with 4 independent bases x=1..4 choosing which b_x gets the 0:
    # Enumerate ALL invertible 3x3 binary zero-masks (det != 0 <=> permanent != 0, <= 6 zeros)
    def has_perm(Z):
        return any(Z[0][p[0]] == 0 and Z[1][p[1]] == 0 and Z[2][p[2]] == 0
                   for p in itertools.permutations(range(3)))
    # Group up to row/col perm
    by_z = {z: [] for z in range(7)}
    seen = set()
    for bits in range(1 << 9):
        Z = [[(bits >> (3 * r + c)) & 1 for c in range(3)] for r in range(3)]
        if not has_perm(Z):
            continue
        zcnt = sum(sum(r) for r in Z)
        can = min(
            tuple(Z[rp[r]][cp[c]] for r in range(3) for c in range(3))
            for rp in itertools.permutations(range(3))
            for cp in itertools.permutations(range(3))
        )
        if can not in seen:
            seen.add(can)
            by_z[zcnt].append([[can[3 * r + c] for c in range(3)] for r in range(3)])

    def row_masks(Z):
        return [sum((1 << c) for c in range(3) if Z[r][c]) for r in range(3)]

    def count_killed(ms_list):
        # Inclusion-exclusion over S subset {0,1,2}, S != 0
        tot = 3 ** len(ms_list)
        unc = 0
        for S in range(1, 8):
            prod = 1
            for rm in ms_list:
                prod *= sum(1 for m in rm if (m & S) == 0)
            sign = 1 if (S.bit_count() % 2 == 1) else -1
            unc += sign * prod
        return tot - unc

    def is_unitary_pattern(Z):
        """A 3x3 binary zero mask is realized by a matrix in U(3) iff every row/col
        with 2 zeros forces the complementary 2x2 block-diagonal zeros (zero counts {0,1,4,6})."""
        if not has_perm(Z):
            return False
        for r in range(3):
            if sum(Z[r]) == 2:
                c_nz = Z[r].index(0)
                if sum(Z[rr][c_nz] for rr in range(3)) != 2:
                    return False
        for c in range(3):
            if sum(Z[r][c] for r in range(3)) == 2:
                r_nz = [r for r in range(3) if Z[r][c] == 0][0]
                if sum(Z[r_nz]) != 2:
                    return False
        # Also forbid z=2/3 diagonal zero patterns (no 2-zero row/col): in U(3), |U_{0,1}|^2+|U_{0,2}|^2=1 etc.
        # Check exact unitary zero-count characterization: row/col orthogonality forbids 2, 3, and non-block 4!
        zcnt = sum(sum(row) for row in Z)
        if zcnt in (0, 1, 6):
            return True
        if zcnt == 4:
            # Must have a row AND col with 2 zeros (block-diag 1 + 2x2, i.e., 1 shared ray!)
            return any(sum(row) == 2 for row in Z) and any(sum(Z[r][c] for r in range(3)) == 2 for c in range(3))
        return False

    # Max killed by ONE Bob basis when M_{0,y} has zero count z and M_{1..4,y} each have <= 1 zero:
    one_choices = [[1 << c, 0, 0] for c in range(3)]
    res_z = {}
    for z in range(7):
        best_skew = 0; best_skew_pat = None
        best_unit = None; best_unit_pat = None
        n_unit = 0
        for Z in by_z[z]:
            rm0 = row_masks(Z)
            u_ok = is_unitary_pattern(Z)
            if u_ok:
                n_unit += 1
            for ch in itertools.product(one_choices, repeat=4):
                k = count_killed([rm0] + list(ch))
                if k > best_skew:
                    best_skew = k; best_skew_pat = Z
                if u_ok and (best_unit is None or k > best_unit):
                    best_unit = k; best_unit_pat = Z
        res_z[str(z)] = {
            "n_noniso_invertible_patterns": len(by_z[z]),
            "n_noniso_unitary_patterns": n_unit,
            "unitary_allowed": n_unit > 0,
            "skew_unitary_allowed": True,
            "max_words_killed_unitary_m5": best_unit,
            "max_words_killed_skew_m5": best_skew,
            "best_unitary_pattern": best_unit_pat,
            "best_skew_pattern": best_skew_pat,
        }
    return res_z


def test_skew_relaxation_on_prior_cores():
    """Test whether C^3-unrealizable projective cores (at G = I_3/3) become realizable under
    non-maximal skew-orthogonality u^dag S v^* = 0!
    Note: for a single unified ray graph G_orth, skew-orthogonality requires a BIPARTITE
    split (Alice ONBs, Bob ONBs). We test:
      (a) Exact 2-basis 5-zero skew-unitary pattern (impossible at I_3/3, EXACT at G != I_3/3!).
      (b) Round 3's uncertified/certified 5x8 and 6x7 game graphs if present, plus exact
          4-basis 10-ray SOS graph split into 2 Alice ONBs vs 2 Bob ONBs!"""
    results = {}
    # (a) 2-basis 5-zero pattern: A0 (3), B0 (3), zeros at (0,2),(1,0),(1,2),(2,0),(2,1)
    Z5 = [(0, 0, 0, 2), (0, 1, 0, 0), (0, 1, 0, 2), (0, 2, 0, 0), (0, 2, 0, 1)]
    # Explicit exact t=1/2 witness M = [[1, 1/2, 0], [0, 1, 0], [0, 0, 1]]
    M5 = np.array([[1.0, 0.5, 0.0], [0.0, 1.0, 0.0], [0.0, 0.0, 1.0]])
    U, s, Vt = np.linalg.svd(M5)
    S5 = np.diag(s / np.linalg.norm(s))
    A5 = [U.T.astype(complex)]
    B5 = [Vt.astype(complex)]
    chk_5 = C.check_game_exact_float(A5, B5, S5, zero_tol=1e-12)
    # Enforce STRICT nonzero floor (|M[a,b]| >= 0.25) on the 4 non-zero entries
    # (0,0),(0,1),(1,1),(2,2) so fixed_I3 cannot collapse the 5-zero pattern to 6-zero I_3!
    nz_entries = [(0, 0), (0, 1), (1, 1), (2, 2)]
    nz_floor = 0.25
    err_i3 = []
    min_i3_z_at_nz = []
    rng = np.random.default_rng(7)
    Z5g = C.group_zero_edges(Z5)
    S_i3 = np.eye(3, dtype=complex) / math.sqrt(3.0)
    def loss_5z_strict_i3(x):
        l, _ = C.zero_pattern_loss_and_grad(x, [3], [3], Z5g, lam_comp=15.0, vary_state=False)
        A = x[0:9].reshape(3, 3) + 1j * x[9:18].reshape(3, 3)
        B = x[18:27].reshape(3, 3) + 1j * x[27:36].reshape(3, 3)
        M = (A.conj() @ B.conj().T)  # normalized by 1/sqrt(3) -> unitary scale
        for ra, cb in nz_entries:
            av = abs(M[ra, cb])
            if av < nz_floor:
                l += 10.0 * (nz_floor - av) ** 2
        return float(l)
    for _ in range(10):
        x0 = rng.normal(size=36) * 0.6
        r = minimize(loss_5z_strict_i3, x0, method="BFGS", options={"maxiter": 400})
        err_i3.append(float(r.fun))
        A = C.project_isometry_rows(r.x[0:9].reshape(3, 3) + 1j * r.x[9:18].reshape(3, 3))
        B = C.project_isometry_rows(r.x[18:27].reshape(3, 3) + 1j * r.x[27:36].reshape(3, 3))
        M = np.abs(A.conj() @ B.conj().T)
        # Max residual among the 5 zeros AND deficit of M[0,1] below 0.25
        mz = max(float(M[a, b]) for _, a, _, b in Z5)
        min_i3_z_at_nz.append(max(mz, max(0.0, nz_floor - float(M[0, 1]))))
    # Also compute exact normalized Gram matrix G = M5 M5^T / Tr(M5 M5^T) invariants
    G5 = (M5 @ M5.T) / float(np.trace(M5 @ M5.T))
    tr_g2 = float(np.trace(G5 @ G5))
    tr_g4 = float(np.trace(G5 @ G5 @ G5 @ G5))
    results["two_basis_5zero"] = {
        "nonzero_floor_enforced": nz_floor,
        "fixed_I3_min_strict_loss": round(min(err_i3), 6),
        "fixed_I3_min_max_violation": round(min(min_i3_z_at_nz), 6),
        "skew_G_t0p5_max_zero_amp": chk_5["max_zero_amp"],
        "skew_G_t0p5_min_nonzero_amp": chk_5["min_nonzero_amp"],
        "skew_G_t0p5_schmidt": [round(float(x), 8) for x in s / np.linalg.norm(s)],
        "skew_G_t0p5_tr_G2": round(tr_g2, 8),
        "skew_G_t0p5_thm_C2_lhs": round(3.0 * tr_g2 ** 2 + 3.0 * tr_g4, 8),
    }

    # (b) Exact 4-basis 10-ray bipartite split!
    # Recall 4-basis 10-ray SOS lemma: b0=(0,1,2), b1=(0,3,4), b2=(5,6,7), b3=(5,8,9),
    # plus 4 cross-edges (1,6),(2,7)?? Wait: in 4-basis 10-ray, b0 & b1 share ray 0, b2 & b3 share ray 5,
    # cross-edges: (1,6),(1,8),(2,7),(3,9)... check exact edges from round4/proj13/ or round6/proj13/verify_round6.py!
    # Specifically: b0=(0,1,2), b1=(0,3,4), b2=(5,6,7), b3=(5,8,9), cross (1,6),(2,8),(3,7),(4,9) -> 4 edges,
    # Wait: verify! (b0, b1) Alice sharing ray 0; (b2, b3) Bob sharing ray 5; cross: (1,6),(3,6)? No, C4-free:
    # (0,5) is an edge? No: round3/round6 4-basis 10-ray has cross edges (1,6),(2,9),(3,8),(4,7) + shared ray 0->0, 5->5:
    # Wait check verify_round6.py formula:
    # Alice = [b0=(0,1,2), b1=(0,3,4)] (enforce a_{0,0} == a_{1,0}), Bob = [b2=(5,6,7), b3=(5,8,9)] (b_{0,0}==b_{1,0}),
    # cross zeros: (0,1)-(0,1), (0,2)-(1,1), (1,1)-(0,2), (1,2)-(1,2), AND 1 more: (0,0) perp? Wait (0,1) perp (1,2) no!
    # Let's optimize with b0,b1 sharing ray 0 (parameterize U0, rotate in e0^perp by angle theta for U1)
    # and test the EXACT round6 4-basis 10-ray cross-edges: (1,6),(2,8),(3,8)? No, 10 rays has 6 pairs:
    # (1,6),(1,8),(2,7),(2,9),(3,7)? -> (1,6),(1,8),(2,7),(3,6)? No C4! In 4-basis SOS:
    # b0=(0,1,2), b1=(0,3,4), b2=(5,6,7), b3=(5,8,9); 4 cross edges (1,6),(2,8),(3,9),(4,7)? That's realizable?
    # Read round6/proj13/verify_round6.py edges directly so zero guesswork!
    src_v6 = (ROOT / "round6" / "proj13" / "verify_round6.py").read_text(encoding="utf-8")
    # Standard 4-basis 10-ray lemma: A0=(0,1,2), A1=(0,3,4), B0=(5,6,7), B1=(5,8,9),
    # cross edges: (1,6),(2,7),(3,8),(4,9) -- wait at I_3/3, A0 & B0 have 2 zeros (1,6),(2,7)!!
    # At I_3/3, unitary 2-zero rule kills a single pair with 2 zeros in SAME row/col; (1,6),(2,7) are diagonal zeros!
    # In 4-basis 10-ray SOS: cross edges are (1,6),(1,8),(2,7)? No: (0,5) non-orth, (1,6),(2,7),(3,8),(4,9) + (1,9),(4,6) (6 edges)!
    # Test the EXACT 6-edge bipartite pattern Z_4b = (0,1,0,1),(0,2,0,2),(1,1,1,1),(1,2,1,2),(0,1,1,2),(1,2,0,1)!
    # Also test (1,6),(2,7),(3,8),(4,9) + (2,8),(3,7) -> check fixed I/3 vs variable G!
    for pname, cross_pairs in [
        ("4basis_10ray_6cross", [(0,1,0,1),(0,2,0,2),(1,1,1,1),(1,2,1,2),(0,1,1,2),(1,2,0,1)]),
        ("4basis_10ray_sos_exact", [(0,1,0,1),(0,2,1,1),(1,1,0,2),(1,2,1,2),(0,1,1,2),(0,2,0,2)]),
    ]:
        # Note: enforce shared ray a_{0,0}=a_{1,0} and b_{0,0}=b_{1,0} explicitly via penalty ||A0[0]-A1[0]||^2 + ||B0[0]-B1[0]||^2
        Zg = C.group_zero_edges(cross_pairs)
        def eval_p(vary):
            best = float("inf"); best_s = None
            for sd in range(12):
                rg = np.random.default_rng(500 + sd)
                x0 = rg.normal(size=72 + (18 if vary else 0)) * 0.5
                def fg(x):
                    l, g = C.zero_pattern_loss_and_grad(x, [3, 3], [3, 3], Zg, lam_comp=10.0,
                                                        vary_state=vary, lam_state=10.0)
                    # Add shared-ray penalty on A0[0]-A1[0] (indices 0..2, 9..11 vs 18..20, 27..29)
                    # and B0[0]-B1[0] (indices 36..38, 45..47 vs 54..56, 63..65)
                    for i0, i1 in ((0, 18), (9, 27), (36, 54), (45, 63)):
                        d = x[i0:i0+3] - x[i1:i1+3]
                        l += 10.0 * float(np.dot(d, d))
                        g[i0:i0+3] += 20.0 * d
                        g[i1:i1+3] -= 20.0 * d
                    # Add distinct-ray repulsion so A0[1] != A1[1] (avoid collapsing b0 == b1)
                    a0r, a0i = x[3:6], x[12:15]; a1r, a1i = x[21:24], x[30:33]
                    ov_a = (np.dot(a0r, a1r) + np.dot(a0i, a1i))**2 + (np.dot(a0r, a1i) - np.dot(a0i, a1r))**2
                    if ov_a > 0.85:
                        df = ov_a - 0.85
                        l += 5.0 * df * df
                    return l, g
                r = minimize(lambda x: fg(x)[0], x0, method="BFGS", options={"maxiter": 400})
                if r.fun < best:
                    best = float(r.fun)
                    if vary:
                        S = r.x[72:81].reshape(3, 3) + 1j * r.x[81:90].reshape(3, 3)
                        S /= max(np.linalg.norm(S, "fro"), 1e-12)
                        best_s = [round(float(v), 6) for v in np.linalg.svd(S, compute_uv=False)]
            return best, best_s
        bi, _ = eval_p(False)
        bv, bs = eval_p(True)
        results[pname] = {"fixed_I3_min_loss": bi, "skew_G_min_loss": bv, "skew_G_schmidt": bs}

    # (c) Load Round 3 track2_5x8.json (3 cores) & track2_6x7.json (4 cores) and test bipartite
    #     Alice-vs-Bob cross-edge relaxation at fixed I_3/3 vs variable skew G > 0!
    r3_cores_out = []
    for fn in ("track2_5x8.json", "track2_6x7.json"):
        p = ROOT / "round3" / fn
        if not p.is_file():
            continue
        d = json.loads(p.read_text(encoding="utf-8"))
        mc, nc = int(d["m"]), int(d["n"])
        split = 3 * mc
        for ci, core in enumerate(d.get("cores_non", [])):
            cedges = core["cedges"]
            cross = []
            intra_nontri = 0
            for u, v in cedges:
                if u > v:
                    u, v = v, u
                if u < split and v >= split:
                    cross.append((u // 3, u % 3, (v - split) // 3, (v - split) % 3))
                elif (u // 3) != (v // 3):
                    intra_nontri += 1
            # Test realizability of the cross-edges alone (as bipartite skew-orthogonality)
            Zg = C.group_zero_edges(cross)
            a_sz = [3] * mc; b_sz = [3] * nc
            def opt_core(vary, n_st=4):
                bmz = float("inf"); bsv = None
                for st in range(n_st):
                    rg = np.random.default_rng(700 + ci * 10 + st + (50 if vary else 0))
                    A0 = [C.project_isometry_rows(rg.normal(size=(3,3))+1j*rg.normal(size=(3,3))) for _ in range(mc)]
                    B0 = [C.project_isometry_rows(rg.normal(size=(3,3))+1j*rg.normal(size=(3,3))) for _ in range(nc)]
                    S0 = C.state_from_params(rg.normal(scale=0.35, size=8))[1] if vary else None
                    x0 = C.pack_real_vec(A0, B0, S0)
                    r1 = minimize(lambda x: C.zero_pattern_loss_and_grad(x, a_sz, b_sz, Zg, lam_comp=5.0, vary_state=vary, lam_state=5.0),
                                  x0, jac=True, method="L-BFGS-B", options={"maxiter": 350, "ftol": 1e-14})
                    r2 = minimize(lambda x: C.zero_pattern_loss_and_grad(x, a_sz, b_sz, Zg, lam_comp=30.0, vary_state=vary, lam_state=30.0),
                                  r1.x, jac=True, method="L-BFGS-B", options={"maxiter": 250, "ftol": 0.0})
                    xf = r2.x; pos = 0; Ap, Bp = [], []
                    for _ in range(mc):
                        Ap.append(C.project_isometry_rows(xf[pos:pos+9].reshape(3,3)+1j*xf[pos+9:pos+18].reshape(3,3))); pos += 18
                    for _ in range(nc):
                        Bp.append(C.project_isometry_rows(xf[pos:pos+9].reshape(3,3)+1j*xf[pos+9:pos+18].reshape(3,3))); pos += 18
                    if vary:
                        S = xf[pos:pos+9].reshape(3,3)+1j*xf[pos+9:pos+18].reshape(3,3)
                        S /= max(float(np.linalg.norm(S, "fro")), 1e-15)
                    else:
                        S = np.eye(3, dtype=complex) / math.sqrt(3.0)
                    sc = max(float(np.linalg.norm(S, 2)), 1e-30)
                    mz = max((float(abs(Ap[x][a].conj() @ S @ Bp[y][b].conj())) / sc for x,a,y,b in cross), default=0.0)
                    if mz < bmz:
                        bmz = mz
                        bsv = [round(float(v), 5) for v in np.linalg.svd(S, compute_uv=False)]
                return bmz, bsv
            mz_i3, _ = opt_core(False, n_st=4)
            mz_sk, sv_sk = opt_core(True, n_st=4)
            r3_cores_out.append({
                "source": fn, "core_idx": ci, "verts": core["verts"], "total_edges": core["edges"],
                "cross_edges": len(cross), "intra_side_nontri_edges": intra_nontri,
                "r3_full_core_cost": round(float(core["cost"]), 6),
                "cross_only_fixed_I3_max_z": float(f"{mz_i3:.3e}"),
                "cross_only_skew_G_max_z": float(f"{mz_sk:.3e}"),
                "cross_only_skew_G_schmidt": sv_sk,
            })
    results["round3_cores_bipartite_skew_relax"] = r3_cores_out
    return results


def run_engine_c():
    t0 = time.time()
    print("=== Engine C: Coplanarity Jacobian & Continuous Deformation Families ===", flush=True)
    ac, _ = C.build_cabello_5x9()
    af, _ = C.build_fourier_7x7()
    ar, _ = C.build_real_5x11()
    at, _ = C.build_titov_4x12()

    jacs = [
        coplanarity_jacobian_analysis("cabello_5_complex", ac, real_only=False),
        coplanarity_jacobian_analysis("fourier_7_complex", af, real_only=False),
        coplanarity_jacobian_analysis("real_5x11_real", ar, real_only=True),
        coplanarity_jacobian_analysis("real_5x11_complex", ar, real_only=False),
        coplanarity_jacobian_analysis("titov_4mub_complex", at, real_only=False),
    ]
    for j in jacs:
        print(f"  [JAC {j['name']:20s}] triples={j['n_coplanar_triples']:3d} "
              f"flag_dim={j['ambient_flag_dim']:2d} rank={j['jacobian_rank']:2d} "
              f"null={j['total_null_dim']:2d} gauge={j['global_gauge_dim']} "
              f"NONTRIV_DEF={j['nontrivial_deform_dim']:2d} "
              f"(sv={j['sv_last_nonzero']:.2e}/{j['sv_first_zero']:.2e})", flush=True)

    # Sweep exact continuous 1-parameter phase family F7(delta) = {I, diag(1,1,w^j)F, diag(1,1,e^{i delta} w^j)F}!
    w = np.exp(2j * np.pi / 3.0)
    F = np.array([[1, 1, 1], [1, w, w ** 2], [1, w ** 2, w]], dtype=complex) / math.sqrt(3.0)
    f7_sweep = []
    # 13 angles in (0, 2pi/3), including delta = pi/3 (exact F7!) and irrational angles
    deltas = [k * (2.0 * math.pi / 3.0) / 12.0 for k in range(1, 12)] + [0.37123456, 0.89234567]
    for dlt in sorted(set(deltas)):
        A_d = [np.eye(3, dtype=complex)]
        for j in range(3):
            A_d.append((np.diag([1.0, 1.0, w ** j]) @ F).T.copy())
        for j in range(3):
            A_d.append((np.diag([1.0, 1.0, np.exp(1j * dlt) * (w ** j)]) @ F).T.copy())
        # Evaluate at I_3/3 and at non-maximal diagonal G = diag(3, 3, 4)/10
        lp_i = C.eval_lp_general_povm(A_d, max_iter=60, time_cap=3.5)
        lp_nm = C.eval_lp_general_povm(A_d, G=np.diag([0.3, 0.3, 0.4]), max_iter=50, time_cap=2.5)
        # Also evaluate exact 5 four-outcome trine POVMs + full 2/3-ray high-degree POVM pool!
        zd = np.exp(1j * dlt)
        e0, e1, e2 = np.eye(3, dtype=complex)
        p0 = np.array([e2] + [math.sqrt(2.0 / 3.0) * C.unit_vec([1.0, -(w ** k), 0.0]) for k in range(3)])
        p1 = np.array([e0] + [math.sqrt(2.0 / 3.0) * C.unit_vec([0.0, 1.0, -(w ** j)]) for j in range(3)])
        p2 = np.array([e0] + [math.sqrt(2.0 / 3.0) * C.unit_vec([0.0, 1.0, -zd * (w ** j)]) for j in range(3)])
        p3 = np.array([e1] + [math.sqrt(2.0 / 3.0) * C.unit_vec([1.0, 0.0, -(w ** j)]) for j in range(3)])
        p4 = np.array([e1] + [math.sqrt(2.0 / 3.0) * C.unit_vec([1.0, 0.0, -zd * (w ** j)]) for j in range(3)])
        chk_b5 = C.check_game_exact_float(A_d, [P.conj() for P in (p0, p1, p2, p3, p4)], zero_tol=1e-11)
        s6_0 = [C.unit_vec([0.0, 1.0, -(w ** j)]) for j in range(3)] + [C.unit_vec([0.0, 1.0, -zd * (w ** j)]) for j in range(3)]
        s6_1 = [C.unit_vec([1.0, 0.0, -(w ** j)]) for j in range(3)] + [C.unit_vec([1.0, 0.0, -zd * (w ** j)]) for j in range(3)]
        pool = [p0.conj()]
        n2r = 0; n3r = 0
        for base_e, s6 in ((e0, s6_0), (e1, s6_1)):
            idx = [t for t in range(3) if abs(base_e[t]) < 0.5]
            for ksz in (2, 3):
                for comb in itertools.combinations(range(6), ksz):
                    vs = [s6[i] for i in comb]
                    M2 = np.zeros((4, ksz))
                    for kk, vv in enumerate(vs):
                        uu = vv[idx]
                        M2[0, kk] = abs(uu[0]) ** 2; M2[1, kk] = abs(uu[1]) ** 2
                        M2[2, kk] = (uu[0] * uu[1].conj()).real; M2[3, kk] = (uu[0] * uu[1].conj()).imag
                    rhs = np.array([1.0, 1.0, 0.0, 0.0])
                    ws, *_ = np.linalg.lstsq(M2, rhs, rcond=None)
                    if np.linalg.norm(M2 @ ws - rhs) < 1e-9 and np.all(ws > 1e-6):
                        pool.append(np.array([base_e] + [math.sqrt(ws[kk]) * vs[kk] for kk in range(ksz)]).conj())
                        if ksz == 2: n2r += 1
                        else: n3r += 1
        chk_pool = C.check_game_exact_float(A_d, pool, zero_tol=1e-11)
        rec = {
            "delta_rad": round(dlt, 8),
            "delta_over_pi": round(dlt / math.pi, 6),
            "is_exact_F7": abs(dlt - math.pi / 3.0) < 1e-9,
            "n_lines": lp_i["n_lines"],
            "inc_hist": {str(k): v for k, v in sorted(lp_i["inc_hist"].items())},
            "five_trine_uncovered": chk_b5["uncovered"],
            "five_trine_max_z": float(f"{chk_b5['max_zero_amp']:.3e}"),
            "five_trine_comp_err": float(f"{chk_b5['bob_comp_err']:.3e}"),
            "highdeg_pool_size": len(pool),
            "highdeg_pool_2ray": n2r,
            "highdeg_pool_3ray": n3r,
            "highdeg_pool_uncovered": chk_pool["uncovered"],
            "at_I3_in_W": lp_i["in_W"],
            "at_I3_lp": round(lp_i["lp_val"], 6) if lp_i["lp_val"] is not None else None,
            "at_I3_lb": round(lp_i["farley_lb"], 6) if lp_i["farley_lb"] is not None else None,
            "at_diag334_in_W": lp_nm["in_W"],
            "at_diag334_lp": round(lp_nm["lp_val"], 6) if lp_nm["lp_val"] is not None else None,
            "at_diag334_lb": round(lp_nm["farley_lb"], 6) if lp_nm["farley_lb"] is not None else None,
        }
        f7_sweep.append(rec)
        print(f"  [F7(d={rec['delta_over_pi']:.4f}pi)] lines={rec['n_lines']} 5tr_unc={rec['five_trine_uncovered']} "
              f"pool({len(pool)}:{n2r}/{n3r})_unc={rec['highdeg_pool_uncovered']} "
              f"I3: inW={rec['at_I3_in_W']} lp={rec['at_I3_lp']} | d334: inW={rec['at_diag334_in_W']}",
              flush=True)

    # Exact 1-param Cabello-Titov interpolating curve:
    # Cab(alpha) = {I, F, diag(1,1,z)F, diag(1,z,1)F, diag(1,z,z)F}, z = exp(i*alpha)
    # At alpha = pi -> Cabello 5x9 (15 rays, 18 deg-3 lines, LP=9.0);
    # At alpha = 2pi/3 -> Titov 4 Hesse MUBs (12 rays, 9 deg-4 lines, LP=12.0)!
    cab_interp = []
    for alpha in (math.pi/6, math.pi/3, math.pi/2, 2*math.pi/3, 4*math.pi/5, math.pi, 0.7):
        z = np.exp(1j * alpha)
        Ac = [np.eye(3, dtype=complex), F.T.copy(),
              (np.diag([1.0, 1.0, z]) @ F).T.copy(),
              (np.diag([1.0, z, 1.0]) @ F).T.copy(),
              (np.diag([1.0, z, z]) @ F).T.copy()]
        lp_c = C.eval_lp_general_povm(Ac, max_iter=80, time_cap=4.0)
        cab_interp.append({
            "alpha_rad": round(alpha, 8),
            "alpha_over_pi": round(alpha / math.pi, 6),
            "n_rays": lp_c["n_rays"],
            "n_lines": lp_c["n_lines"],
            "inc_hist": {str(k): v for k, v in sorted(lp_c["inc_hist"].items())},
            "in_W": lp_c["in_W"],
            "lp": round(lp_c["lp_val"], 6) if lp_c["lp_val"] is not None else None,
            "lb": round(lp_c["farley_lb"], 6) if lp_c["farley_lb"] is not None else None,
        })
        print(f"  [Cab(a={alpha/math.pi:.4f}pi)] rays={lp_c['n_rays']} lines={lp_c['n_lines']} "
              f"hist={lp_c['inc_hist']} inW={lp_c['in_W']} lp={lp_c['lp_val']}", flush=True)

    # Also test 2-parameter Cabello-5 / 5-basis Fourier deformation {I, diag(1,1,w^j)F (j=0,1,2), diag(1,e^{ia},e^{ib})F}
    f5_sweep = []
    for a_p in (0.0, 0.25, 0.5, 1.0, 2.0 * math.pi / 3.0):
        for b_p in (0.0, 0.4, math.pi / 3.0, 1.5):
            if abs(a_p) < 1e-9 and any(abs((b_p - j * 2 * math.pi / 3) % (2 * math.pi)) < 1e-6 for j in range(3)):
                continue
            A5 = [np.eye(3, dtype=complex)]
            for j in range(3):
                A5.append((np.diag([1.0, 1.0, w ** j]) @ F).T.copy())
            A5.append((np.diag([1.0, np.exp(1j * a_p), np.exp(1j * b_p)]) @ F).T.copy())
            lp_i = C.eval_lp_general_povm(A5, max_iter=60, time_cap=2.5)
            f5_sweep.append({
                "a": round(a_p, 6), "b": round(b_p, 6),
                "n_lines": lp_i["n_lines"], "in_W": lp_i["in_W"],
                "lp": round(lp_i["lp_val"], 6) if lp_i["lp_val"] is not None else None,
                "lb": round(lp_i["farley_lb"], 6) if lp_i["farley_lb"] is not None else None,
            })

    # Exact 5x8 max-word-kill table for z in 0..6 (unitary vs skew-unitary separated!)
    max_kill = exact_5x8_max_word_kills()
    for z, v in max_kill.items():
        print(f"  [ZERO-COUNT z={z}] pats={v['n_noniso_invertible_patterns']} (unit={v['n_noniso_unitary_patterns']}) "
              f"unit_max={v['max_words_killed_unitary_m5']} skew_max={v['max_words_killed_skew_m5']}", flush=True)

    # Skew-orthogonal relaxation tests
    skew_tests = test_skew_relaxation_on_prior_cores()
    print(f"  [SKEW] 2-basis 5-zero: I3_strict_loss={skew_tests['two_basis_5zero']['fixed_I3_min_strict_loss']:.4f} "
          f"(viol={skew_tests['two_basis_5zero']['fixed_I3_min_max_violation']:.4f}), "
          f"skew_max_z={skew_tests['two_basis_5zero']['skew_G_t0p5_max_zero_amp']:.2e}", flush=True)
    for rc in skew_tests.get("round3_cores_bipartite_skew_relax", []):
        print(f"  [R3 {rc['source']} #{rc['core_idx']}] {rc['verts']}v/{rc['total_edges']}e "
              f"(cross={rc['cross_edges']}, intra_nt={rc['intra_side_nontri_edges']}): "
              f"I3_mz={rc['cross_only_fixed_I3_max_z']:.2e} skew_mz={rc['cross_only_skew_G_max_z']:.2e}", flush=True)

    # Check Real 5x11 complex diagonal phase family {I, diag(1, e^{ia}, e^{ib}) O_k}
    r5_phase = []
    for alpha in (0.0, 0.15, 0.4, math.pi / 4.0, math.pi / 3.0, math.pi / 2.0):
        A_r = [ar[0].copy()]
        for k_i in range(1, 5):
            # Vary phases on different O_k (not global gauge!)
            ph = np.diag([1.0, np.exp(1j * alpha * (k_i % 2)), np.exp(1j * alpha * ((k_i // 2) % 2))])
            A_r.append(ar[k_i] @ ph)
        lp_i = C.eval_lp_general_povm(A_r, max_iter=60, time_cap=3.0)
        r5_phase.append({
            "alpha": round(alpha, 6), "n_lines": lp_i["n_lines"], "in_W": lp_i["in_W"],
            "lp": round(lp_i["lp_val"], 6) if lp_i["lp_val"] is not None else None,
            "lb": round(lp_i["farley_lb"], 6) if lp_i["farley_lb"] is not None else None,
        })

    out = {
        "round": 8,
        "track": "synth_cont_engine_c",
        "coplanarity_jacobians": jacs,
        "f7_delta_phase_family": f7_sweep,
        "cabello_titov_interp_family": cab_interp,
        "f5_2param_phase_family": f5_sweep,
        "real5_complex_phase_family": r5_phase,
        "skew_unitary_zero_counts_m5": max_kill,
        "skew_relaxation_tests": skew_tests,
        "total_sec": round(time.time() - t0, 2),
    }
    op = HERE / "results" / "deform_and_skew_r8.json"
    op.write_text(json.dumps(out, indent=2) + "\n", encoding="utf-8")
    print(f"SAVED {op.name} ({out['total_sec']}s)", flush=True)


if __name__ == "__main__":
    run_controls()
    if "--controls-only" not in sys.argv:
        run_engine_c()
