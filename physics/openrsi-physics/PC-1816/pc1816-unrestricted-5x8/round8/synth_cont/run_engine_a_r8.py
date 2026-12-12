#!/usr/bin/env python3
"""PC-1816 Round 8 (`round8/synth_cont/`) — Engine A:
Differentiable coplanarity-attraction + Riemannian/L-BFGS-B + Nelder-Mead/Powell
`LP*(A, G)` continuous synthesizer searching OUTSIDE every discrete library over:
  1. Projective Alice (`[3]*m`, m in {5, 6, 7}) at BOTH `G = I_3/3` and variable `G > 0`
     -> `results/engine_a_proj_r8.json`.
     Families:
       - Deformed Cabello 5 (m=5 -> target T=8)
       - Complex-phase-deformed Real 5x11 (m=5 -> T=8)
       - Deformed Peres-33 top m=5 (T=8) and m=6 (T=7)
       - Deformed `sqrt2_real_ext` ({0, +-1, +-sqrt(2), +-2}^3) low-uncovered m=6 (T=7)
       - All 7 deformed Fourier-7 drop-1 subsets (m=6 -> T=7)
       - Deformed Fourier-7 (m=7 -> T=6, deforming all 7 bases + G simultaneously!)
       - Fresh Haar-random complex & real starts (m=5, 6, 7) driven by multi-scale
         differentiable coplanarity annealing (sigma = 0.35 -> 0.16 -> 0.05) + exact LP*(A, G).
  2. Non-projective rank-1 Alice POVMs with STRICT zero-slack reporting
     (`strict_valid`: w_min >= 0.05, ov_max <= 0.90, comp_err <= 1e-12, separated from `soft`!)
     -> `results/engine_a_povm_r8.json`.
     Profiles:
       - m=5 (T=8): [3,3,3,3,4], [3,3,3,4,4], [4,4,4,4,4]
       - m=6 (T=7): [3,3,3,3,3,4], [3,3,3,3,4,4]
       - m=4 (T=11): [3,3,3,4], [3,3,4,4], [4,4,4,4], [3,3,3,5]

All LP evaluations use `e57_exact_core.run_cg_rigorous` (`mu_cut = 1e-9` applied strictly
BEFORE forming `msum = float(mu.sum())`).

Strictly UNTRUSTED offline search script — never imported by `verify_synth_r8.py`.
"""
import argparse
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

import clarabel
import numpy as np
import scipy.sparse as sp
from scipy.optimize import minimize

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent.parent
sys.path.insert(0, str(HERE))
import common_r8 as C  # noqa: E402
import engine as E  # noqa: E402

STRICT_W_MIN = 0.05
STRICT_OV_MAX = 0.90
STRICT_COMP_MAX = 1e-12


def build_alphabet_bases(alphabet, real_only=True):
    rays = []
    for v in itertools.product(alphabet, repeat=3):
        if all(abs(c) < 1e-12 for c in v):
            continue
        u = C.unit_vec(v)
        if not any(C.same_ray(u, r, 1e-9) for r in rays):
            rays.append(u)
    M = np.array(rays, dtype=complex)
    G = np.abs(M @ M.conj().T) < 1e-9
    n = len(rays)
    bases = [
        (i, j, k)
        for i in range(n)
        for j in range(i + 1, n) if G[i, j]
        for k in range(j + 1, n) if G[i, k] and G[j, k]
    ]
    return rays, bases


def build_peres33_bases():
    s2 = math.sqrt(2.0)
    rays = []
    for v in itertools.product((0.0, 1.0, -1.0, s2, -s2), repeat=3):
        nz = sum(1 for c in v if abs(c) > 0.1)
        ns2 = sum(1 for c in v if abs(abs(c) - s2) < 1e-6)
        if nz == 1 or (nz == 2 and ns2 <= 1) or (nz == 3 and ns2 == 1):
            u = C.unit_vec(v)
            if not any(C.same_ray(u, r, 1e-9) for r in rays):
                rays.append(u)
    M = np.array(rays, dtype=complex)
    G = np.abs(M @ M.conj().T) < 1e-9
    bases = [
        (i, j, k)
        for i in range(len(rays))
        for j in range(i + 1, len(rays)) if G[i, j]
        for k in range(j + 1, len(rays)) if G[i, k] and G[j, k]
    ]
    return rays, bases


def find_high_incidence_tuple(rays, bases, m, n_cand=600, seed=19):
    """Pick a diverse, high-orthogonality / low-distinct-ray m-tuple of bases."""
    rng = np.random.default_rng(seed)
    nb = len(bases)
    R = np.array(rays, dtype=complex)
    Omat = (np.abs(R @ R.conj().T) < 1e-9).astype(int)
    best_sc = (-1, -1)
    best_t = None
    # Include deterministic greedy seed + random draws
    for it in range(n_cand):
        if it == 0:
            sel = [0]
            while len(sel) < m:
                used = {r for bi in sel for r in bases[bi]}
                cand = max(
                    (bi for bi in range(nb) if bi not in sel),
                    key=lambda bi: (sum(int(Omat[r, u]) for r in bases[bi] for u in used),
                                    -len(set(bases[bi]) - used)),
                )
                sel.append(cand)
            t = tuple(sorted(sel))
        else:
            t = tuple(sorted(int(x) for x in rng.choice(nb, size=m, replace=False)))
        used = sorted({r for bi in t for r in bases[bi]})
        sub = Omat[np.ix_(used, used)]
        # Favor many cross-orthogonality edges & moderate ray count (15..18)
        n_edges = int(sub.sum() // 2)
        sc = (n_edges, -len(used))
        if sc > best_sc:
            best_sc = sc
            best_t = t
    return [np.array([rays[r] for r in bases[bi]], dtype=complex) for bi in best_t], list(best_t)


def sample_valid_G_in_W(MC, n_samples=2, seed=42, real_only=False):
    """Find verified non-maximal feasible marginals G in W(MC) via fast active-set SOCP."""
    d, sd = (6, 3) if real_only else (9, 4)
    Pmat = [
        E.block_matrix6(E.plane_basis_r(v)) if real_only else E.block_matrix9(E.plane_basis_c(v))
        for v in MC.distinct
    ]
    DW = np.array([1, 1, 1, 2, 2, 2], float) if real_only else np.array([1, 1, 1, 2, 2, 2, 2, 2, 2], float)
    rng = np.random.default_rng(seed)
    nw = MC.nw
    ord_s = sorted(range(nw), key=lambda i: (MC.rset_masks[i].bit_count(), float(rng.random())))
    active = ord_s[:min(24, nw)]
    aset = set(active)
    st = clarabel.DefaultSettings()
    st.verbose = False; st.max_iter = 120
    st.tol_gap_abs = 1e-9; st.tol_gap_rel = 1e-9; st.tol_feas = 1e-9

    out_G = []
    dirs = []
    for _ in range(max(4, n_samples * 2)):
        M = rng.normal(size=(3, 3)) + (0.0 if real_only else 1j * rng.normal(size=(3, 3)))
        H = 0.5 * (M + M.conj().T)
        H -= (np.trace(H) / 3.0) * np.eye(3)
        H /= max(float(np.linalg.norm(H, "fro")), 1e-9)
        if real_only:
            v = np.array([H[0,0].real, H[1,1].real, H[2,2].real, H[0,1].real, H[0,2].real, H[1,2].real])
        else:
            v = np.array([H[0,0].real, H[1,1].real, H[2,2].real,
                          H[0,1].real, H[0,2].real, H[1,2].real,
                          H[0,1].imag, H[0,2].imag, H[1,2].imag])
        dirs.append(-(DW * v))

    def mat_from_v(x):
        if real_only:
            return np.array([[x[0], x[3], x[4]], [x[3], x[1], x[5]], [x[4], x[5], x[2]]], complex)
        return np.array([
            [x[0], x[3] + 1j * x[6], x[4] + 1j * x[7]],
            [x[3] - 1j * x[6], x[1], x[5] + 1j * x[8]],
            [x[4] - 1j * x[7], x[5] - 1j * x[8], x[2]],
        ], complex)

    for rnd in range(8):
        wgr = [[r for r in range(len(MC.distinct)) if (MC.rset_masks[wi] >> r) & 1] for wi in active]
        tot_p = sum(len(g) for g in wgr)
        nvar = d + sd * tot_p
        rows, cols, vals, b = [], [], [], []
        for i in range(3):
            rows.append(0); cols.append(i); vals.append(1.0)
        b.append(1.0); r = 1; po = d
        for gs in wgr:
            for gri in gs:
                Pm = Pmat[gri]; ni, nj = np.nonzero(Pm)
                for ii, jj in zip(ni, nj):
                    rows.append(r + int(ii)); cols.append(po + int(jj)); vals.append(float(Pm[ii, jj]))
                po += sd
            for i in range(d):
                rows.append(r + i); cols.append(i); vals.append(-1.0); b.append(0.0)
            r += d
        cones = [clarabel.ZeroConeT(r)]
        po = d
        for _ in range(tot_p):
            for jj in range(sd):
                rows.append(r + jj); cols.append(po + jj); vals.append(-1.0); b.append(0.0)
            po += sd; r += sd; cones.append(clarabel.SecondOrderConeT(sd))
        P = sp.csc_matrix((nvar, nvar))
        A = sp.csc_matrix((vals, (rows, cols)), shape=(r, nvar))
        bvec = np.array(b)
        added = 0
        for dv in dirs[:n_samples + 2]:
            q = np.zeros(nvar); q[:d] = dv
            sol = clarabel.DefaultSolver(P, q, A, bvec, cones, st).solve()
            ss = str(sol.status).split(".")[-1]
            if ss in ("PrimalInfeasible", "AlmostPrimalInfeasible"):
                return []
            if ss not in ("Solved", "AlmostSolved"):
                continue
            G = mat_from_v(sol.x[:d])
            G = 0.5 * (G + G.conj().T)
            ev = float(np.linalg.eigvalsh(G).real[0])
            if ev < -1e-6:
                continue
            if ev < 0:
                G = G + (-ev + 1e-9) * np.eye(3)
            G /= float(np.real(np.trace(G)))
            cn = E.FastCone(MC, G=(3.0 * G).astype(complex), tol=1e-8)
            bad = None
            for wi in ord_s:
                if wi not in aset and not cn.in_K(MC.rset_masks[wi]):
                    bad = wi; break
            if bad is not None:
                active.append(bad); aset.add(bad); added += 1
                if len(active) >= 85:
                    break
            else:
                if np.linalg.norm(3.0 * G - np.eye(3), "fro") > 1e-3:
                    if not any(np.linalg.norm(G - H, "fro") < 5e-3 for H in out_G):
                        out_G.append(G)
                        if len(out_G) >= n_samples:
                            return out_G
        if added == 0 or len(active) >= 85:
            break
    return out_G


def anneal_coplanarity(init_rows, real_only=False, sigmas=(0.35, 0.16, 0.055),
                       lam_orth=0.6, maxiter=140, w_floor=0.14, lam_ov=0.0, ov_cap=0.76,
                       lam_comp=14.0, lam_wmin=6.0):
    a_sizes = [A.shape[0] for A in init_rows]
    has_np = max(a_sizes) > 3
    cur = [A.copy() for A in init_rows]
    if real_only:
        cur = [A.real.astype(complex) for A in cur]
    x = C.pack_real_vec(cur, [])
    for sg in sigmas:
        def fg(xv):
            if real_only:
                x_r = xv.copy()
                pos = 0
                for oa in a_sizes:
                    n = oa * 3
                    x_r[pos + n:pos + 2 * n] = 0.0
                    pos += 2 * n
                val, gr = C.coplanarity_loss_and_grad(
                    x_r, a_sizes, sigma=sg, lam_comp=lam_comp,
                    lam_wmin=(lam_wmin if has_np else 0.0), w_floor=w_floor,
                    lam_orth=lam_orth, lam_ov=(lam_ov if has_np else 0.0), ov_cap=ov_cap,
                )
                pos = 0
                for oa in a_sizes:
                    n = oa * 3
                    gr[pos + n:pos + 2 * n] = 0.0
                    pos += 2 * n
                return val, gr
            return C.coplanarity_loss_and_grad(
                xv, a_sizes, sigma=sg, lam_comp=lam_comp,
                lam_wmin=(lam_wmin if has_np else 0.0), w_floor=w_floor,
                lam_orth=lam_orth, lam_ov=(lam_ov if has_np else 0.0), ov_cap=ov_cap,
            )
        res = minimize(fg, x, jac=True, method="L-BFGS-B", options={"maxiter": maxiter, "ftol": 1e-12})
        x = res.x
    pos = 0
    out = []
    for oa in a_sizes:
        n = oa * 3
        ar = x[pos:pos + n].reshape(oa, 3); pos += n
        ai = x[pos:pos + n].reshape(oa, 3); pos += n
        M = ar.astype(complex) if real_only else (ar + 1j * ai)
        out.append(C.project_isometry_rows_real(M).astype(complex) if real_only else C.project_isometry_rows(M))
    return out, float(res.fun)


def compute_coplanarity_nullspace(alice_rows, real_only=False):
    """Return orthonormal basis vectors of the coplanarity Jacobian nullspace in flag coordinates."""
    m = len(alice_rows)
    t_gens = C._SO3_GEN if real_only else [C._GM[0], C._GM[1], C._GM[3], C._GM[4], C._GM[5], C._GM[6]]
    rays = [(x, a, C.unit_vec(alice_rows[x][a])) for x in range(m) for a in range(3)]
    tris = [(i, j, k) for i in range(len(rays)) for j in range(i + 1, len(rays)) for k in range(j + 1, len(rays))
            if abs(np.linalg.det(np.vstack([rays[i][2], rays[j][2], rays[k][2]]))) < 1e-8]
    npar = m * len(t_gens)
    def ev(pv):
        Uc = []
        for x in range(m):
            sl = pv[x * len(t_gens):(x + 1) * len(t_gens)]
            G = sum(sl[t] * t_gens[t] for t in range(len(t_gens)))
            Uc.append(C.expm(G) @ alice_rows[x].real if real_only else C.expm(1j * G) @ alice_rows[x])
        out = []
        for i, j, k in tris:
            d = np.linalg.det(np.vstack([Uc[rays[i][0]][rays[i][1]], Uc[rays[j][0]][rays[j][1]], Uc[rays[k][0]][rays[k][1]]]))
            if real_only: out.append(d.real)
            else: out.extend([d.real, d.imag])
        return np.array(out, float)
    eps = 1e-6
    J = np.column_stack([(ev(np.eye(1, npar, p)[0] * eps) - ev(-np.eye(1, npar, p)[0] * eps)) / (2.0 * eps) for p in range(npar)])
    _, s, Vt = np.linalg.svd(J, full_matrices=True)
    rk = int(np.sum(s > 1e-6))
    return Vt[rk:], t_gens


def step_flag_tangent(alice_rows, tangent_vec, t_gens, real_only=False):
    out = []
    nt = len(t_gens)
    for x, A in enumerate(alice_rows):
        sl = tangent_vec[x * nt:(x + 1) * nt]
        G = sum(sl[t] * t_gens[t] for t in range(nt))
        M = (C.expm(G) @ A.real).astype(complex) if real_only else (C.expm(1j * G) @ A)
        out.append(C.project_isometry_rows_real(M).astype(complex) if real_only else C.project_isometry_rows(M))
    return out


def count_near_coplanar(rows_list, tol=1e-4):
    R = np.vstack([
        A / np.sqrt(np.maximum(np.sum(np.abs(A) ** 2, axis=1).real, 1e-30))[:, None]
        for A in rows_list
    ])
    povm = [x for x, A in enumerate(rows_list) for _ in range(A.shape[0])]
    N = R.shape[0]
    cnt = 0
    for i in range(N):
        for j in range(i + 1, N):
            if povm[j] == povm[i]:
                continue
            cj = np.cross(R[i], R[j])
            for k in range(j + 1, N):
                if povm[k] != povm[i] and povm[k] != povm[j]:
                    if abs(np.dot(cj, R[k])) < tol:
                        cnt += 1
    return cnt


def eval_config_full(tag, family, rows_list, target_T, seed, real_only=False,
                     line_tol=1e-5, lp_sec=4.5, check_nonmax=True, soft_line_tol=2e-4):
    """Evaluate a continuous Alice configuration under BOTH strict tolerance (`1e-5`) and
    optional soft incidence (`2e-4` for diagnosing near-misses, flagged clearly as soft!)."""
    comp_err = C.povm_completeness_err(rows_list)
    w_min, ov_max = C.povm_strict_stats(rows_list)
    strict_valid = bool(w_min >= STRICT_W_MIN and ov_max <= STRICT_OV_MAX and comp_err <= STRICT_COMP_MAX)
    n_cop_strict = count_near_coplanar(rows_list, tol=1e-5)
    n_cop_soft = count_near_coplanar(rows_list, tol=1e-3)
    m = len(rows_list)
    a_sizes = [A.shape[0] for A in rows_list]

    # Strict-tolerance evaluation at G = I_3/3
    lp_i = C.eval_lp_general_povm(rows_list, ray_tol=1e-6, line_tol=line_tol,
                                  max_iter=65, time_cap=lp_sec, max_exact=6500)
    # Also evaluate up to 2 verified non-maximal G in W(MC) if feasible & manageable
    nm_lps = []
    if check_nonmax and lp_i["n_min_rsets"] <= 2500:
        MC, _, _, _ = C.build_mc_from_povm_rows(rows_list, ray_tol=1e-6, line_tol=line_tol, max_exact=6500)
        gs = sample_valid_G_in_W(MC, n_samples=2, seed=seed + 77, real_only=real_only)
        for gi, G in enumerate(gs):
            r_nm = C.eval_lp_general_povm(rows_list, G=G, ray_tol=1e-6, line_tol=line_tol,
                                          max_iter=55, time_cap=max(2.5, lp_sec * 0.6), max_exact=6500)
            nm_lps.append({
                "dist_3G_I": round(float(np.linalg.norm(3.0 * G - np.eye(3), "fro")), 5),
                "min_eig_G": round(float(np.linalg.eigvalsh(G).real[0]), 5),
                "in_W": r_nm["in_W"],
                "lp_val": round(r_nm["lp_val"], 5) if r_nm["lp_val"] is not None else None,
                "farley_lb": round(r_nm["farley_lb"], 5) if r_nm["farley_lb"] is not None else None,
            })

    best_lp_strict = lp_i["lp_val"]
    best_lb_strict = lp_i["farley_lb"]
    for x in nm_lps:
        if x["lp_val"] is not None and (best_lp_strict is None or x["lp_val"] < best_lp_strict):
            best_lp_strict = x["lp_val"]
        if x["farley_lb"] is not None and (best_lb_strict is None or x["farley_lb"] < best_lb_strict):
            best_lb_strict = x["farley_lb"]

    # Check if strict LP is alarmingly close to target_T
    alarm = bool(strict_valid and best_lp_strict is not None and best_lp_strict <= target_T + 0.15)
    # Soft incidence diagnostic only if many near-coplanar triples emerged
    soft_lp = None
    if n_cop_soft > n_cop_strict + 2 and lp_i["n_min_rsets"] <= 2500:
        rs = C.eval_lp_general_povm(rows_list, ray_tol=1e-4, line_tol=soft_line_tol,
                                    max_iter=45, time_cap=2.5, max_exact=6500)
        soft_lp = round(rs["lp_val"], 5) if rs["lp_val"] is not None else None

    return {
        "tag": tag,
        "family": family,
        "m": m,
        "alice_outcomes": a_sizes,
        "target_T": target_T,
        "real_only": real_only,
        "seed": seed,
        "strict_valid": strict_valid,
        "w_min": round(w_min, 6),
        "ov_max": round(ov_max, 6),
        "comp_err": float(f"{comp_err:.3e}"),
        "n_rays": lp_i["n_rays"],
        "n_lines_strict": lp_i["n_lines"],
        "max_line_deg": max(lp_i["inc_hist"].keys()) if lp_i["inc_hist"] else 0,
        "n_cop_1e5": n_cop_strict,
        "n_cop_1e3": n_cop_soft,
        "n_min_rsets": lp_i["n_min_rsets"],
        "comp": lp_i["comp"],
        "at_I3_in_W": lp_i["in_W"],
        "at_I3_lp": round(lp_i["lp_val"], 5) if lp_i["lp_val"] is not None else None,
        "at_I3_lb": round(lp_i["farley_lb"], 5) if lp_i["farley_lb"] is not None else None,
        "nonmax_probes": nm_lps,
        "best_lp_strict": round(best_lp_strict, 5) if best_lp_strict is not None else None,
        "best_lb_strict": round(best_lb_strict, 5) if best_lb_strict is not None else None,
        "soft_line_tol_lp": soft_lp,
        "alarm": alarm,
    }


def _work_proj(task):
    tag, family, seed_rows, rad, real_only, do_anneal, target_T, seed, lp_sec = task
    t0 = time.time()
    rng = np.random.default_rng(seed)
    if seed_rows is None:
        m = int(family.split("_m")[1][0])
        rows = []
        for _ in range(m):
            M = rng.normal(size=(3, 3)) + (0.0 if real_only else 1j * rng.normal(size=(3, 3)))
            rows.append(C.project_isometry_rows_real(M).astype(complex) if real_only else C.project_isometry_rows(M))
    else:
        rows = []
        for x, A in enumerate(seed_rows):
            if rad > 0.0 and x > 0:
                xi = rng.normal(size=(3 if real_only else 8))
                xi = rad * xi / max(float(np.linalg.norm(xi)), 1e-12)
                U = C.unitary_step(np.eye(3), xi, real_only=real_only)
                rows.append(C.project_isometry_rows_real(A @ U.T).astype(complex) if real_only else C.project_isometry_rows(A @ U.T))
            else:
                rows.append(A.copy())
    cop_loss = None
    if do_anneal:
        rows, cop_loss = anneal_coplanarity(
            rows, real_only=real_only, sigmas=(0.35, 0.16, 0.06), lam_orth=0.5, maxiter=110,
        )
    rec = eval_config_full(tag, family, rows, target_T, seed, real_only=real_only,
                           line_tol=1e-6, lp_sec=lp_sec, check_nonmax=True)
    rec["init_rad"] = rad
    rec["annealed"] = do_anneal
    rec["cop_loss"] = round(cop_loss, 4) if cop_loss is not None else None
    rec["sec"] = round(time.time() - t0, 2)
    if rec["alarm"]:
        # Serialize candidate vectors immediately for exact escalation!
        rec["candidate_alice_re"] = [A.real.tolist() for A in rows]
        rec["candidate_alice_im"] = [A.imag.tolist() for A in rows]
    return rec


def make_povm_split_seed(base_rows, target_sizes, rng, real_only=False, rad=0.18):
    """Build a strict-valid rank-1 POVM starting point by splitting rays of base_rows
    or starting from Haar isometries."""
    out = []
    for x, oa in enumerate(target_sizes):
        if base_rows is not None and x < len(base_rows) and oa == 3:
            A = base_rows[x].copy()
            if rad > 0 and x > 0:
                xi = rng.normal(size=(3 if real_only else 8))
                xi = rad * xi / max(float(np.linalg.norm(xi)), 1e-12)
                A = A @ C.unitary_step(np.eye(3), xi, real_only=real_only).T
            out.append(C.project_isometry_rows_real(A).astype(complex) if real_only else C.project_isometry_rows(A))
        elif base_rows is not None and x < len(base_rows) and oa == 4:
            # Replace (r0, r1, r2) with e_2 + trine inside span(r0, r1) (w_min=2/3, ov_max=0.5 — STRICT!)
            r0, r1, r2 = base_rows[x]
            th = rng.uniform(0, 2 * math.pi)
            tr = [
                r2,
                math.sqrt(2.0 / 3.0) * (math.cos(th) * r0 + math.sin(th) * r1),
                math.sqrt(2.0 / 3.0) * (math.cos(th + 2 * math.pi / 3) * r0 + math.sin(th + 2 * math.pi / 3) * r1),
                math.sqrt(2.0 / 3.0) * (math.cos(th + 4 * math.pi / 3) * r0 + math.sin(th + 4 * math.pi / 3) * r1),
            ]
            A = np.array(tr, complex)
            if not real_only:
                ph = np.diag(np.exp(1j * rng.normal(scale=rad, size=3)))
                A = A @ ph
            out.append(C.project_isometry_rows_real(A).astype(complex) if real_only else C.project_isometry_rows(A))
        else:
            M = rng.normal(size=(oa, 3)) + (0.0 if real_only else 1j * rng.normal(size=(oa, 3)))
            out.append(C.project_isometry_rows_real(M).astype(complex) if real_only else C.project_isometry_rows(M))
    return out


def _work_povm(task):
    tag, profile, base_rows, seed_kind, real_only, target_T, seed, lp_sec = task
    t0 = time.time()
    rng = np.random.default_rng(seed)
    # Use a well-separated starting point for Haar starts too
    init = make_povm_split_seed(base_rows, profile, rng, real_only=real_only,
                                rad=(0.18 if seed_kind != "trine_exact" else 0.0))
    # Scale w_min, overlap, and completeness penalties with O(N^2) triple count so L-BFGS-B
    # cannot cheat `det(r_i, r_j, r_k)` by driving a POVM ray weight ||r_a||^2 -> 0!
    n_tot = sum(profile)
    scale = max(1.0, (n_tot * n_tot) / 100.0)
    if seed_kind in ("haar_anneal", "deform_anneal"):
        rows, cop_loss = anneal_coplanarity(
            init, real_only=real_only, sigmas=(0.35, 0.16, 0.06),
            lam_orth=0.4, maxiter=110, w_floor=0.35,
            lam_ov=1500.0 * scale, ov_cap=0.75, lam_comp=600.0 * scale, lam_wmin=4500.0 * scale,
        )
    elif seed_kind == "trine_spread":
        rows, cop_loss = anneal_coplanarity(
            init, real_only=real_only, sigmas=(0.24, 0.09),
            lam_orth=0.3, maxiter=90, w_floor=0.40,
            lam_ov=2500.0 * scale, ov_cap=0.70, lam_comp=800.0 * scale, lam_wmin=6000.0 * scale,
        )
    else:
        rows, cop_loss = init, None
    rec = eval_config_full(tag, f"povm_{''.join(map(str, profile))}", rows, target_T, seed,
                           real_only=real_only, line_tol=1e-6, lp_sec=lp_sec, check_nonmax=True)
    rec["seed_kind"] = seed_kind
    rec["cop_loss"] = round(cop_loss, 4) if cop_loss is not None else None
    rec["sec"] = round(time.time() - t0, 2)
    if rec["alarm"]:
        rec["candidate_alice_re"] = [A.real.tolist() for A in rows]
        rec["candidate_alice_im"] = [A.imag.tolist() for A in rows]
    return rec


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--procs", type=int, default=6)
    ap.add_argument("--povm-only", action="store_true")
    args = ap.parse_args()
    assert 1 <= args.procs <= 6
    (HERE / "results").mkdir(parents=True, exist_ok=True)

    # Build reference seeds
    ac, _ = C.build_cabello_5x9()
    af, _ = C.build_fourier_7x7()
    ar, _ = C.build_real_5x11()
    at, _ = C.build_titov_4x12()
    p33_r, p33_b = build_peres33_bases()
    p33_m5, p33_m5_idx = find_high_incidence_tuple(p33_r, p33_b, 5, n_cand=800, seed=11)
    p33_m6, p33_m6_idx = find_high_incidence_tuple(p33_r, p33_b, 6, n_cand=800, seed=12)
    s2 = math.sqrt(2.0)
    s2e_r, s2e_b = build_alphabet_bases([0.0, 1.0, -1.0, s2, -s2, 2.0, -2.0])
    s2e_m6, s2e_m6_idx = find_high_incidence_tuple(s2e_r, s2e_b, 6, n_cand=1000, seed=13)

    # ---- Part 1: Projective Alice continuous synthesis ----
    t0 = time.time()
    proj_tasks = []
    # Deformed Cabello 5 (m=5 -> T=8): direct small deformations + annealed + exact 4D nullspace directions!
    for k, rad in enumerate((0.02, 0.08, 0.18, 0.30)):
        proj_tasks.append((f"cab5_def_r{rad}", "deform_cabello5_m5", ac, rad, False, False, 8, 100 + k, 3.5))
        proj_tasks.append((f"cab5_ann_r{rad}", "deform_cabello5_m5", ac, rad, False, True, 8, 120 + k, 3.5))
    cab_ns, cab_tg = compute_coplanarity_nullspace(ac, real_only=False)
    rng_ns = np.random.default_rng(1816)
    for k in range(6):
        cvec = rng_ns.normal(size=cab_ns.shape[0])
        cvec = (0.12 + 0.08 * k) * cvec / max(float(np.linalg.norm(cvec)), 1e-12)
        ac_ns = step_flag_tangent(ac, cvec @ cab_ns, cab_tg, real_only=False)
        proj_tasks.append((f"cab5_null_ann_{k}", "nullspace_cab5_m5", ac_ns, 0.0, False, True, 8, 140 + k, 3.5))
    # Complex-phase-deformed Real 5x11 (m=5 -> T=8) + exact 3D real / 4D complex nullspace moves!
    for k, rad in enumerate((0.05, 0.15, 0.30, 0.45)):
        proj_tasks.append((f"real5_cdef_r{rad}", "deform_real5_m5", ar, rad, False, True, 8, 200 + k, 3.5))
    r5_ns_r, r5_tg_r = compute_coplanarity_nullspace(ar, real_only=True)
    r5_ns_c, r5_tg_c = compute_coplanarity_nullspace(ar, real_only=False)
    for k in range(4):
        cvec = rng_ns.normal(size=r5_ns_r.shape[0])
        cvec = (0.15 + 0.10 * k) * cvec / max(float(np.linalg.norm(cvec)), 1e-12)
        ar_ns = step_flag_tangent(ar, cvec @ r5_ns_r, r5_tg_r, real_only=True)
        proj_tasks.append((f"real5_nullR_{k}", "nullspace_real5_m5", ar_ns, 0.0, True, True, 8, 220 + k, 3.5))
    for k in range(4):
        cvec = rng_ns.normal(size=r5_ns_c.shape[0])
        cvec = (0.15 + 0.10 * k) * cvec / max(float(np.linalg.norm(cvec)), 1e-12)
        ar_ns = step_flag_tangent(ar, cvec @ r5_ns_c, r5_tg_c, real_only=False)
        proj_tasks.append((f"real5_nullC_{k}", "nullspace_real5_m5", ar_ns, 0.0, False, True, 8, 230 + k, 3.5))
    # Deformed Peres-33 m=5 (T=8) and m=6 (T=7) (both real & complex!)
    proj_tasks.append(("peres33_m5_exact", "deform_peres33_m5", p33_m5, 0.0, True, False, 8, 300, 3.5))
    for k, (ro, rad) in enumerate(((True, 0.12), (False, 0.12), (False, 0.25), (True, 0.28))):
        proj_tasks.append((f"peres33_m5_{'R' if ro else 'C'}_{k}", "deform_peres33_m5", p33_m5, rad, ro, True, 8, 301 + k, 3.5))
    proj_tasks.append(("peres33_m6_exact", "deform_peres33_m6", p33_m6, 0.0, True, False, 7, 310, 4.0))
    for k, (ro, rad) in enumerate(((True, 0.12), (False, 0.12), (False, 0.25), (True, 0.28))):
        proj_tasks.append((f"peres33_m6_{'R' if ro else 'C'}_{k}", "deform_peres33_m6", p33_m6, rad, ro, True, 7, 311 + k, 4.0))
    # Deformed sqrt2_real_ext m=6 (T=7)
    proj_tasks.append(("s2ext_m6_exact", "deform_s2ext_m6", s2e_m6, 0.0, True, False, 7, 350, 4.0))
    for k, (ro, rad) in enumerate(((True, 0.10), (False, 0.10), (False, 0.22), (False, 0.35))):
        proj_tasks.append((f"s2ext_m6_{'R' if ro else 'C'}_{k}", "deform_s2ext_m6", s2e_m6, rad, ro, True, 7, 351 + k, 4.0))
    # All 7 Fourier-7 drop-1 subsets (m=6 -> T=7): exact + deformed annealed
    for drop_i in range(7):
        sub6 = [af[j] for j in range(7) if j != drop_i]
        proj_tasks.append((f"f7_drop{drop_i}_exact", "f7_drop1_m6", sub6, 0.0, False, False, 7, 400 + drop_i, 4.0))
        proj_tasks.append((f"f7_drop{drop_i}_ann", "f7_drop1_m6", sub6, 0.14, False, True, 7, 420 + drop_i, 4.0))
    # Deformed Fourier-7 (m=7 -> T=6) + irrational F7(delta) drop-1 (m=6 -> T=7)
    for k, rad in enumerate((0.02, 0.06, 0.14, 0.25, 0.35)):
        proj_tasks.append((f"f7_ann_r{rad}", "deform_f7_m7", af, rad, False, True, 6, 500 + k, 4.0))
    w3 = np.exp(2j * math.pi / 3.0)
    F3 = np.array([[1, 1, 1], [1, w3, w3 ** 2], [1, w3 ** 2, w3]], dtype=complex) / math.sqrt(3.0)
    for k, dlt in enumerate((0.3712, math.pi / 4.0, 0.8923, math.pi / 6.0)):
        zd = np.exp(1j * dlt)
        Ad = [np.eye(3, dtype=complex)] + [(np.diag([1, 1, w3 ** j]) @ F3).T.copy() for j in range(3)] + [(np.diag([1, 1, zd * (w3 ** j)]) @ F3).T.copy() for j in range(3)]
        proj_tasks.append((f"f7d_drop6_d{k}", "f7_delta_drop1_m6", Ad[:6], 0.08, False, True, 7, 520 + k, 4.0))
    # Fresh Haar-random complex & real starts with coplanarity annealing (m=5, 6, 7)
    for k in range(16):
        ro = (k < 6)
        proj_tasks.append((f"haar_m5_{'R' if ro else 'C'}_{k}", "haar_m5", None, 0.0, ro, True, 8, 600 + k, 3.0))
    for k in range(14):
        ro = (k < 5)
        proj_tasks.append((f"haar_m6_{'R' if ro else 'C'}_{k}", "haar_m6", None, 0.0, ro, True, 7, 700 + k, 3.5))
    for k in range(8):
        ro = (k < 3)
        proj_tasks.append((f"haar_m7_{'R' if ro else 'C'}_{k}", "haar_m7", None, 0.0, ro, True, 6, 800 + k, 4.0))

    if not args.povm_only:
        print(f"=== Engine A (Projective): running {len(proj_tasks)} tasks on {args.procs} procs ===", flush=True)
        with Pool(args.procs) as pool:
            proj_res = list(pool.map(_work_proj, proj_tasks))

        proj_alarms = [r for r in proj_res if r["alarm"]]
        by_fam = {}
        for r in proj_res:
            f = r["family"]
            st = by_fam.setdefault(f, {"n": 0, "in_W_I3": 0, "min_lp": None, "max_line_deg": 0, "alarms": 0, "target_T": r["target_T"]})
            st["n"] += 1
            if r["at_I3_in_W"]: st["in_W_I3"] += 1
            if r["best_lp_strict"] is not None and (st["min_lp"] is None or r["best_lp_strict"] < st["min_lp"]):
                st["min_lp"] = r["best_lp_strict"]
            st["max_line_deg"] = max(st["max_line_deg"], r["max_line_deg"])
            if r["alarm"]: st["alarms"] += 1
        for f, st in sorted(by_fam.items()):
            print(f"  [PROJ {f:20s}] n={st['n']:2d} T={st['target_T']} inW={st['in_W_I3']:2d} min_LP={st['min_lp']} max_deg={st['max_line_deg']} alarms={st['alarms']}", flush=True)

        proj_out = {
            "round": 8,
            "track": "synth_cont_engine_a_proj",
            "mu_cut": C.MU_CUT_DEFAULT,
            "strict_thresholds": {"w_min": STRICT_W_MIN, "ov_max": STRICT_OV_MAX, "comp_err_max": STRICT_COMP_MAX},
            "seed_library_indices": {"peres33_m5": p33_m5_idx, "peres33_m6": p33_m6_idx, "sqrt2_real_ext_m6": s2e_m6_idx},
            "n_runs": len(proj_res),
            "n_strict_valid": sum(1 for r in proj_res if r["strict_valid"]),
            "n_soft_only": sum(1 for r in proj_res if not r["strict_valid"]),
            "n_alarms": len(proj_alarms),
            "summary_by_family": by_fam,
            "runs": proj_res,
            "total_sec": round(time.time() - t0, 2),
        }
        (HERE / "results" / "engine_a_proj_r8.json").write_text(json.dumps(proj_out, indent=2) + "\n", encoding="utf-8")
        print(f"SAVED engine_a_proj_r8.json: {len(proj_res)} runs, alarms={len(proj_alarms)} ({proj_out['total_sec']}s)", flush=True)

    # ---- Part 2: Non-projective rank-1 Alice POVMs ----
    t1 = time.time()
    povm_specs = [
        # m=4 (target T=11): seeded from Titov Hesse-4 MUBs + Haar complex/real
        ([3, 3, 3, 4], at, 11, 3.5),
        ([3, 3, 4, 4], at, 11, 3.5),
        ([4, 4, 4, 4], at, 11, 3.5),
        ([3, 3, 3, 5], at, 11, 3.5),
        # m=5 (target T=8): seeded from Cabello-5 + Haar complex/real
        ([3, 3, 3, 3, 4], ac, 8, 4.0),
        ([3, 3, 3, 4, 4], ac, 8, 4.0),
        ([4, 4, 4, 4, 4], ac, 8, 4.0),
        # m=6 (target T=7): seeded from F7 drop-6 (6 bases) + Haar complex/real
        ([3, 3, 3, 3, 3, 4], af[:6], 7, 4.5),
        ([3, 3, 3, 3, 4, 4], af[:6], 7, 4.5),
    ]
    povm_tasks = []
    sid = 1000
    for prof, base_r, tT, lps in povm_specs:
        pname = "".join(map(str, prof))
        # 1 exact trine-split, 2 trine-spread, 2 deformed+annealed complex, 3 Haar+annealed complex, 1 Haar+annealed real
        povm_tasks.append((f"p{pname}_trine", prof, base_r, "trine_exact", False, tT, sid, lps)); sid += 1
        for k in range(2):
            povm_tasks.append((f"p{pname}_tspread{k}", prof, base_r, "trine_spread", False, tT, sid, lps)); sid += 1
        for k in range(2):
            povm_tasks.append((f"p{pname}_defC{k}", prof, base_r, "deform_anneal", False, tT, sid, lps)); sid += 1
        for k in range(3):
            povm_tasks.append((f"p{pname}_haarC{k}", prof, None, "haar_anneal", False, tT, sid, lps)); sid += 1
        povm_tasks.append((f"p{pname}_haarR0", prof, None, "haar_anneal", True, tT, sid, lps)); sid += 1

    print(f"=== Engine A (Non-Projective POVMs): running {len(povm_tasks)} tasks on {args.procs} procs ===", flush=True)
    with Pool(args.procs) as pool:
        povm_res = list(pool.map(_work_povm, povm_tasks))

    povm_alarms = [r for r in povm_res if r["alarm"]]
    p_fam = {}
    for r in povm_res:
        f = r["family"]
        st = p_fam.setdefault(f, {"n": 0, "strict_valid": 0, "soft_only": 0, "in_W_I3": 0,
                                  "min_lp_strict": None, "min_w_min": 1.0, "max_ov_max": 0.0,
                                  "alarms": 0, "target_T": r["target_T"]})
        st["n"] += 1
        if r["strict_valid"]:
            st["strict_valid"] += 1
            if r["best_lp_strict"] is not None and (st["min_lp_strict"] is None or r["best_lp_strict"] < st["min_lp_strict"]):
                st["min_lp_strict"] = r["best_lp_strict"]
        else:
            st["soft_only"] += 1
        if r["at_I3_in_W"]: st["in_W_I3"] += 1
        st["min_w_min"] = min(st["min_w_min"], r["w_min"])
        st["max_ov_max"] = max(st["max_ov_max"], r["ov_max"])
        if r["alarm"]: st["alarms"] += 1
    for f, st in sorted(p_fam.items()):
        print(f"  [POVM {f:14s}] n={st['n']} strict={st['strict_valid']} soft={st['soft_only']} T={st['target_T']} "
              f"inW={st['in_W_I3']} min_LP={st['min_lp_strict']} alarms={st['alarms']}", flush=True)

    povm_out = {
        "round": 8,
        "track": "synth_cont_engine_a_povm",
        "mu_cut": C.MU_CUT_DEFAULT,
        "strict_thresholds": {"w_min": STRICT_W_MIN, "ov_max": STRICT_OV_MAX, "comp_err_max": STRICT_COMP_MAX},
        "n_runs": len(povm_res),
        "n_strict_valid": sum(1 for r in povm_res if r["strict_valid"]),
        "n_soft_only": sum(1 for r in povm_res if not r["strict_valid"]),
        "n_alarms": len(povm_alarms),
        "summary_by_profile": p_fam,
        "runs": povm_res,
        "total_sec": round(time.time() - t1, 2),
    }
    (HERE / "results" / "engine_a_povm_r8.json").write_text(json.dumps(povm_out, indent=2) + "\n", encoding="utf-8")
    print(f"SAVED engine_a_povm_r8.json: {len(povm_res)} runs, strict={povm_out['n_strict_valid']}, "
          f"soft={povm_out['n_soft_only']}, alarms={len(povm_alarms)} ({povm_out['total_sec']}s)", flush=True)


if __name__ == "__main__":
    main()
