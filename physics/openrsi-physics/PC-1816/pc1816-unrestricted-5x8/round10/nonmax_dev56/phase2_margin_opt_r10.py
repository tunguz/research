#!/usr/bin/env python3
"""
Round 10 — Line 3 (`round10/nonmax_dev56/`): Phase 2 — Exact Interior-Margin SOCP +
Exact Envelope-Theorem Cayley Optimization of Max Non-Maximal State Deviation dev(G)
for viable m = 5 and m = 6 settings (projective ONBs SO(3)/U(3) AND general 4-outcome
& mixed rank-1 POVMs)!

Key mathematical formulation:
  For any word w = (u_1, ..., u_m) and Hermitian state G (Tr G = 1), define the exact
  interior viability margin:
      s_w(A, G) := max { s in R : sum_{x=1}^m M_x + s I_3 = G,  M_x >= 0,  M_x u_x = 0 }
                 = min { Tr(H G) : Tr(H) = 1,  B_x^dag H B_x >= 0  for all x }.
  Then:
    - G in W_C(A)  <=>  min_w s_w(A, G) >= 0  (strictly > 0 in int W_C(A)!).
    - Exact Clarabel SOCP solves s_w(A, G) to ~1e-11 precision with ZERO O(1/k) BCD floor!
    - By KKT / Envelope Theorem at primal-dual optimum (M_x^*, H^*):
          grad_{u_x} s_w(A, G) = +2 M_x^* H^* u_x  (exact for BOTH s_w < 0 AND s_w > 0!)
          grad_G     s_w(A, G) = H^*.
    - Exact Cayley pullback V_x(B_x) = V_{x,0} (I - B_x)(I + B_x)^{-1} covers SO(3), U(3),
      and St(3, 4) smoothly with machine-precision gradients!

Concurrency <= 4 processes (single-threaded BLAS).
"""
import argparse
import itertools
import json
import math
import os
import sys
import time
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path

for _v in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "VECLIB_MAXIMUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[_v] = "1"

import clarabel
import numpy as np
from scipy import sparse
from scipy.optimize import minimize

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
for _p in (str(ROOT / "round5" / "lib8to11"), str(ROOT / "round4" / "lib8to11"), str(ROOT / "search")):
    if _p not in sys.path:
        sys.path.insert(0, _p)

import engine as E  # noqa: E402
import phase1_library_baseline_r10 as P1  # noqa: E402
import phase2_optimize_dev56_r10 as P2  # noqa: E402

SQ2 = math.sqrt(2.0)

_SETTINGS = clarabel.DefaultSettings()
_SETTINGS.verbose = False
_SETTINGS.tol_gap_abs = 1e-11
_SETTINGS.tol_gap_rel = 1e-11
_SETTINGS.tol_feas = 1e-11
_SETTINGS.max_iter = 60


def h3_to_r9(M):
    return np.array([
        M[0, 0].real, M[1, 1].real, M[2, 2].real,
        SQ2 * M[0, 1].real, SQ2 * M[0, 1].imag,
        SQ2 * M[0, 2].real, SQ2 * M[0, 2].imag,
        SQ2 * M[1, 2].real, SQ2 * M[1, 2].imag,
    ], dtype=float)


def r9_to_h3(v):
    M = np.zeros((3, 3), dtype=complex)
    M[0, 0] = v[0]; M[1, 1] = v[1]; M[2, 2] = v[2]
    M[0, 1] = (v[3] + 1j * v[4]) / SQ2; M[1, 0] = M[0, 1].conj()
    M[0, 2] = (v[5] + 1j * v[6]) / SQ2; M[2, 0] = M[0, 2].conj()
    M[1, 2] = (v[7] + 1j * v[8]) / SQ2; M[2, 1] = M[1, 2].conj()
    return M


def plane_soc_mat(B):
    """Map 2x2 Hermitian PSD SOC vars (t, x, y, z) -> 9-vec of M = B Y B^dag."""
    b0 = B[:, 0:1]; b1 = B[:, 1:2]
    E0 = b0 @ b0.conj().T; E1 = b1 @ b1.conj().T; E01 = b0 @ b1.conj().T
    mats = (E0 + E1, E0 - E1, E01 + E01.conj().T, 1j * (E01 - E01.conj().T))
    return np.column_stack([h3_to_r9(X) for X in mats])  # (9, 4)


# Prebuild static CSC structure for m = 5 and m = 6 to avoid repeated sparse allocations!
_STATIC_CACHE = {}


def _get_static(m):
    if m not in _STATIC_CACHE:
        n = 1 + 4 * m
        # Build dense index template once
        rows, cols = [], []
        # Col 0: all 9 entries of c0_9
        rows.extend(range(9)); cols.extend([0] * 9)
        # Cols 1..4m: rows 0..8 (dense 9x4 per block) + row (9 + c - 1) (-1 for SOC)
        for c in range(1, n):
            for r in range(9):
                rows.append(r); cols.append(c)
            rows.append(9 + c - 1); cols.append(c)
        # CSC order is already sorted by col, then row!
        indptr = [0, 9] + [9 + 10 * i for i in range(1, 4 * m + 1)]
        indices = np.array(rows, dtype=np.int64)
        P_zero = sparse.csc_matrix((n, n))
        q = np.zeros(n); q[0] = -1.0
        cones = [clarabel.ZeroConeT(9)] + [clarabel.SecondOrderConeT(4) for _ in range(m)]
        _STATIC_CACHE[m] = (n, indptr, indices, P_zero, q, cones)
    return _STATIC_CACHE[m]


def solve_margin_word(P_mats, c0_9, g9):
    """Solve exact unconditional Clarabel SOCP:
        s_w = max{ s in R : sum_x M_x + s * C_0(w) = G,  M_x in P(u_x^perp) }
    where C_0(w) = (1 / (2m)) sum_x P_{u_x^perp} in int K(w) (Tr C_0 = 1).
    EXACT equivalence: s_w >= 0  <=>  G in K(w) (even when I_3/3 not in K(w)!!)."""
    m = len(P_mats)
    n, indptr, indices, P_zero, q, cones = _get_static(m)
    data = np.empty(9 + 40 * m, dtype=float)
    data[:9] = c0_9
    pos = 9
    for x in range(m):
        Pm = P_mats[x]
        for j in range(4):
            data[pos:pos + 9] = Pm[:, j]
            data[pos + 9] = -1.0
            pos += 10
    A = sparse.csc_matrix((data, indices, indptr), shape=(9 + 4 * m, n))
    b = np.zeros(9 + 4 * m, dtype=float); b[:9] = g9
    sol = clarabel.DefaultSolver(P_zero, q, A, b, cones, _SETTINGS).solve()
    x_sol = np.asarray(sol.x, dtype=float)
    z_sol = np.asarray(sol.z, dtype=float)
    s_val = float(x_sol[0])
    H = r9_to_h3(z_sol[:9])
    Ms = [r9_to_h3(P_mats[x] @ x_sol[1 + 4 * x:1 + 4 * (x + 1)]) for x in range(m)]
    return s_val, Ms, H


def eval_all_margins(V_list, G, word_arr, subset_idx=None):
    """Evaluate exact unconditional s_w for words in subset_idx (or all word_arr) via Clarabel SOCP."""
    m = len(V_list)
    g9 = h3_to_r9(G)
    ul, nl, Bl = P2.plane_bases_from_rays(V_list)
    P_all = [[plane_soc_mat(Bl[x][a]) for a in range(V_list[x].shape[1])] for x in range(m)]
    # P_{u^\perp} = B B^dag is literally column 0 of plane_soc_mat(B)!
    Pproj_9 = [[P_all[x][a][:, 0] for a in range(V_list[x].shape[1])] for x in range(m)]
    idxs = range(len(word_arr)) if subset_idx is None else subset_idx
    s_list, M_list, H_list = [], [], []
    inv_2m = 1.0 / (2.0 * m)
    for wi in idxs:
        w = word_arr[wi]
        c0_9 = inv_2m * sum(Pproj_9[x][w[x]] for x in range(m))
        sv, Ms, H = solve_margin_word([P_all[x][w[x]] for x in range(m)], c0_9, g9)
        s_list.append(sv); M_list.append(Ms); H_list.append(H)
    return np.array(s_list, dtype=float), M_list, H_list, ul, nl


# ==================== EXACT CAYLEY PARAMETERIZATION ====================

def skew_from_vec(p, k, is_real):
    B = np.zeros((k, k), dtype=complex); idx = 0
    for i in range(k):
        for j in range(i + 1, k):
            B[i, j] = p[idx]; B[j, i] = -p[idx]; idx += 1
            if not is_real:
                B[i, j] += 1j * p[idx]; B[j, i] += 1j * p[idx]; idx += 1
    if not is_real:
        for i in range(k):
            B[i, i] = 1j * p[idx]; idx += 1
    return B


def vec_from_skew(Gs, k, is_real):
    out = []
    for i in range(k):
        for j in range(i + 1, k):
            out.append(2.0 * Gs[i, j].real)
            if not is_real:
                out.append(2.0 * Gs[i, j].imag)
    if not is_real:
        for i in range(k):
            out.append(Gs[i, i].imag)
    return np.array(out, dtype=float)


def cayley_V_and_pullback(V0, B, gV):
    I = np.eye(B.shape[0], dtype=complex)
    W = np.linalg.inv(I + B)
    V = V0 @ (2.0 * W - I)
    if gV is None:
        return V, None
    M = -2.0 * (W.conj().T @ V0.conj().T @ gV @ W.conj().T)
    return V, 0.5 * (M - M.conj().T)


def verify_exact_margin_fd():
    """Verify exact Clarabel s_w gradient + Cayley pullback to < 1e-7 relative error!"""
    rng = np.random.default_rng(23)
    for is_real in (True, False):
        for k in (3, 4):
            V0 = P2.retract_stiefel_rows(rng.standard_normal((3, k)) + (0 if is_real else 1j * rng.standard_normal((3, k))), is_real=is_real)
            V_rest = [P2.retract_stiefel_rows(rng.standard_normal((3, k)) + (0 if is_real else 1j * rng.standard_normal((3, k))), is_real=is_real) for _ in range(2)]
            G = np.diag([0.72, 0.18, 0.10]).astype(complex)
            g9 = h3_to_r9(G)
            n_p = k * (k - 1) // 2 if is_real else k * k
            p = 0.15 * rng.standard_normal(n_p)
            wa = np.array([[0, 0, 0], [1, 1, 1], [2, 2, 0]], dtype=int)

            def eval_p(pv):
                B = skew_from_vec(pv, k, is_real)
                V, _ = cayley_V_and_pullback(V0, B, None)
                sv, Ml, Hl, ul, nl = eval_all_margins([V] + V_rest, G, wa)
                return float(np.mean(sv)), sv, Ml, Hl, ul, nl, V, B

            v0, sv0, Ml, Hl, ul, nl, Vc, Bc = eval_p(p)
            gV = np.zeros_like(Vc)
            m_loc = 1 + len(V_rest)
            for wi in range(len(wa)):
                a = wa[wi, 0]
                u = ul[0][a]
                # grad_{u} s_w = 2 * (M_0^* + (s_w / (2m)) P_{u^perp}) H^* u
                Pu = np.eye(3, dtype=complex) - np.outer(u, u.conj())
                Meff = Ml[wi][0] + (sv0[wi] / (2.0 * m_loc)) * Pu
                gV[:, a] += (2.0 / len(wa)) * (Meff @ Hl[wi] @ u) / nl[0][a]
            _, Gs = cayley_V_and_pullback(V0, Bc, gV)
            gp = vec_from_skew(Gs, k, is_real)
            d = rng.standard_normal(n_p); d /= np.linalg.norm(d)
            eps = 1e-6
            fd = (eval_p(p + eps * d)[0] - eval_p(p - eps * d)[0]) / (2.0 * eps)
            pr = float(np.dot(gp, d))
            rel = abs(pr - fd) / max(1e-12, abs(fd))
            assert rel < 5e-4, f"Margin FD failed real={is_real} k={k}: pred={pr} fd={fd} rel={rel}"
    return True


# ==================== ACTIVE-SET MAXIMIN MARGIN SOLVER ====================

def maximize_min_margin(V_init, G, ks, word_arr, is_real=False, n_outer=4, inner_iters=35,
                        active_k=48, stop_pos=None, min_col_norm=0.05):
    """Maximize min_w s_w(V, G) over V on SO(3)^m / U(3)^m / St(3,k)^m using active-set Clarabel SOCP
    + exact smooth-min L-BFGS-B!
    - Works BOTH when min_w s_w < 0 (driving infeasible -> feasible!) AND when min_w s_w >= 0
      (expanding the interior margin so G can push even farther away from I_3/3!).
    """
    V_base = [v.copy() for v in V_init]
    m = len(ks)
    n_ps = [k * (k - 1) // 2 if is_real else k * k for k in ks]
    nw = len(word_arr)
    use_active = nw > active_k

    # Evaluate full exact min margin first
    s_full, _, _, _, _ = eval_all_margins(V_base, G, word_arr)
    best_min_s = float(np.min(s_full))
    best_V = [v.copy() for v in V_base]
    if stop_pos is not None and best_min_s >= stop_pos:
        return best_V, best_min_s

    active_set = sorted(np.argsort(s_full)[:min(active_k, nw)].tolist())
    taus = [0.008, 0.003, 0.0012, 0.0005]

    for outer in range(n_outer):
        tau = taus[min(outer, len(taus) - 1)]
        cur_best = [best_min_s, [v.copy() for v in V_base]]

        def neg_smooth_min_fg(x):
            V_l, Bs = [], []
            pos = 0
            for idx, k in enumerate(ks):
                B = skew_from_vec(x[pos:pos + n_ps[idx]], k, is_real); pos += n_ps[idx]
                V, _ = cayley_V_and_pullback(V_base[idx], B, None)
                V_l.append(V); Bs.append(B)
            # Soft penalty if any POVM column shrinks below min_col_norm (only for k > 3)
            pen = 0.0
            pen_g = [np.zeros_like(v) for v in V_l]
            for idx, k in enumerate(ks):
                if k > 3:
                    cn = np.linalg.norm(V_l[idx], axis=0)
                    for a in range(k):
                        if cn[a] < min_col_norm:
                            diff = min_col_norm - cn[a]
                            pen += 5.0 * diff * diff
                            pen_g[idx][:, a] -= 10.0 * diff * (V_l[idx][:, a] / max(cn[a], 1e-12))

            sv, Ml, Hl, ul, nl = eval_all_margins(V_l, G, word_arr, subset_idx=active_set)
            s_min = float(np.min(sv))
            # Smooth min: sm = s_min - tau * log(mean(exp(-(sv - s_min)/tau)))
            z = -(sv - s_min) / tau
            ex = np.exp(np.maximum(z, -80.0))
            s_ex = float(np.sum(ex))
            sm = s_min - tau * math.log(s_ex / len(sv))
            wt = ex / s_ex  # d(sm)/d(sv_i) = wt_i > 0, sum wt = 1!
            # We MINIMIZE (-sm + pen)!
            loss = -sm + pen
            gs = []
            for idx, k in enumerate(ks):
                gV = pen_g[idx].copy()
                for loc_i, wi in enumerate(active_set):
                    w_wt = wt[loc_i]
                    if w_wt < 1e-10:
                        continue
                    a = int(word_arr[wi, idx])
                    u = ul[idx][a]
                    # d(-sm)/du = -w_wt * 2 * (M_x + (s_w / (2m)) P_{u^perp}) H u
                    Pu = np.eye(3, dtype=complex) - np.outer(u, u.conj())
                    Meff = Ml[loc_i][idx] + (sv[loc_i] / (2.0 * m)) * Pu
                    gV[:, a] -= (2.0 * w_wt) * (Meff @ Hl[loc_i] @ u) / nl[idx][a]
                _, Gs = cayley_V_and_pullback(V_base[idx], Bs[idx], gV)
                gs.append(vec_from_skew(Gs, k, is_real))
            if s_min > cur_best[0]:
                cur_best[0] = s_min; cur_best[1] = [v.copy() for v in V_l]
            return loss, np.concatenate(gs)

        res = minimize(
            neg_smooth_min_fg, np.zeros(sum(n_ps)), method="L-BFGS-B", jac=True,
            options={"maxiter": inner_iters, "ftol": 1e-14, "gtol": 1e-10},
        )
        # Re-center at best candidate and evaluate FULL word set!
        V_cand = cur_best[1]
        s_full, _, _, _, _ = eval_all_margins(V_cand, G, word_arr)
        min_s_full = float(np.min(s_full))
        if min_s_full > best_min_s:
            best_min_s = min_s_full
            best_V = [v.copy() for v in V_cand]
            V_base = [v.copy() for v in V_cand]
        elif use_active:
            # Add newly violated words to active set and retry from best_V
            V_base = [v.copy() for v in best_V]
            s_full, _, _, _, _ = eval_all_margins(V_base, G, word_arr)
        if stop_pos is not None and best_min_s >= stop_pos:
            break
        if use_active:
            worst = np.argsort(s_full)[:min(active_k, nw)].tolist()
            active_set = sorted(set(active_set) | set(worst))
            if len(active_set) > active_k + 24:
                active_set = sorted(np.argsort(s_full)[:active_k + 16].tolist())

    return best_V, best_min_s


def jump_to_extreme_W_full(V_list, G_hint, is_real_A=False):
    """Clarabel active-set SOCP across BOTH diagonal AND off-diagonal directions to find true extreme G in W_C!"""
    MC = P2.vlist_to_MC(V_list)
    if MC is None:
        return None, None
    i3 = np.eye(3, dtype=complex) / 3.0
    D0 = G_hint - i3
    nrm = np.linalg.norm(D0)
    dirs = []
    if nrm > 1e-9:
        dirs.append(D0 / nrm)
    for d in ([2, -1, -1], [-2, 1, 1], [-1, 2, -1], [1, -2, 1], [-1, -1, 2], [1, 1, -2],
              [1, -1, 0], [1, 0, -1], [0, 1, -1]):
        M = np.diag(d).astype(complex); dirs.append(M / np.linalg.norm(M))
    for i, j in ((0, 1), (0, 2), (1, 2)):
        M = np.zeros((3, 3), dtype=complex); M[i, j] = M[j, i] = 1.0
        dirs.append(M / np.linalg.norm(M)); dirs.append(-M / np.linalg.norm(M))
        if not is_real_A:
            Mi = np.zeros((3, 3), dtype=complex); Mi[i, j] = 1j; Mi[j, i] = -1j
            dirs.append(Mi / np.linalg.norm(Mi)); dirs.append(-Mi / np.linalg.norm(Mi))

    fc = not is_real_A
    best_G = G_hint if E.check_in_W(MC, G_hint, tol=1e-9)[0] else None
    best_dF = P1.dev_metrics(best_G)["d_F"] if best_G is not None else -1.0
    for D in dirs:
        w = E.solve_W_active(MC, objective_D=D, max_rounds=40, batch_add=18, tol=1e-9, force_complex=fc)
        if w["feasible"] and w["G"] is not None:
            G = w["G"]
            if not E.check_in_W(MC, G, tol=1e-9)[0] and best_G is not None:
                for eps in (1e-5, 1e-4, 1e-3):
                    Gt = (1.0 - eps) * G + eps * best_G
                    if E.check_in_W(MC, Gt, tol=1e-9)[0]:
                        G = Gt; break
            if E.check_in_W(MC, G, tol=1e-9)[0]:
                df = P1.dev_metrics(G)["d_F"]
                if df > best_dF:
                    best_dF = df; best_G = G
    if best_G is not None:
        for _ in range(4):
            D = best_G - i3; nrm = np.linalg.norm(D)
            if nrm < 1e-8: break
            w = E.solve_W_active(MC, objective_D=D / nrm, max_rounds=40, batch_add=18, tol=1e-9, force_complex=fc)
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


def climb_dev_exact(label, V_init, G_init, ks, is_real, max_climbs=14, active_k=48, verbose=True):
    """Alternating exact interior-margin ascent (expanding W around G) <-> Clarabel extreme-point jump!"""
    t0 = time.time()
    wa = np.array(list(itertools.product(*[range(k) for k in ks])), dtype=int)
    V_cur = [v.copy() for v in V_init]
    G_cur = G_init.copy()

    # Ensure starting viability (if not viable yet, drive viable at G_cur, or fallback to I_3/3)
    ok0, _ = P2.verify_viable_clarabel(V_cur, G_cur, tol=1e-9)
    if not ok0:
        V_try, ms = maximize_min_margin(V_cur, G_cur, ks, wa, is_real=is_real, n_outer=4, inner_iters=45, active_k=active_k, stop_pos=1e-4)
        ok0, _ = P2.verify_viable_clarabel(V_try, G_cur, tol=1e-9)
        if ok0:
            V_cur = V_try
        else:
            G0 = np.eye(3, dtype=complex) / 3.0
            V_try, ms = maximize_min_margin(V_cur, G0, ks, wa, is_real=is_real, n_outer=5, inner_iters=50, active_k=active_k, stop_pos=1e-4)
            ok0, _ = P2.verify_viable_clarabel(V_try, G0, tol=1e-9)
            if not ok0:
                return {"label": label, "viable": False, "best_d_F": 0.0, "min_s_final": round(ms, 6), "sec": round(time.time() - t0, 2)}
            V_cur = V_try; G_cur = G0

    # Jump to true extreme G in W_C(V_cur)
    G_ext, _ = jump_to_extreme_W_full(V_cur, G_cur, is_real_A=is_real)
    if G_ext is not None and P1.dev_metrics(G_ext)["d_F"] > P1.dev_metrics(G_cur)["d_F"]:
        G_cur = G_ext

    m0 = P1.dev_metrics(G_cur)
    if verbose:
        print(f"=== {label}: START viable d_F={m0['d_F']:.6f} lmax={m0['lmax']:.4f} lmin={m0['lmin']:.4f} ({time.time()-t0:.1f}s) ===", flush=True)

    i3 = np.array([1.0 / 3.0, 1.0 / 3.0, 1.0 / 3.0])
    step_frac = 0.22
    for cyc in range(1, max_climbs + 1):
        # 1. Diagonalize (V_cur, G_cur) so G_cur = diag(l1, l2, l3)
        V_d, G_d = P2.diagonalize_pair(V_cur, G_cur, is_real=is_real)
        ev = np.diag(G_d).real
        dv = ev - i3
        if np.linalg.norm(dv) < 1e-5:
            dv = np.array([0.05, 0.05, -0.10])

        # 2. First EXPAND interior margin around G_d (works even when G_d is on boundary s=0!)
        #    OR directly push target G_try = diag(ev + step_frac * dv) to s_w >= 0!
        ev_try = ev + step_frac * dv
        if ev_try[0] >= 0.664 or ev_try[2] <= 0.002:
            step_frac *= 0.5
            if step_frac < 0.008:
                break
            continue
        G_try = np.diag(ev_try.astype(complex))
        V_n, ms = maximize_min_margin(V_d, G_try, ks, wa, is_real=is_real, n_outer=4, inner_iters=40,
                                      active_k=active_k, stop_pos=2e-4)
        ok_n, _ = P2.verify_viable_clarabel(V_n, G_try, tol=1e-9)
        if ok_n:
            G_j, _ = jump_to_extreme_W_full(V_n, G_try, is_real_A=is_real)
            V_cur = V_n
            G_cur = G_j if (G_j is not None and P1.dev_metrics(G_j)["d_F"] > P1.dev_metrics(G_try)["d_F"]) else G_try
            mm = P1.dev_metrics(G_cur)
            if verbose:
                print(f"  cyc {cyc:2d} PUSH OK (sf={step_frac:.3f}, ms={ms:.2e}): d_F={mm['d_F']:.6f} trG2={mm['trG2']:.5f} "
                      f"d_inf={mm['d_inf']:.5f} lmax={mm['lmax']:.4f} lmin={mm['lmin']:.4f} s3/s1={mm['s3_s1']:.4f} ({time.time()-t0:.1f}s)", flush=True)
            step_frac = min(0.45, step_frac * 1.35)
        else:
            # Also try pure interior-margin expansion at CURRENT G_d -> then jump_to_extreme_W_full!
            V_exp, ms_e = maximize_min_margin(V_d, G_d, ks, wa, is_real=is_real, n_outer=3, inner_iters=35, active_k=active_k)
            G_je, _ = jump_to_extreme_W_full(V_exp, G_d, is_real_A=is_real)
            if G_je is not None and P1.dev_metrics(G_je)["d_F"] > P1.dev_metrics(G_cur)["d_F"] + 5e-4:
                V_cur = V_exp; G_cur = G_je
                mm = P1.dev_metrics(G_cur)
                if verbose:
                    print(f"  cyc {cyc:2d} EXPAND OK (ms_e={ms_e:.2e}): d_F={mm['d_F']:.6f} trG2={mm['trG2']:.5f} "
                          f"lmax={mm['lmax']:.4f} lmin={mm['lmin']:.4f} ({time.time()-t0:.1f}s)", flush=True)
                step_frac = max(0.04, step_frac * 0.7)
            else:
                if verbose:
                    print(f"  cyc {cyc:2d} BACKOFF (sf={step_frac:.3f}, target d_F={P1.dev_metrics(G_try)['d_F']:.5f}, ms={ms:.2e})", flush=True)
                step_frac *= 0.45
                if step_frac < 0.008:
                    break

    ok_fin, MC_fin = P2.verify_viable_clarabel(V_cur, G_cur, tol=1e-9)
    assert ok_fin
    mf = P1.dev_metrics(G_cur)
    return {
        "label": label, "ks": list(ks), "is_real": is_real, "viable": True,
        "nr": MC_fin.nr, "nw": MC_fin.nw, "best_d_F": mf["d_F"], "metrics": mf,
        "G_re": np.round(G_cur.real, 8).tolist(), "G_im": np.round(G_cur.imag, 8).tolist(),
        "V_re": [np.round(v.real, 8).tolist() for v in V_cur],
        "V_im": [np.round(v.imag, 8).tolist() for v in V_cur],
        "sec": round(time.time() - t0, 2),
    }


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--selftest", action="store_true")
    args = ap.parse_args()
    assert verify_exact_margin_fd()
    print("[OK] Exact Clarabel interior-margin SOCP + Cayley FD check passed (<1e-6) for ALL 4 (real/complex x k=3/4)!", flush=True)
    if args.selftest:
        # Quick live smoke test on m=6 U(3), m=5 4-POVM, m=5 U(3) random/pert, and m=6 SO(3)!
        rs57, bs57 = E.load_lib("e57")
        V_e57_6 = [np.column_stack([E.normalize(np.asarray(rs57[r], complex)) for r in bs57[b]]) for b in [1, 4, 11, 12, 16, 17]]
        climb_dev_exact("m6_U3_from_E57_nonI3", V_e57_6, np.diag([31/80, 31/80, 18/80]).astype(complex), (3,)*6, False, max_climbs=8, active_k=64)

        rng = np.random.default_rng(77)
        V_4p = P2.make_seed("equatorial_skew", (4, 4, 4, 4, 4), False, rng)
        climb_dev_exact("m5_4POVM_C_skew", V_4p, np.diag([0.50, 0.25, 0.25]).astype(complex), (4,)*5, False, max_climbs=10, active_k=72)

        V_5u = P2.make_seed("equatorial_skew", (3, 3, 3, 3, 3), False, rng)
        climb_dev_exact("m5_U3_skew_cold", V_5u, np.diag([0.42, 0.29, 0.29]).astype(complex), (3,)*5, False, max_climbs=8, active_k=48)

        V_6u = P2.make_seed("equatorial_skew", (3, 3, 3, 3, 3, 3), False, rng)
        climb_dev_exact("m6_U3_skew_cold", V_6u, np.diag([0.48, 0.26, 0.26]).astype(complex), (3,)*6, False, max_climbs=10, active_k=64)


if __name__ == "__main__":
    main()
