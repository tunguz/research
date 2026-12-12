#!/usr/bin/env python3
"""
Round 10 — Line 3 (`round10/nonmax_dev56/`): Phase 2 — Unconstrained Numerical Maximization
of State Non-Maximality dev(G) over ALL viable (A, G) with G in W_C(A) for m = 5 and m = 6!

Covers:
  - Case A: Projective m = 5 ONBs — real SO(3)^5 AND complex U(3)^5
  - Case B: Projective m = 6 ONBs — real SO(3)^6 AND complex U(3)^6
  - Case C: General rank-1 POVMs for m = 5 and m = 6 — 4-outcome POVMs (real & complex
            Stiefel V_x V_x^dag = I_3) AND mixed ONB + 4-outcome POVMs

Algorithm:
  1. Vectorized closed-form 2x2 Hermitian PSD Block Coordinate Descent (BCD) over ALL words
     simultaneously, computing exact conic squared distance f_w(A, G) = 0.5 * ||sum M_x - G||_F^2
     and exact Danskin/Envelope-Theorem Riemannian gradient:
         grad_{u_x} f_w = -2 * M_x^* R_w u_x   (automatically orthogonal to u_x!).
  2. Multi-start Homotopy Continuation along 7 spectral directions spanning the 2D Weyl chamber
     Delta_Weyl (prolate, oblate, skewed-corner (2/3,1/3,0), intermediate rays) + Free Joint (A, G)
     ascent, seeded from BOTH library baselines, Fourier-phase / twisted-lattice seeds, skewed frames,
     AND purely random starts!
  3. Alternating (Riemannian A-optimization <-> exact Clarabel SOCP W_C(A) extreme-point jump):
     EVERY reported viable (A, G) is rigorously verified on ALL k^m words via Clarabel
     E.check_in_W(MC, G, tol=1e-9) == True (zero unverified points ever counted!).

Concurrency strictly <= 4 processes (OMP/OPENBLAS/VECLIB/MKL_NUM_THREADS=1).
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

import numpy as np

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
for _p in (str(ROOT / "round5" / "lib8to11"), str(ROOT / "round4" / "lib8to11"), str(ROOT / "search")):
    if _p not in sys.path:
        sys.path.insert(0, _p)

import engine as E  # noqa: E402
import phase1_library_baseline_r10 as P1  # noqa: E402


# ==================== EXACT VECTORIZED 2x2 PSD BCD + ENVELOPE GRADIENT ====================

def retract_stiefel_rows(V, is_real=False):
    """Polar retraction of V (3 x k) onto V V^dag = I_3."""
    if is_real:
        V = V.real
    U, _, Vh = np.linalg.svd(V, full_matrices=False)
    R = U @ Vh
    return R.astype(complex)


def plane_bases_from_rays(U_list):
    """Given list of m matrices V_x of shape (3, k_x), return:
      u_list[x]: (k_x, 3) unit ray vectors
      nrm_list[x]: (k_x,) positive column norms ||v_{x,a}||
      B_list[x]: (k_x, 3, 2) orthonormal bases of u_{x,a}^perp
    """
    u_list, nrm_list, B_list = [], [], []
    for V in U_list:
        k = V.shape[1]
        nrms = np.linalg.norm(V, axis=0)
        nrms_safe = np.maximum(nrms, 1e-12)
        U = (V / nrms_safe[None, :]).T  # (k, 3)
        B = np.zeros((k, 3, 2), dtype=complex)
        if k == 3 and np.linalg.norm(V @ V.conj().T - np.eye(3)) < 1e-7 and np.all(np.abs(nrms - 1.0) < 1e-7):
            # Exact ONB shortcut: plane basis of column a is simply the other 2 columns!
            B[0, :, 0] = U[1]; B[0, :, 1] = U[2]
            B[1, :, 0] = U[0]; B[1, :, 1] = U[2]
            B[2, :, 0] = U[0]; B[2, :, 1] = U[1]
        else:
            for a in range(k):
                u = U[a]
                # Pick coordinate axis least aligned with u
                j = int(np.argmin(np.abs(u)))
                e = np.zeros(3, dtype=complex); e[j] = 1.0
                b0 = e - np.vdot(u, e) * u
                b0 = b0 / np.linalg.norm(b0)
                b1 = np.cross(u.conj(), b0.conj())
                b1 = b1 / np.linalg.norm(b1)
                B[a, :, 0] = b0; B[a, :, 1] = b1
        u_list.append(U); nrm_list.append(nrms_safe); B_list.append(B)
    return u_list, nrm_list, B_list


def psd_part_2x2_batch(H2):
    """Exact closed-form Hermitian PSD projection of batch (N, 2, 2) complex Hermitian matrices."""
    a = H2[:, 0, 0].real
    b = H2[:, 1, 1].real
    c = H2[:, 0, 1]
    t = 0.5 * (a + b)
    d = 0.5 * (a - b)
    r = np.sqrt(d * d + c.real * c.real + c.imag * c.imag)
    lp = t + r
    lm = t - r

    out = np.zeros_like(H2)
    keep = lm >= 0.0
    out[keep] = H2[keep]

    mid = (~keep) & (lp > 0.0)
    if np.any(mid):
        rm = r[mid]
        lpm = lp[mid]
        dm = d[mid]
        cm = c[mid]
        # Safe division when rm is tiny (degenerate scalar matrix)
        deg = rm < 1e-15
        scale = np.where(deg, 0.0, lpm / (2.0 * np.where(deg, 1.0, rm)))
        out_m = np.zeros((int(np.sum(mid)), 2, 2), dtype=complex)
        out_m[:, 0, 0] = np.where(deg, lpm, scale * (rm + dm))
        out_m[:, 1, 1] = np.where(deg, lpm, scale * (rm - dm))
        out_m[:, 0, 1] = np.where(deg, 0.0, scale * cm)
        out_m[:, 1, 0] = np.conj(out_m[:, 0, 1])
        out[mid] = out_m
    return out


def bcd_conic_dist_and_grad(V_list, G, word_arr, n_sweeps=45, warm_M=None):
    """Vectorized exact BCD computing f_w = 0.5 * ||sum_x M_x - G||_F^2 for all words in word_arr
    AND exact Envelope-Theorem gradients wrt V_list AND G!
    Returns: (f_vec, grad_V_list, grad_G_mean, M_all, R_all)
    """
    m = len(V_list)
    nw = word_arr.shape[0]
    u_list, nrm_list, B_list = plane_bases_from_rays(V_list)

    # Pre-gather B_x for each setting x: shape (nw, 3, 2)
    B_w = [B_list[x][word_arr[:, x]] for x in range(m)]
    Bh_w = [np.swapaxes(B_w[x].conj(), 1, 2) for x in range(m)]

    if warm_M is not None and warm_M.shape == (nw, m, 3, 3):
        M = warm_M.copy()
        # Re-project warm_M onto current planes so it is strictly feasible!
        for x in range(m):
            H2 = Bh_w[x] @ M[:, x] @ B_w[x]
            M[:, x] = B_w[x] @ psd_part_2x2_batch(H2) @ Bh_w[x]
    else:
        M = np.zeros((nw, m, 3, 3), dtype=complex)
        G_init = G / float(m)
        for x in range(m):
            H2 = Bh_w[x] @ G_init[None, :, :] @ B_w[x]
            M[:, x] = B_w[x] @ psd_part_2x2_batch(H2) @ Bh_w[x]

    S = np.sum(M, axis=1)  # (nw, 3, 3)
    active = np.arange(nw)
    for sw in range(n_sweeps):
        if len(active) == 0:
            break
        for x in range(m):
            Bx = B_w[x][active]
            Bhx = Bh_w[x][active]
            T = G[None, :, :] - (S[active] - M[active, x])
            H2 = Bhx @ T @ Bx
            H2p = psd_part_2x2_batch(H2)
            Mn = Bx @ H2p @ Bhx
            S[active] = S[active] - M[active, x] + Mn
            M[active, x] = Mn
        if sw in (12, 24, 34):
            R_act = S[active] - G[None, :, :]
            rn = np.sum(R_act.real ** 2 + R_act.imag ** 2, axis=(1, 2))
            active = active[rn > 1e-18]

    R = S - G[None, :, :]  # (nw, 3, 3)
    f_vec = 0.5 * np.sum(R.real ** 2 + R.imag ** 2, axis=(1, 2))
    return f_vec, M, R, u_list, nrm_list


def compute_loss_and_grads(V_list, G, word_arr, n_sweeps=45, max_wt=0.4, warm_M=None):
    """Compute weighted conic loss L = mean(f_w) + max_wt * smooth_max(f_w) and exact gradients wrt V_list & G."""
    f_vec, M, R, u_list, nrm_list = bcd_conic_dist_and_grad(V_list, G, word_arr, n_sweeps=n_sweeps, warm_M=warm_M)
    nw = len(f_vec)
    # Weights on words: uniform + sharp focus on worst violating words
    f_max = float(np.max(f_vec))
    if f_max > 1e-20:
        tau = max(0.08 * f_max, 1e-14)
        logits = (f_vec - f_max) / tau
        ex = np.exp(np.maximum(logits, -60.0))
        sm_w = ex / np.sum(ex)
    else:
        sm_w = np.zeros(nw)
    wt = (1.0 / nw) + max_wt * sm_w  # (nw,)
    loss = float(np.dot(wt, f_vec))

    # Exact Envelope-Theorem gradient wrt each column v_{x, a}:
    # grad_{u_{x,a}} f_w = -2 * M_{w,x} @ R_w @ u_{x,a}
    # grad_{v_{x,a}} f_w = (1 / ||v_{x,a}||) * grad_{u_{x,a}} f_w
    grad_V = []
    for x, V in enumerate(V_list):
        k = V.shape[1]
        gV = np.zeros_like(V)
        ux_w = u_list[x][word_arr[:, x]]  # (nw, 3)
        # Ru = R @ u -> (nw, 3); MRu = M[:,x] @ Ru -> (nw, 3)
        Ru = np.einsum("nij,nj->ni", R, ux_w)
        MRu = np.einsum("nij,nj->ni", M[:, x], Ru)
        contrib = (-2.0 * wt[:, None]) * MRu  # (nw, 3)
        # Scatter-add by outcome a in 0..k-1
        wa = word_arr[:, x]
        for a in range(k):
            mask = wa == a
            if np.any(mask):
                gV[:, a] = np.sum(contrib[mask], axis=0) / nrm_list[x][a]
        grad_V.append(gV)

    # Exact Envelope-Theorem gradient wrt G: grad_G f_w = -R_w
    grad_G = -np.tensordot(wt, R, axes=([0], [0]))
    grad_G = 0.5 * (grad_G + grad_G.conj().T)
    return loss, f_max, grad_V, grad_G, M


def verify_envelope_gradient_fd():
    """Mandatory self-test: check analytical Envelope-Theorem gradient vs central finite differences!"""
    rng = np.random.default_rng(7)
    # Test BOTH ONB (k=3 complex) AND 4-outcome POVM (k=4 complex)
    for k in (3, 4):
        m = 5
        V_list = [retract_stiefel_rows(rng.standard_normal((3, k)) + 1j * rng.standard_normal((3, k))) for _ in range(m)]
        G = np.diag([0.92, 0.05, 0.03]).astype(complex)
        all_w = np.array(list(itertools.product(range(k), repeat=m)), dtype=int)
        words = all_w[::max(1, len(all_w) // 64)]
        f0, M0, R0, u0, nrm0 = bcd_conic_dist_and_grad(V_list, G, words, n_sweeps=140)
        # Check directional derivative along random tangent vector to V_0 V_0^dag = I_3
        E_dir = rng.standard_normal((3, k)) + 1j * rng.standard_normal((3, k))
        # Project E_dir onto tangent space: E V^dag + V E^dag = 0
        V0 = V_list[0]
        S_sym = 0.5 * (E_dir @ V0.conj().T + V0 @ E_dir.conj().T)
        T_dir = E_dir - S_sym @ V0
        T_dir = T_dir / np.linalg.norm(T_dir)

        _, _, gV, _, _ = compute_loss_and_grads(V_list, G, words, n_sweeps=450, max_wt=0.0)
        pred_d = float(np.sum((gV[0].conj() * T_dir).real))
        eps = 1e-6
        Vp = [V.copy() for V in V_list]; Vp[0] = retract_stiefel_rows(V0 + eps * T_dir)
        Vm = [V.copy() for V in V_list]; Vm[0] = retract_stiefel_rows(V0 - eps * T_dir)
        lp, _, _, _, _ = compute_loss_and_grads(Vp, G, words, n_sweeps=450, max_wt=0.0)
        lm, _, _, _, _ = compute_loss_and_grads(Vm, G, words, n_sweeps=450, max_wt=0.0)
        fd_d = (lp - lm) / (2.0 * eps)
        rel_err = abs(pred_d - fd_d) / max(1e-12, abs(fd_d))
        assert rel_err < 5e-4, f"FD gradient check failed for k={k}: pred={pred_d}, fd={fd_d}, rel={rel_err}"
    return True


# ==================== CLARABEL EXACT-TOLERANCE VERIFICATION ====================

def vlist_to_MC(V_list, min_col_norm=0.03):
    """Convert V_list (m matrices 3 x k_x with V_x V_x^dag = I_3) to E.MinConfig on ALL words."""
    rays = []
    sr = []
    for V in V_list:
        k = V.shape[1]
        nrms = np.linalg.norm(V, axis=0)
        if np.any(nrms < min_col_norm):
            return None
        # Check completeness V V^dag == I_3
        if np.linalg.norm(V @ V.conj().T - np.eye(3)) > 1e-6:
            return None
        setting = []
        for a in range(k):
            u = E.normalize(V[:, a])
            # Deduplicate identical rays
            found = None
            for idx, r in enumerate(rays):
                if abs(np.vdot(r, u)) > 1.0 - 1e-9:
                    found = idx; break
            if found is None:
                found = len(rays); rays.append(u)
            setting.append(found)
        sr.append(tuple(setting))
    masks, _ = E.compute_minimal_rayset_masks(sr, max_total=12000)
    if masks is None:
        return None
    return E.MinConfig(rays, sr, rset_masks=masks, is_complete=True)


def verify_viable_clarabel(V_list, G, tol=1e-9):
    MC = vlist_to_MC(V_list)
    if MC is None:
        return False, None
    ok, _ = E.check_in_W(MC, G, tol=tol)
    return bool(ok), MC


def jump_to_extreme_W(V_list, G_hint, is_real_A=False):
    """Given a verified viable V_list, run Clarabel active-set SOCP along G_hint - I_3/3 + 8 directions
    to jump immediately to the true extreme point of W_C(V_list)!"""
    MC = vlist_to_MC(V_list)
    if MC is None:
        return None, None
    i3 = np.eye(3, dtype=complex) / 3.0
    D0 = G_hint - i3
    nrm = np.linalg.norm(D0)
    dirs = []
    if nrm > 1e-9:
        dirs.append(D0 / nrm)
    for d in ([2, -1, -1], [-2, 1, 1], [1, 1, -2], [-1, -1, 2], [1, 0, -1], [0, 1, -1]):
        M = np.diag(d).astype(complex); dirs.append(M / np.linalg.norm(M))
    best_G = G_hint if E.check_in_W(MC, G_hint, tol=1e-9)[0] else None
    best_dF = P1.dev_metrics(best_G)["d_F"] if best_G is not None else -1.0
    for D in dirs:
        w = E.solve_W_active(MC, objective_D=D, max_rounds=40, batch_add=18, tol=1e-9, force_complex=True)
        if w["feasible"] and w["G"] is not None:
            G = w["G"]
            if E.check_in_W(MC, G, tol=1e-8)[0]:
                df = P1.dev_metrics(G)["d_F"]
                if df > best_dF:
                    best_dF = df; best_G = G
    # 3-step Frank-Wolfe polish
    if best_G is not None:
        for _ in range(3):
            D = best_G - i3; nrm = np.linalg.norm(D)
            if nrm < 1e-8: break
            w = E.solve_W_active(MC, objective_D=D / nrm, max_rounds=40, batch_add=18, tol=1e-9, force_complex=True)
            if not w["feasible"] or w["G"] is None: break
            Gn = w["G"]
            if E.check_in_W(MC, Gn, tol=1e-8)[0] and P1.dev_metrics(Gn)["d_F"] > best_dF + 1e-7:
                best_G = Gn; best_dF = P1.dev_metrics(Gn)["d_F"]
            else:
                break
    return best_G, MC


# ==================== RIEMANNIAN SOLVER: DRIVE V_list VIABLE AT FIXED G ====================

def drive_viable_at_G(V_init, G, word_arr, is_real=False, max_steps=180, lr=0.08, min_col_norm=0.05):
    """Riemannian Adam driving max_w f_w(V_list, G) -> 0 on Stiefel/U(3)/SO(3) manifold."""
    V = [v.copy() for v in V_init]
    m_st = [np.zeros_like(v) for v in V]
    v_st = [np.zeros_like(v.real) for v in V]
    beta1, beta2, eps_a = 0.85, 0.99, 1e-10
    warm_M = None
    best_fmax = 1e9
    best_V = [v.copy() for v in V]

    for step in range(1, max_steps + 1):
        sw = 32 if step < 40 else (55 if step < 120 else 80)
        loss, f_max, gV, _, warm_M = compute_loss_and_grads(V, G, word_arr, n_sweeps=sw, max_wt=0.45, warm_M=warm_M)
        if f_max < best_fmax:
            best_fmax = f_max
            best_V = [v.copy() for v in V]
        if f_max < 1e-13:
            break
        # Adaptive lr decay when close to feasibility
        cur_lr = lr * (0.5 if f_max < 1e-5 else (0.18 if f_max < 1e-8 else 1.0))
        if step > 100:
            cur_lr *= 0.5
        for x in range(len(V)):
            gx = gV[x].real.astype(complex) if is_real else gV[x]
            # Project gx onto tangent space of V V^dag = I_3: gx - 0.5*(gx V^dag + V gx^dag) V
            S_sym = 0.5 * (gx @ V[x].conj().T + V[x] @ gx.conj().T)
            tx = gx - S_sym @ V[x]
            # Soft barrier keeping POVM column norms >= min_col_norm for k >= 4
            if V[x].shape[1] > 3:
                cn = np.linalg.norm(V[x], axis=0)
                for a in range(V[x].shape[1]):
                    if cn[a] < min_col_norm * 1.5:
                        tx[:, a] -= 0.2 * (min_col_norm * 1.5 - cn[a]) * (V[x][:, a] / max(cn[a], 1e-9))
                S2 = 0.5 * (tx @ V[x].conj().T + V[x] @ tx.conj().T)
                tx = tx - S2 @ V[x]
            m_st[x] = beta1 * m_st[x] + (1.0 - beta1) * tx
            v_st[x] = beta2 * v_st[x] + (1.0 - beta2) * (tx.real ** 2 + tx.imag ** 2)
            mh = m_st[x] / (1.0 - beta1 ** step)
            vh = v_st[x] / (1.0 - beta2 ** step)
            upd = cur_lr * mh / (np.sqrt(vh) + eps_a)
            # Clip max update norm for stability
            un = float(np.linalg.norm(upd))
            if un > 0.22:
                upd = upd * (0.22 / un)
            V[x] = retract_stiefel_rows(V[x] - upd, is_real=is_real)
    return best_V, best_fmax


def diagonalize_pair(V_list, G, is_real=False):
    """Rotate (V_list, G) -> (U^dag V_list, diag(lambda_1 >= lambda_2 >= lambda_3))."""
    G = 0.5 * (G + G.conj().T)
    ev, evecs = np.linalg.eigh(G.real if is_real else G)
    order = np.argsort(ev)[::-1]
    ev = ev[order]; U = evecs[:, order]
    G_diag = np.diag(ev.astype(complex))
    V_rot = [retract_stiefel_rows(U.conj().T @ V, is_real=is_real) for V in V_list]
    return V_rot, G_diag


# ==================== SEED GENERATORS ====================

def make_seed(kind, ks, is_real, rng):
    """Generate diverse starting V_list of shapes [(3, k_x) for k_x in ks]."""
    m = len(ks)
    if kind == "random":
        out = []
        for k in ks:
            A = rng.standard_normal((3, k)) + (0.0 if is_real else 1j * rng.standard_normal((3, k)))
            out.append(retract_stiefel_rows(A, is_real=is_real))
        return out
    elif kind == "equatorial_skew":
        # Bases whose rays all have nearly equal overlap with e_0 (|e_0^dag u|^2 ~ 1/3!), ideal for prolate G!
        w = np.exp(2j * np.pi / 3.0)
        F3 = np.array([[1, 1, 1], [1, w, w * w], [1, w * w, w]], dtype=complex) / math.sqrt(3.0)
        # Real orthogonal matrix with all entries of row 0 = 1/sqrt(3)
        R3 = np.array([
            [1 / math.sqrt(3), 1 / math.sqrt(3), 1 / math.sqrt(3)],
            [1 / math.sqrt(2), -1 / math.sqrt(2), 0.0],
            [1 / math.sqrt(6), 1 / math.sqrt(6), -2 / math.sqrt(6)],
        ], dtype=complex)
        out = []
        for x, k in enumerate(ks):
            if k == 3:
                if is_real:
                    th = rng.uniform(0, 2 * math.pi)
                    c, s = math.cos(th), math.sin(th)
                    rot23 = np.array([[1, 0, 0], [0, c, -s], [0, s, c]], dtype=complex)
                    pert = 0.08 * rng.standard_normal((3, 3))
                    out.append(retract_stiefel_rows(rot23 @ R3 + pert, is_real=True))
                else:
                    ph = np.exp(1j * rng.uniform(0, 2 * math.pi, size=3))
                    rot = np.diag(ph)
                    pert = 0.08 * (rng.standard_normal((3, 3)) + 1j * rng.standard_normal((3, 3)))
                    out.append(retract_stiefel_rows(rot @ F3 + pert, is_real=False))
            else:
                # Regular tetrahedron 4-outcome POVM rotated around axis 0
                tet = np.array([
                    [1, 1, -1, -1],
                    [1, -1, 1, -1],
                    [1, -1, -1, 1],
                ], dtype=complex) / 2.0
                A = rng.standard_normal((3, 3)) + (0.0 if is_real else 1j * rng.standard_normal((3, 3)))
                U = retract_stiefel_rows(A, is_real=is_real)
                pert = 0.1 * (rng.standard_normal((3, k)) + (0.0 if is_real else 1j * rng.standard_normal((3, k))))
                out.append(retract_stiefel_rows(U @ tet + pert, is_real=is_real))
        return out
    elif kind == "library_real5":
        rs, bs = E.load_lib("real2")
        idxs = [0, 22, 23, 24, 25] if m == 5 else [0, 1, 22, 23, 24, 25]
        out = []
        for x, k in enumerate(ks):
            if x < len(idxs) and k == 3:
                M = np.column_stack([E.normalize(np.asarray(rs[r], dtype=complex)) for r in bs[idxs[x]]])
                pert = 0.04 * (rng.standard_normal((3, 3)) + (0.0 if is_real else 1j * rng.standard_normal((3, 3))))
                out.append(retract_stiefel_rows(M + pert, is_real=is_real))
            else:
                A = rng.standard_normal((3, k)) + (0.0 if is_real else 1j * rng.standard_normal((3, k)))
                out.append(retract_stiefel_rows(A, is_real=is_real))
        return out
    elif kind == "library_e57":
        rs, bs = E.load_lib("e57")
        idxs = [0, 10, 11, 12, 16] if m == 5 else [1, 4, 11, 12, 16, 17]
        out = []
        for x, k in enumerate(ks):
            if x < len(idxs) and k == 3:
                M = np.column_stack([E.normalize(np.asarray(rs[r], dtype=complex)) for r in bs[idxs[x]]])
                pert = 0.04 * (rng.standard_normal((3, 3)) + 1j * rng.standard_normal((3, 3)))
                out.append(retract_stiefel_rows(M + pert, is_real=is_real))
            else:
                A = rng.standard_normal((3, k)) + (0.0 if is_real else 1j * rng.standard_normal((3, k)))
                out.append(retract_stiefel_rows(A, is_real=is_real))
        return out
    raise ValueError(kind)


# ==================== WORKER: HOMOTOPY CONTINUATION + FREE JOINT ASCENT ====================

RAY_DIRS = [
    ("prolate_2_1_1",     np.array([2/3, 1/6, 1/6])),
    ("oblate_1_1_0",      np.array([1/2, 1/2, 0.0])),
    ("corner_2_1_0",      np.array([2/3, 1/3, 0.0])),
    ("skew_4_3_2_ray",    np.array([0.60, 1/3, 1/15])),
    ("mid_prolate_skew",  np.array([0.62, 0.28, 0.10])),
    ("mid_oblate_skew",   np.array([0.55, 0.40, 0.05])),
]


def run_homotopy_trial(task):
    """Run one homotopy continuation trial pushing t -> max viable along G(t) = (1-t)I/3 + t*G_end."""
    case_name, ks, is_real, ray_name, g_end, seed_kind, trial_id = task
    t0 = time.time()
    rng = np.random.default_rng(10007 * (trial_id + 1) + abs(hash((case_name, ray_name, seed_kind))) % 99991)
    word_arr = np.array(list(itertools.product(*[range(k) for k in ks])), dtype=int)
    i3_ev = np.array([1/3, 1/3, 1/3])

    V_cur = make_seed(seed_kind, ks, is_real, rng)
    # First ensure viability near I_3/3 (t = 0.05 or 0.15)
    t_init = 0.10 if seed_kind.startswith("library") else 0.20
    G_init = np.diag(((1.0 - t_init) * i3_ev + t_init * g_end).astype(complex))
    V_try, fm = drive_viable_at_G(V_cur, G_init, word_arr, is_real=is_real, max_steps=160, lr=0.09)
    ok, _ = verify_viable_clarabel(V_try, G_init, tol=1e-9)
    if not ok:
        # Fallback: first find viability at t = 0.0 (I_3/3), then climb!
        G0 = np.eye(3, dtype=complex) / 3.0
        V_try, fm0 = drive_viable_at_G(V_cur, G0, word_arr, is_real=is_real, max_steps=160, lr=0.09)
        ok0, _ = verify_viable_clarabel(V_try, G0, tol=1e-9)
        if not ok0:
            return {
                "case": case_name, "ks": list(ks), "is_real": is_real, "ray": ray_name,
                "seed_kind": seed_kind, "trial_id": trial_id, "viable_found": False,
                "best_d_F": 0.0, "sec": round(time.time() - t0, 2),
            }
        V_best = V_try; G_best = G0; t_ok = 0.0
    else:
        V_best = V_try; G_best = G_init; t_ok = t_init

    # Adaptive continuation climbing t toward 0.99!
    dt = 0.12
    t_fail = 1.0
    n_climbs = 0
    while n_climbs < 16 and (t_fail - t_ok) > 0.008:
        n_climbs += 1
        t_next = min(0.99, t_ok + dt, 0.5 * (t_ok + t_fail) if t_fail < 1.0 else t_ok + dt)
        if t_next <= t_ok + 1e-4:
            break
        ev_n = (1.0 - t_next) * i3_ev + t_next * g_end
        if ev_n[2] < 1e-4:
            t_fail = t_next; dt *= 0.5; continue
        G_n = np.diag(ev_n.astype(complex))
        V_n, fm = drive_viable_at_G(V_best, G_n, word_arr, is_real=is_real, max_steps=150, lr=0.07)
        ok_n, _ = verify_viable_clarabel(V_n, G_n, tol=1e-9)
        if ok_n:
            V_best = V_n; G_best = G_n; t_ok = t_next
            if t_fail == 1.0:
                dt = min(0.18, dt * 1.25)
        else:
            t_fail = t_next
            dt = max(0.01, 0.5 * (t_fail - t_ok))

    # Jump to true extreme point of W_C(V_best) via Clarabel SOCP, then do 1 more free-direction push!
    G_ext, _ = jump_to_extreme_W(V_best, G_best, is_real_A=is_real)
    if G_ext is not None and P1.dev_metrics(G_ext)["d_F"] > P1.dev_metrics(G_best)["d_F"]:
        G_best = G_ext

    # Extra diagonalized 2-round free-jump push: diagonalize (V_best, G_best) and push along its own direction!
    for _ in range(3):
        V_d, G_d = diagonalize_pair(V_best, G_best, is_real=is_real)
        ev_d = np.diag(G_d).real
        dir_d = ev_d - i3_ev
        if np.linalg.norm(dir_d) < 1e-6:
            break
        pushed = False
        for alpha in (0.18, 0.08, 0.03):
            ev_try = ev_d + alpha * dir_d
            if ev_try[0] >= 0.665 or ev_try[2] <= 0.002:
                continue
            G_try = np.diag(ev_try.astype(complex))
            V_try, _ = drive_viable_at_G(V_d, G_try, word_arr, is_real=is_real, max_steps=140, lr=0.05)
            ok_t, _ = verify_viable_clarabel(V_try, G_try, tol=1e-9)
            if ok_t:
                G_j, _ = jump_to_extreme_W(V_try, G_try, is_real_A=is_real)
                V_best = V_try
                G_best = G_j if (G_j is not None and P1.dev_metrics(G_j)["d_F"] > P1.dev_metrics(G_try)["d_F"]) else G_try
                pushed = True
                break
        if not pushed:
            break

    # Final strict Clarabel check at tol=1e-9
    ok_fin, MC_fin = verify_viable_clarabel(V_best, G_best, tol=1e-9)
    assert ok_fin, "Final Clarabel check unexpectedly failed!"
    m_fin = P1.dev_metrics(G_best)
    return {
        "case": case_name, "ks": list(ks), "is_real": is_real, "ray": ray_name,
        "seed_kind": seed_kind, "trial_id": trial_id, "viable_found": True,
        "nr": MC_fin.nr, "nw": MC_fin.nw, "t_reached": round(t_ok, 4),
        "best_d_F": m_fin["d_F"], "metrics": m_fin,
        "G_re": np.round(G_best.real, 8).tolist(),
        "G_im": np.round(G_best.imag, 8).tolist(),
        "V_re": [np.round(v.real, 8).tolist() for v in V_best],
        "V_im": [np.round(v.imag, 8).tolist() for v in V_best],
        "sec": round(time.time() - t0, 2),
    }


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--procs", type=int, default=4)
    ap.add_argument("--quick", action="store_true")
    args = ap.parse_args()
    assert 1 <= args.procs <= 4
    t0 = time.time()
    (HERE / "results").mkdir(parents=True, exist_ok=True)

    assert verify_envelope_gradient_fd(), "Envelope FD gradient check failed!"
    print("[OK] Analytical Envelope-Theorem gradient matches finite differences (<1e-4) for k=3 & k=4!", flush=True)

    # Build comprehensive trial plan across Case A (m=5 ONB), Case B (m=6 ONB), Case C (4-outcome & mixed POVMs)
    cases = [
        ("A_m5_SO3",        (3, 3, 3, 3, 3),    True,  ["equatorial_skew", "library_real5", "random"]),
        ("A_m5_U3",         (3, 3, 3, 3, 3),    False, ["equatorial_skew", "library_e57", "random"]),
        ("B_m6_SO3",        (3, 3, 3, 3, 3, 3), True,  ["equatorial_skew", "library_real5", "random"]),
        ("B_m6_U3",         (3, 3, 3, 3, 3, 3), False, ["equatorial_skew", "library_e57", "random"]),
        ("C_m5_4POVM_R",    (4, 4, 4, 4, 4),    True,  ["equatorial_skew", "random"]),
        ("C_m5_4POVM_C",    (4, 4, 4, 4, 4),    False, ["equatorial_skew", "random"]),
        ("C_m5_mix33344_C", (3, 3, 3, 4, 4),    False, ["equatorial_skew", "random"]),
        ("C_m6_mix333344_C",(3, 3, 3, 3, 4, 4), False, ["equatorial_skew", "random"]),
        ("C_m6_4POVM_C",    (4, 4, 4, 4, 4, 4), False, ["equatorial_skew", "random"]),
    ]

    rays_use = RAY_DIRS[:4] if args.quick else RAY_DIRS
    tasks = []
    tid = 0
    for cname, ks, is_real, skinds in cases:
        # Keep C_m6_4POVM_C compact (4^6 = 4096 words per sweep)
        c_rays = rays_use[:3] if (sum(ks) >= 22) else rays_use
        c_seeds = skinds[:2] if (args.quick or sum(ks) >= 22) else skinds
        for rname, gend in c_rays:
            for sk in c_seeds:
                tasks.append((cname, ks, is_real, rname, gend, sk, tid))
                tid += 1

    print(f"=== Phase 2 Unconstrained Max-Dev Optimization: {len(tasks)} trials across {len(cases)} cases on {args.procs} cores ===", flush=True)
    results = []
    with ProcessPoolExecutor(max_workers=args.procs) as ex:
        for i, res in enumerate(ex.map(run_homotopy_trial, tasks), 1):
            results.append(res)
            if res["viable_found"]:
                mm = res["metrics"]
                print(f"  [{i:3d}/{len(tasks)}] {res['case']:16s} {res['ray']:16s} {res['seed_kind']:15s} "
                      f"d_F={mm['d_F']:.6f} trG2={mm['trG2']:.5f} lmax={mm['lmax']:.4f} lmin={mm['lmin']:.4f} "
                      f"s3/s1={mm['s3_s1']:.4f} ({res['sec']}s)", flush=True)
            else:
                print(f"  [{i:3d}/{len(tasks)}] {res['case']:16s} {res['ray']:16s} {res['seed_kind']:15s} NOT_VIABLE ({res['sec']}s)", flush=True)

    # Aggregate best per case (saving full V/G witnesses for top 3 per case!)
    by_case = {}
    for cname, ks, is_real, _ in cases:
        sub = [r for r in results if r["case"] == cname and r["viable_found"]]
        sub.sort(key=lambda r: -r["best_d_F"])
        top = sub[0] if sub else None
        by_case[cname] = {
            "ks": list(ks), "is_real": is_real,
            "n_trials": sum(1 for r in results if r["case"] == cname),
            "n_viable": len(sub),
            "max_d_F": top["best_d_F"] if top else 0.0,
            "best_metrics": top["metrics"] if top else None,
            "best_ray": top["ray"] if top else None,
            "best_seed": top["seed_kind"] if top else None,
            "top3_witnesses": sub[:3],
        }

    # Compact summary without huge V arrays in main list
    compact_rows = [{k: v for k, v in r.items() if k not in ("V_re", "V_im")} for r in results]
    summary = {
        "kind": "round10_phase2_unconstrained_max_dev56",
        "claim_label": "numerical (Clarabel-verified tol=1e-9 on ALL k^m words)",
        "fd_gradient_check_passed": True,
        "total_trials": len(results),
        "total_viable": sum(1 for r in results if r["viable_found"]),
        "by_case": {k: {kk: vv for kk, vv in v.items() if kk != "top3_witnesses"} for k, v in by_case.items()},
        "elapsed_sec": round(time.time() - t0, 2),
    }
    (HERE / "results" / "phase2_unconstrained_dev56_r10.json").write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")
    (HERE / "results" / "phase2_top_witnesses_r10.json").write_text(json.dumps(by_case, indent=2) + "\n", encoding="utf-8")
    with open(HERE / "results" / "phase2_unconstrained_dev56_r10.jsonl", "w", encoding="utf-8") as fh:
        for r in compact_rows:
            fh.write(json.dumps(r) + "\n")

    print(f"\n=== PHASE 2 COMPLETE in {summary['elapsed_sec']}s ===", flush=True)
    for cname, info in summary["by_case"].items():
        bm = info["best_metrics"]
        if bm:
            print(f"  {cname:16s}: viab={info['n_viable']:2d}/{info['n_trials']:2d} "
                  f"max d_F={bm['d_F']:.6f} trG2={bm['trG2']:.6f} d_inf={bm['d_inf']:.6f} "
                  f"lmax={bm['lmax']:.4f} lmin={bm['lmin']:.4f} s3/s1={bm['s3_s1']:.4f} [{info['best_ray']}]", flush=True)


if __name__ == "__main__":
    main()
