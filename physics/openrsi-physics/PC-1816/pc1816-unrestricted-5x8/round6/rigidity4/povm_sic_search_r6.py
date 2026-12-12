#!/usr/bin/env python3
"""Round 6 targeted positive hunt on higher-outcome, SIC-like, and rank-2
non-projective 4-setting qutrit POVMs (results/povm_sic_search_r6.json).

Uses exact Moreau Frobenius cone-distance SOCP (tau_w(G) = min ||sum S_x - G||_F)
with cutting-plane master SDP over all two-qutrit marginal states G >= 0, Tr G = 1,
plus exact Danskin/Stinespring analytic subgradient (finite-difference verified!).
Every rank-1 AND rank-2/rank-3 effect is handled exactly:
  - rank-1 effect w |u><u|:  S_x in PSD(u^perp)   (2D subspace, 4-var SOC)
  - rank-2 effect w (I - |k><k|): S_x = c |k><k|, c >= 0 (1D ray, 1-var Nonneg)
  - rank-3 effect (full rank): S_x = 0.

Records STRICT (0-slack) feasibility guards (min_w >= w_min, max_ov <= ov_max,
max_comp_err <= 1e-12) separately from soft runs, and archives 100% of runs and
best parameters in JSON (no unserialized vectors in REPORT.md!).

Concurrency <= 6 CPU cores; set RAYON_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1.
"""
import argparse
from concurrent.futures import ProcessPoolExecutor, as_completed
import json
import math
import os
import time
import numpy as np
import scipy.sparse as sp
import clarabel

HERE = os.path.dirname(os.path.abspath(__file__))
OUT_PATH = os.path.join(HERE, "results", "povm_sic_search_r6.json")

W_C = np.exp(2j * np.pi / 3)
W2_C = W_C.conj()
S2 = math.sqrt(2.0)
S3 = math.sqrt(3.0)

F0 = np.array([[1, 1, 1], [1, W_C, W2_C], [1, W2_C, W_C]], complex) / S3
HESSE = [np.eye(3, dtype=complex), F0, np.diag([1, 1, W_C]) @ F0, np.diag([1, 1, W2_C]) @ F0]
X_OP = np.array([[0, 0, 1], [1, 0, 0], [0, 1, 0]], complex)
Z_OP = np.diag([1.0, W_C, W2_C])

def make_wh_sic9(phi=0.0):
    """Qutrit Weyl-Heisenberg SIC-POVM (9 rank-1 effects of weight 1/3, |<psi_i|psi_j>|^2 = 1/4 for i!=j).
    At phi = 0 this is the canonical Hesse SIC-POVM fiducial (0, 1, -1)/sqrt(2)."""
    fid = np.array([0.0, 1.0, -np.exp(1j * phi)], complex) / S2
    rays = []
    for a in range(3):
        Xa = np.linalg.matrix_power(X_OP, a)
        for b in range(3):
            Zb = np.linalg.matrix_power(Z_OP, b)
            u = Xa @ Zb @ fid
            u /= np.linalg.norm(u)
            rays.append((1.0 / 3.0, u))
    return rays

def make_titov4_seed(rng=None, idx=0):
    """Symmetric 4-outcome rank-1 POVM in C^3 from orthogonal + MUB vectors (or Hesse-Titov 4-POVM)."""
    # Exact symmetric 4-outcome qutrit POVM (sum (3/4)|u_k><u_k| = I_3, |<u_i|u_j>|^2 = 1/9):
    # Wait: Titov's 4-outcome Hesse POVM omits 1 ray? Even simpler: Naimark projection of 4x4 DFT/tetrahedron!
    # Columns of 3x4 tight frame (rows of 4x3 isometry): take first 3 cols of 4x4 Hadamard / 2!
    H4 = np.array([[1,1,1],[1,-1,-1],[-1,1,-1],[-1,-1,1]], complex) / 2.0
    if idx == 1:
        H4 = H4 @ F0
    elif idx == 2:
        H4 = H4 @ (np.diag([1, 1, W_C]) @ F0)
    elif rng is not None:
        Q, _ = np.linalg.qr(rng.standard_normal((3, 3)) + 1j * rng.standard_normal((3, 3)))
        H4 = H4 @ Q
    return H4  # 4x3 isometry

def pack9(M):
    return np.array([
        M[0,0].real, M[1,1].real, M[2,2].real,
        S2*M[0,1].real, S2*M[0,1].imag,
        S2*M[0,2].real, S2*M[0,2].imag,
        S2*M[1,2].real, S2*M[1,2].imag,
    ])

E9 = []
for _i in range(3):
    _M = np.zeros((3,3), complex); _M[_i,_i] = 1.0; E9.append(_M)
for _i, _j in [(0,1),(0,2),(1,2)]:
    _Mr = np.zeros((3,3), complex); _Mr[_i,_j] = _Mr[_j,_i] = 1.0; E9.append(_Mr)
    _Mi = np.zeros((3,3), complex); _Mi[_i,_j] = 1j; _Mi[_j,_i] = -1j; E9.append(_Mi)

PA2 = [
    0.5 * np.array([[1, 0], [0, 1]], complex),
    0.5 * np.array([[1, 0], [0, -1]], complex),
    0.5 * np.array([[0, 1], [1, 0]], complex),
    0.5 * np.array([[0, 1j], [-1j, 0]], complex),
]

def _perp_basis(r):
    idx = int(np.argmin(np.abs(r)))
    e = np.zeros(3, complex); e[idx] = 1.0
    u1 = e - r * np.vdot(r, e); u1 /= np.linalg.norm(u1)
    u2 = np.cross(r.conj(), u1.conj()); u2 /= np.linalg.norm(u2)
    return np.column_stack([u1, u2])

def word_tau_dual_general(G, specs, fast=False):
    """specs: list of 4 tuples (rank, vec) where:
      - rank == 1: effect proportional to |vec><vec|, S_x in PSD(vec^perp) (4 SOC vars)
      - rank == 2: effect has 1D kernel span(vec), S_x = c |vec><vec|, c >= 0 (1 nonneg var)
      - rank == 3: full-rank effect, S_x = 0 (0 vars)
    Returns (tau_w, H_w, S_list) for exact Moreau Frobenius cone-distance min ||sum S_x - G||_F."""
    col_info = []
    nv = 1  # var 0 is t
    Vs = []
    for rk, v in specs:
        if rk == 1:
            V = _perp_basis(v)
            Vs.append((1, V, nv))
            for k in range(4):
                col_info.append((nv + k, pack9(V @ PA2[k] @ V.conj().T)))
            nv += 4
        elif rk == 2:
            P1 = np.outer(v, v.conj())
            Vs.append((2, P1, nv))
            col_info.append((nv, pack9(P1)))
            nv += 1
        elif rk == 3:
            Vs.append((3, None, nv))
        else:
            raise ValueError(f"bad rank {rk}")

    if nv == 1:
        gn = float(np.linalg.norm(G, "fro"))
        H = -G / gn if gn > 1e-12 else np.zeros((3, 3), complex)
        return gn, H, [np.zeros((3, 3), complex)] * 4

    A_s10 = np.zeros((10, nv))
    A_s10[0, 0] = -1.0
    for vi, pk in col_info:
        A_s10[1:, vi] = -pk
    b_list = [np.concatenate([[0.0], -pack9(G)])]
    cones = [clarabel.SecondOrderConeT(10)]
    rows = [A_s10]
    for rk, _, base in Vs:
        if rk == 1:
            B = np.zeros((4, nv))
            for k in range(4): B[k, base + k] = -1.0
            rows.append(B); b_list.append(np.zeros(4)); cones.append(clarabel.SecondOrderConeT(4))
        elif rk == 2:
            B = np.zeros((1, nv)); B[0, base] = -1.0
            rows.append(B); b_list.append(np.zeros(1)); cones.append(clarabel.NonnegativeConeT(1))

    A_all = sp.csc_matrix(np.vstack(rows))
    b_all = np.concatenate(b_list)
    qv = np.zeros(nv); qv[0] = 1.0
    st = clarabel.DefaultSettings(); st.verbose = False
    tol = 1e-6 if fast else 1e-10
    st.tol_gap_abs = tol; st.tol_gap_rel = tol; st.tol_feas = tol
    sol = clarabel.DefaultSolver(sp.csc_matrix((nv, nv)), qv, A_all, b_all, cones, st).solve()
    Ss = []; Ssum = np.zeros((3, 3), complex)
    for rk, obj_, base in Vs:
        if rk == 1:
            p, q, r, s = sol.x[base:base+4]
            Ax = 0.5 * np.array([[p+q, r+1j*s], [r-1j*s, p-q]], complex)
            Sx = obj_ @ Ax @ obj_.conj().T
        elif rk == 2:
            Sx = max(0.0, float(sol.x[base])) * obj_
        else:
            Sx = np.zeros((3, 3), complex)
        Ss.append(Sx); Ssum += Sx
    R = 0.5 * ((Ssum - G) + (Ssum - G).conj().T)
    tv = float(np.linalg.norm(R, "fro"))
    H = R / tv if tv > 1e-12 else np.zeros((3, 3), complex)
    return (tv if tv > 1e-12 else 0.0), H, Ss

def solve_master_G(cuts):
    nv = 10
    ri, rj, rv, bl, cones = [], [], [], [], []
    rc = 0
    for i in (1, 2, 3):
        ri.append(rc); rj.append(i); rv.append(1.0)
    bl.append(np.array([1.0])); cones.append(clarabel.ZeroConeT(1)); rc += 1
    for _, H, _ in cuts:
        ri.append(rc); rj.append(0); rv.append(-1.0)
        for a in range(9):
            v = -float(np.trace(H @ E9[a]).real)
            if abs(v) > 1e-15:
                ri.append(rc); rj.append(1 + a); rv.append(v)
        rc += 1
    bl.append(np.zeros(len(cuts))); cones.append(clarabel.NonnegativeConeT(len(cuts)))
    pos = {}; kk = 0
    for j in range(6):
        for i in range(j + 1): pos[(i, j)] = kk; kk += 1
    for a in range(9):
        R = np.block([[E9[a].real, -E9[a].imag], [E9[a].imag, E9[a].real]])
        for j in range(6):
            for i in range(j + 1):
                if abs(R[i, j]) > 1e-15:
                    ri.append(rc + pos[(i, j)]); rj.append(1 + a); rv.append(-R[i, j] * (1.0 if i == j else S2))
    bl.append(np.zeros(kk)); cones.append(clarabel.PSDTriangleConeT(6)); rc += kk
    qv = np.zeros(nv); qv[0] = 1.0
    st = clarabel.DefaultSettings(); st.verbose = False
    sol = clarabel.DefaultSolver(sp.csc_matrix((nv, nv)), qv,
                                 sp.csc_matrix((rv, (ri, rj)), shape=(rc, nv)),
                                 np.concatenate(bl), cones, st).solve()
    tau_lb = float(sol.x[0])
    g9 = sol.x[1:10]
    Gm = sum(g9[a] * E9[a] for a in range(9))
    Gm = 0.5 * (Gm + Gm.conj().T)
    alphas = np.maximum(0.0, np.array(sol.z[1:1 + len(cuts)]))
    if alphas.sum() > 0: alphas /= alphas.sum()
    return tau_lb, Gm, alphas

def compute_tau_general(povms, max_rounds=14, fast=False, word_subset=None):
    """povms: list of 4 lists of (weight, rank, unit_vec).
    Returns (tau_lb, tau_ub_checked, G_opt, active_duals, n_words_total, full_sweep)."""
    lens = [len(p) for p in povms]
    tot_w = lens[0] * lens[1] * lens[2] * lens[3]
    if word_subset is not None:
        words = word_subset
        is_full = (len(words) == tot_w)
    else:
        words = [(a0, a1, a2, a3)
                 for a0 in range(lens[0]) for a1 in range(lens[1])
                 for a2 in range(lens[2]) for a3 in range(lens[3])]
        is_full = True
    all_rk1 = all(rk == 1 for p in povms for _, rk, _ in p)
    G = np.eye(3, dtype=complex) / 3.0
    cuts = []; seen_w = set()
    tau_lb = -1.0; best_ub = 1e9; best_G = G.copy(); alphas = np.array([1.0])
    for rnd in range(max_rounds):
        screen_lim = 64 if fast else 300
        k_top = 40 if fast else 120
        if all_rk1 and is_full and len(words) > screen_lim and (fast or rnd < max_rounds - 1):
            evG, VG = np.linalg.eigh(G)
            Gs = (VG * np.sqrt(np.maximum(evG, 1e-14))) @ VG.conj().T
            stv = []
            for x in range(4):
                arr = np.column_stack([Gs @ u for _, _, u in povms[x]])
                stv.append(arr / np.maximum(np.linalg.norm(arr, axis=0, keepdims=True), 1e-14))
            ov2 = {(x, y): np.abs(stv[x].conj().T @ stv[y]) ** 2 for x in range(4) for y in range(x+1, 4)}
            scores = (ov2[(0,1)][:,:,None,None] + ov2[(0,2)][:,None,:,None] + ov2[(0,3)][:,None,None,:]
                      + ov2[(1,2)][None,:,:,None] + ov2[(1,3)][None,:,None,:] + ov2[(2,3)][None,None,:,:])
            fidx = np.argpartition(scores.ravel(), -k_top)[-k_top:]
            cand = list(dict.fromkeys([words[int(i)] for i in fidx] + list(seen_w)))
        else:
            cand = words
        worst_t = -1e9; added = []
        for wd in cand:
            sp4 = [(povms[x][wd[x]][1], povms[x][wd[x]][2]) for x in range(4)]
            tw, Hw, Sw = word_tau_dual_general(G, sp4, fast=fast)
            if tw > worst_t: worst_t = tw
            if tw > max(0.0, tau_lb) + (1e-4 if fast else 1e-6):
                added.append((tw, wd, Hw, Sw))
        if len(cand) == len(words) and worst_t < best_ub:
            best_ub = worst_t; best_G = G.copy()
        if not added:
            if len(cand) < len(words) and not fast:
                for wd in words:
                    sp4 = [(povms[x][wd[x]][1], povms[x][wd[x]][2]) for x in range(4)]
                    tw, Hw, Sw = word_tau_dual_general(G, sp4, fast=False)
                    if tw > max(0.0, tau_lb) + 1e-6:
                        added.append((tw, wd, Hw, Sw))
                    if tw > worst_t: worst_t = tw
                if not added:
                    best_ub = min(best_ub, worst_t); best_G = G.copy()
                    break
            else:
                break
        added.sort(key=lambda it: -it[0])
        for tw, wd, Hw, Sw in added[:12]:
            cuts.append((wd, Hw, Sw)); seen_w.add(wd)
        tau_lb, G, alphas = solve_master_G(cuts)
        if best_ub - tau_lb < 1e-5:
            break
    # Note: for rank-1 subset of giant [9,9,9,9], tau_lb is STILL a rigorous lower bound on full tau!
    active = []
    for i, (wd, Hw, Sw) in enumerate(cuts):
        if i < len(alphas) and alphas[i] > 1e-6:
            active.append((float(alphas[i]), wd, Hw, Sw))
    return float(max(0.0, tau_lb)), float(best_ub if best_ub < 1e8 else max(0.0, tau_lb)), best_G, active, tot_w, is_full

def stinespring_to_rk1(V):
    out = []
    for a in range(V.shape[0]):
        v = V[a, :].conj()
        w = float(np.vdot(v, v).real)
        u = v / math.sqrt(max(w, 1e-30))
        out.append((w, 1, u))
    return out

def retract_stiefel(V):
    U, _, Vt = np.linalg.svd(V, full_matrices=False)
    return U @ Vt

def povm_stats_rk1(povms):
    min_w = 1e9; max_ov = 0.0; max_comp = 0.0
    for p in povms:
        S = np.zeros((3, 3), complex)
        for w, rk, u in p:
            assert rk == 1
            min_w = min(min_w, w)
            S += w * np.outer(u, u.conj())
        max_comp = max(max_comp, float(np.linalg.norm(S - np.eye(3), "fro")))
        for i in range(len(p)):
            for j in range(i + 1, len(p)):
                max_ov = max(max_ov, float(abs(np.vdot(p[i][2], p[j][2])) ** 2))
    return min_w, max_ov, max_comp

def stinespring_subgrad(Vs, active):
    """Exact analytic d(tau)/d(V_x) via Danskin + Moreau:
      d(tau_w) = -2 Re <S_x H_w u_x | du_x>, with u_x = v_x / ||v_x||, v_x = V_x[a,:].conj()."""
    grads = [np.zeros(V.shape, dtype=complex) for V in Vs]
    for alpha, wd, Hw, Sw in active:
        for x in range(4):
            a = wd[x]
            v = Vs[x][a, :].conj()
            nv = float(np.linalg.norm(v))
            if nv < 1e-14: continue
            u = v / nv
            gu = -2.0 * (Sw[x] @ (Hw @ u))
            gu_perp = gu - u * np.vdot(u, gu)
            gv = gu_perp / nv
            # d(Re <gv | dv>) = Re <gv^* | d(V[a,:])> => Wirtinger grad wrt V[a,:] is gv.conj()
            grads[x][a, :] += alpha * gv.conj()
    return grads

def riemann_project(V, G):
    sym = 0.5 * (V.conj().T @ G + G.conj().T @ V)
    return G - V @ sym

def optimize_stinespring(init_Vs, fixed_mask, steps=45, lr0=0.18, w_min=0.05, ov_max=0.90):
    Vs = [retract_stiefel(V.copy()) for V in init_Vs]
    best_tau = 1e9; best_Vs = [V.copy() for V in Vs]
    best_strict_tau = 1e9; best_strict_Vs = None
    for stp in range(steps):
        povms = [stinespring_to_rk1(V) for V in Vs]
        tlb, _, _, active, _, _ = compute_tau_general(povms, max_rounds=8, fast=True)
        mw, mo, _ = povm_stats_rk1(povms)
        if tlb < best_tau:
            best_tau = tlb; best_Vs = [V.copy() for V in Vs]
        if mw >= w_min and mo <= ov_max and tlb < best_strict_tau:
            best_strict_tau = tlb; best_strict_Vs = [V.copy() for V in Vs]
        grads = stinespring_subgrad(Vs, active)
        # Soft barrier push if near weight/overlap boundary
        for x in range(4):
            if fixed_mask[x]: continue
            V = Vs[x]; m = V.shape[0]
            for a in range(m):
                w = float(np.vdot(V[a], V[a]).real)
                if w < w_min * 1.15:
                    grads[x][a] -= 0.5 * (w_min * 1.15 - w) * V[a] / max(w, 1e-6)
            for a in range(m):
                for b in range(a + 1, m):
                    va, vb = V[a], V[b]
                    na, nb = float(np.linalg.norm(va)), float(np.linalg.norm(vb))
                    if na < 1e-8 or nb < 1e-8: continue
                    ip = np.vdot(vb, va) / (na * nb)
                    ov = abs(ip) ** 2
                    if ov > ov_max * 0.92:
                        pen = 0.4 * (ov - ov_max * 0.92)
                        grads[x][a] += pen * ip * vb / (na * nb)
                        grads[x][b] += pen * ip.conj() * va / (na * nb)
        lr = lr0 * (0.93 ** stp)
        gn2 = sum(float(np.linalg.norm(riemann_project(Vs[x], grads[x]), "fro") ** 2)
                  for x in range(4) if not fixed_mask[x])
        gn = math.sqrt(max(gn2, 1e-24))
        step_sz = lr / max(gn, 0.25)
        for x in range(4):
            if fixed_mask[x]: continue
            rg = riemann_project(Vs[x], grads[x])
            Vs[x] = retract_stiefel(Vs[x] - step_sz * rg)
    # Final high-precision (tol=1e-10, ALL words) evaluation!
    fin_Vs = best_strict_Vs if best_strict_Vs is not None else best_Vs
    fin_povms = [stinespring_to_rk1(V) for V in fin_Vs]
    tlb, tub, Gopt, _, tot_w, is_full = compute_tau_general(fin_povms, max_rounds=16, fast=False)
    mw, mo, mc = povm_stats_rk1(fin_povms)
    # Also run explicit all-word check at Gopt
    lens = [len(p) for p in fin_povms]
    worst_all = 0.0
    for a0 in range(lens[0]):
        for a1 in range(lens[1]):
            for a2 in range(lens[2]):
                for a3 in range(lens[3]):
                    sp4 = [(1, fin_povms[0][a0][2]), (1, fin_povms[1][a1][2]),
                           (1, fin_povms[2][a2][2]), (1, fin_povms[3][a3][2])]
                    tw, _, _ = word_tau_dual_general(Gopt, sp4, fast=False)
                    if tw > worst_all: worst_all = tw
    strict_ok = (mw >= w_min) and (mo <= ov_max) and (mc <= 1e-12)
    soft_ok = (mw >= w_min - 0.01) and (mo <= ov_max + 0.01) and (mc <= 1e-11)
    return {
        "tau_lb": tlb, "tau_ub_all": worst_all, "min_w": mw, "max_ov": mo, "max_comp_err": mc,
        "strict_ok": bool(strict_ok), "soft_ok": bool(soft_ok), "tot_words": tot_w,
        "g_eigs": [float(x) for x in np.linalg.eigvalsh(Gopt)],
        "Vs_real": [V.real.tolist() for V in fin_Vs],
        "Vs_imag": [V.imag.tolist() for V in fin_Vs],
    }

def run_job(job):
    fam, seed, outcomes, kind, w_min, ov_max, steps = job
    rng = np.random.default_rng(seed)
    t0 = time.time()
    def rand_iso(m):
        Z = rng.standard_normal((m, 3)) + 1j * rng.standard_normal((m, 3))
        return retract_stiefel(Z)
    def basis_to_iso(U):
        return U.conj().T.copy()  # row a conj = col a of U!
    def sic9_iso(phi=0.0, U=None):
        s = make_wh_sic9(phi)
        V = np.vstack([math.sqrt(w) * (U @ u if U is not None else u).conj() for w, u in s])
        return retract_stiefel(V)

    if kind == "hesse_plus_free":
        Vs = [basis_to_iso(HESSE[0]), basis_to_iso(HESSE[1]), basis_to_iso(HESSE[2]), rand_iso(outcomes[3])]
        fmask = [True, True, True, False]
    elif kind == "hesse_plus_sic9_rot":
        phi = float(rng.uniform(0.0, math.pi / 3.0))
        U = retract_stiefel(rng.standard_normal((3, 3)) + 1j * rng.standard_normal((3, 3)))
        Vs = [basis_to_iso(HESSE[0]), basis_to_iso(HESSE[1]), basis_to_iso(HESSE[2]), sic9_iso(phi, U)]
        fmask = [True, True, True, False]
    elif kind == "all_free":
        Vs = [basis_to_iso(HESSE[0])] + [rand_iso(m) for m in outcomes[1:]]
        fmask = [True, False, False, False]
    elif kind == "all_free_near_hesse_sic9":
        phi = float(rng.uniform(0.0, math.pi / 3.0))
        U = retract_stiefel(rng.standard_normal((3, 3)) + 1j * rng.standard_normal((3, 3)))
        Vs = [basis_to_iso(HESSE[0]),
              retract_stiefel(basis_to_iso(HESSE[1]) + 0.15 * (rng.standard_normal((3,3))+1j*rng.standard_normal((3,3)))),
              retract_stiefel(basis_to_iso(HESSE[2]) + 0.15 * (rng.standard_normal((3,3))+1j*rng.standard_normal((3,3)))),
              sic9_iso(phi, U)]
        fmask = [True, False, False, False]
    elif kind == "tet4x3_plus_sic9":
        phi = float(rng.uniform(0.0, math.pi / 3.0))
        U = retract_stiefel(rng.standard_normal((3, 3)) + 1j * rng.standard_normal((3, 3)))
        Vs = [make_titov4_seed(rng, 0), make_titov4_seed(rng, 1), make_titov4_seed(rng, 2), sic9_iso(phi, U)]
        fmask = [False, False, False, False]
    else:
        raise ValueError(kind)

    r = optimize_stinespring(Vs, fmask, steps=steps, lr0=0.18, w_min=w_min, ov_max=ov_max)
    r["fam"] = fam; r["seed"] = int(seed); r["outcomes"] = list(outcomes)
    r["kind"] = kind; r["w_min_req"] = w_min; r["ov_max_req"] = ov_max
    r["dt_s"] = round(time.time() - t0, 2)
    return r

def fd_grad_check():
    """Verify exact Moreau/Stinespring analytic derivative on a strictly infeasible [3,3,3,7] word
    (where tau_w(G) is C^1 smooth, avoiding minimax active-set kinks)."""
    rng = np.random.default_rng(777)
    Vs = []
    for m in (3, 3, 3, 7):
        M = rng.standard_normal((m, 3)) + 1j * rng.standard_normal((m, 3))
        M[0, :] = np.array([2.5, 0.4 + 0.3j, -0.3 + 0.2j]) + 0.25 * (rng.standard_normal(3) + 1j * rng.standard_normal(3))
        Vs.append(retract_stiefel(M))
    povms = [stinespring_to_rk1(V) for V in Vs]
    G = np.eye(3, dtype=complex) / 3.0
    wd = (0, 0, 0, 0)
    t0, H0, S0 = word_tau_dual_general(G, [(1, povms[x][0][2]) for x in range(4)], fast=False)
    assert t0 > 0.05, f"expected strictly infeasible word, got {t0}"
    gs = stinespring_subgrad(Vs, [(1.0, wd, H0, S0)])
    Ds = []
    for V in Vs:
        D = riemann_project(V, rng.standard_normal(V.shape) + 1j * rng.standard_normal(V.shape))
        Ds.append(D / np.linalg.norm(D, "fro"))
    an = sum(float(np.vdot(gs[x], Ds[x]).real) for x in range(4))
    eps = 1e-6
    Vp = [retract_stiefel(V + eps * D) for V, D in zip(Vs, Ds)]
    Vm = [retract_stiefel(V - eps * D) for V, D in zip(Vs, Ds)]
    pp = [stinespring_to_rk1(V) for V in Vp]; pm = [stinespring_to_rk1(V) for V in Vm]
    tp = word_tau_dual_general(G, [(1, pp[x][0][2]) for x in range(4)], fast=False)[0]
    tm = word_tau_dual_general(G, [(1, pm[x][0][2]) for x in range(4)], fast=False)[0]
    fd = (tp - tm) / (2 * eps)
    rel = abs(an - fd) / max(abs(an), abs(fd), 1e-12)
    return {"tau0_word": t0, "outcomes": [3, 3, 3, 7], "analytic": an, "fd": fd, "rel_err": rel}

def exact_controls_and_rank2():
    out = {}
    # 1. Hesse 4-MUB positive control (must give tau ~ 0 at G = I/3!)
    h_povms = [[(1.0, 1, HESSE[x][:, j]) for j in range(3)] for x in range(4)]
    tlb, tub, G, _, tw, _ = compute_tau_general(h_povms, max_rounds=14, fast=False)
    out["hesse_4mub_control"] = {"tau_lb": tlb, "tau_ub": tub, "tot_words": tw,
                                 "g_eigs": [float(x) for x in np.linalg.eigvalsh(G)]}
    # 2. Canonical Hesse-SIC-9 completions across Zauner phase phi in [0, pi/3]
    sic_sweep = []
    for k in range(7):
        phi = k * (math.pi / 18.0)
        s9 = [(w, 1, u) for w, u in make_wh_sic9(phi)]
        # Verify exact SIC pairwise overlaps == 1/4!
        ovs = [float(abs(np.vdot(s9[i][2], s9[j][2]))**2) for i in range(9) for j in range(i+1, 9)]
        assert max(abs(o - 0.25) for o in ovs) < 1e-12
        p = [h_povms[0], h_povms[1], h_povms[2], s9]
        tlb, tub, G, _, tw, _ = compute_tau_general(p, max_rounds=16, fast=False)
        sic_sweep.append({"phi": phi, "tau_lb": tlb, "tau_ub": tub, "tot_words": tw,
                          "g_eigs": [float(x) for x in np.linalg.eigvalsh(G)]})
    out["hesse3_plus_wh_sic9_sweep"] = sic_sweep

    # 3. Four Weyl-Heisenberg SIC-9 POVMs [9,9,9,9] (6561 words; exact lower bound via 250-word subset!)
    rng = np.random.default_rng(999)
    sic4_runs = []
    for s in range(4):
        p4 = [[(w, 1, u) for w, u in make_wh_sic9(0.0)]]
        for _ in range(3):
            U = retract_stiefel(rng.standard_normal((3, 3)) + 1j * rng.standard_normal((3, 3)))
            p4.append([(w, 1, U @ u) for w, u in make_wh_sic9(float(rng.uniform(0, math.pi/3)))])
        sub = [tuple(int(rng.integers(0, 9)) for _ in range(4)) for _ in range(250)]
        sub = list(dict.fromkeys(sub))
        tlb, _, G, _, tw, full = compute_tau_general(p4, max_rounds=12, fast=False, word_subset=sub)
        sic4_runs.append({"seed": s, "subset_words": len(sub), "tot_words": tw, "full_sweep": full,
                          "tau_lb_rigorous": tlb, "g_eigs": [float(x) for x in np.linalg.eigvalsh(G)]})
    out["four_sic9_9999_lb"] = sic4_runs

    # 4. Exact rank-2 non-projective mixtures!
    #    (a) {M0, M1, M2, E_r2} where E_r2 has 3 rank-2 effects E_j = (1/2)(I - |m_{3,j}><m_{3,j}|) (sum = I_3!)
    #    (b) {M0, M1, M2, E_mix} replacing ONLY 1 pair {m_{3,0}, m_{3,1}} by merged rank-2 effect I - |m_{3,2}><m_{3,2}|
    #    (c) {M0, M1, M2, E_sic9_r2} where E_a = (1/6)(I - |psi_a><psi_a|) (9 rank-2 Hesse-SIC-9 complements, sum = I_3!)
    #    (d) {M0, M1, M2, E_tet4_r2} where E_a = (3/8)(I - |t_a><t_a|) (4 rank-2 tetrahedron complements, sum = I_3!)
    #    (e) {M0, M1, M2, E_depol} depolarized M_3: (1-p)|m><m| + (p/3)I (rank-3 for all p>0 -> S_3 = 0!)
    #    (f) 4 random rotated rank-2 Hesse complements [3,3,3,3]
    r2_cases = []
    # (a)
    e_m3_r2 = [(0.5, 2, HESSE[3][:, j]) for j in range(3)]
    tlb, tub, G, _, tw, _ = compute_tau_general([h_povms[0], h_povms[1], h_povms[2], e_m3_r2], max_rounds=14, fast=False)
    r2_cases.append({"name": "hesse3_plus_m3_rank2_comp_3", "outcomes": [3,3,3,3], "ranks_x3": [2,2,2],
                     "tau_lb": tlb, "tau_ub": tub, "tot_words": tw, "g_eigs": [float(x) for x in np.linalg.eigvalsh(G)]})
    # (b) coarse-grained M_3: {P_0 + P_1 (rank-2, ker=m_{3,2}), P_2 (rank-1, vec=m_{3,2})}
    e_m3_cg = [(1.0, 2, HESSE[3][:, 2]), (1.0, 1, HESSE[3][:, 2])]
    tlb, tub, G, _, tw, _ = compute_tau_general([h_povms[0], h_povms[1], h_povms[2], e_m3_cg], max_rounds=14, fast=False)
    r2_cases.append({"name": "hesse3_plus_m3_coarse_2", "outcomes": [3,3,3,2], "ranks_x3": [2,1],
                     "tau_lb": tlb, "tau_ub": tub, "tot_words": tw, "g_eigs": [float(x) for x in np.linalg.eigvalsh(G)]})
    # (b2) partial rank-2 split on M_3: {0.5 P_0, 0.5 P_1, 0.5(P_0+P_1) [rk2, ker=m2], P_2} (sum = I_3!)
    e_m3_mix4 = [(0.5, 1, HESSE[3][:, 0]), (0.5, 1, HESSE[3][:, 1]),
                 (0.5, 2, HESSE[3][:, 2]), (1.0, 1, HESSE[3][:, 2])]
    tlb, tub, G, _, tw, _ = compute_tau_general([h_povms[0], h_povms[1], h_povms[2], e_m3_mix4], max_rounds=14, fast=False)
    r2_cases.append({"name": "hesse3_plus_m3_partial_rk2_4", "outcomes": [3,3,3,4], "ranks_x3": [1,1,2,1],
                     "tau_lb": tlb, "tau_ub": tub, "tot_words": tw, "g_eigs": [float(x) for x in np.linalg.eigvalsh(G)]})
    # (c) 9 rank-2 SIC-9 complements
    e_sic_r2 = [(1.0/6.0, 2, u) for _, u in make_wh_sic9(0.0)]
    tlb, tub, G, _, tw, _ = compute_tau_general([h_povms[0], h_povms[1], h_povms[2], e_sic_r2], max_rounds=14, fast=False)
    r2_cases.append({"name": "hesse3_plus_sic9_rank2_comp_9", "outcomes": [3,3,3,9], "ranks_x3": [2]*9,
                     "tau_lb": tlb, "tau_ub": tub, "tot_words": tw, "g_eigs": [float(x) for x in np.linalg.eigvalsh(G)]})
    # (d) 4 rank-2 tetrahedron complements
    V4 = make_titov4_seed(idx=0)
    e_tet_r2 = [(3.0/8.0, 2, V4[a].conj()/np.linalg.norm(V4[a])) for a in range(4)]
    tlb, tub, G, _, tw, _ = compute_tau_general([h_povms[0], h_povms[1], h_povms[2], e_tet_r2], max_rounds=14, fast=False)
    r2_cases.append({"name": "hesse3_plus_tet4_rank2_comp_4", "outcomes": [3,3,3,4], "ranks_x3": [2]*4,
                     "tau_lb": tlb, "tau_ub": tub, "tot_words": tw, "g_eigs": [float(x) for x in np.linalg.eigvalsh(G)]})
    # (e) depolarized M_3 (any p in (0, 1] gives rank-3 effects!)
    e_depol = [(1.0/3.0, 3, HESSE[3][:, j]) for j in range(3)]
    tlb, tub, G, _, tw, _ = compute_tau_general([h_povms[0], h_povms[1], h_povms[2], e_depol], max_rounds=14, fast=False)
    r2_cases.append({"name": "hesse3_plus_depolarized_rk3", "outcomes": [3,3,3,3], "ranks_x3": [3,3,3],
                     "tau_lb": tlb, "tau_ub": tub, "tot_words": tw, "g_eigs": [float(x) for x in np.linalg.eigvalsh(G)]})
    # (f) Random unitary rotated rank-2 partial mixtures (12 trials, including 4x[rk1,rk1,rk2,rk1])
    best_rand_r2 = 1e9
    rand_r2_vals = []
    for s in range(8):
        U = retract_stiefel(rng.standard_normal((3, 3)) + 1j * rng.standard_normal((3, 3)))
        ex = [(0.5, 1, U[:,0]), (0.5, 1, U[:,1]), (0.5, 2, U[:,2]), (1.0, 1, U[:,2])]
        tlb, tub, _, _, tw, _ = compute_tau_general([h_povms[0], h_povms[1], h_povms[2], ex], max_rounds=14, fast=False)
        rand_r2_vals.append({"seed": s, "tau_lb": tlb, "tau_ub": tub})
        best_rand_r2 = min(best_rand_r2, tlb)
    r2_cases.append({"name": "hesse3_plus_rand_partial_rk2_4_x8", "outcomes": [3,3,3,4], "ranks_x3": [1,1,2,1],
                     "min_tau_lb": best_rand_r2, "trials": rand_r2_vals})
    out["rank2_and_mixed_cases"] = r2_cases
    return out

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--workers", type=int, default=6)
    args = ap.parse_args()
    assert 1 <= args.workers <= 6
    t0 = time.time()
    print("[1/3] Running FD gradient check & Hesse/SIC/rank-2 exact controls...", flush=True)
    fd = fd_grad_check()
    print(f"  FD grad check [3,3,3,7]: an={fd['analytic']:.6e}, fd={fd['fd']:.6e}, rel_err={fd['rel_err']:.3e}", flush=True)
    assert fd["rel_err"] < 1e-3, f"FD grad check failed: {fd}"
    ctrl = exact_controls_and_rank2()
    print(f"  Hesse 4-MUB control: tau_lb={ctrl['hesse_4mub_control']['tau_lb']:.3e}", flush=True)
    assert ctrl["hesse_4mub_control"]["tau_ub"] < 1e-7

    # Build job table: 8 families x 6 restarts = 48 Stinespring Riemannian optimization runs!
    specs = [
        ("H3_free7",         [3,3,3,7], "hesse_plus_free",         0.05, 0.90, 45, 6),
        ("C_3337_free",      [3,3,3,7], "all_free",                0.05, 0.90, 45, 6),
        ("H3_free8",         [3,3,3,8], "hesse_plus_free",         0.05, 0.90, 40, 6),
        ("H3_sic9_rot",      [3,3,3,9], "hesse_plus_sic9_rot",     0.05, 0.90, 40, 6),
        ("H3_free9",         [3,3,3,9], "hesse_plus_free",         0.05, 0.90, 40, 6),
        ("C_3339_nearH",     [3,3,3,9], "all_free_near_hesse_sic9",0.05, 0.90, 40, 6),
        ("C_3339_free",      [3,3,3,9], "all_free",                0.05, 0.90, 40, 6),
        ("C_4449_tet_sic9",  [4,4,4,9], "tet4x3_plus_sic9",        0.05, 0.90, 30, 6),
    ]
    jobs = []
    seed = 6000
    for fam, outs, kind, wm, om, stp, nrep in specs:
        for _ in range(nrep):
            jobs.append((fam, seed, outs, kind, wm, om, stp))
            seed += 1

    print(f"[2/3] Launching {len(jobs)} Stinespring Riemannian subgradient restarts on {args.workers} cores...", flush=True)
    runs = []
    done = 0
    with ProcessPoolExecutor(max_workers=args.workers) as ex:
        for fut in as_completed([ex.submit(run_job, j) for j in jobs]):
            r = fut.result(); runs.append(r); done += 1
            if done % 8 == 0 or done == len(jobs):
                print(f"  [{done}/{len(jobs)}] {time.time()-t0:.1f}s last={r['fam']} tau_lb={r['tau_lb']:.5f} strict={r['strict_ok']}", flush=True)
    runs.sort(key=lambda r: (r["fam"], r["seed"]))

    # Summarize per family (keep full Vs ONLY for best run per family to keep JSON clean & small,
    # while keeping ALL scalar metrics for every single one of the 48 runs!)
    fam_summary = {}
    compact_runs = []
    for fam, outs, kind, wm, om, stp, nrep in specs:
        fr = [r for r in runs if r["fam"] == fam]
        strict_fr = [r for r in fr if r["strict_ok"]]
        soft_fr = [r for r in fr if r["soft_ok"]]
        best_all = min(fr, key=lambda r: r["tau_lb"])
        best_s = min(strict_fr, key=lambda r: r["tau_lb"]) if strict_fr else None
        fam_summary[fam] = {
            "outcomes": outs, "kind": kind, "restarts": len(fr),
            "strict_valid": len(strict_fr), "soft_valid": len(soft_fr),
            "w_min_req": wm, "ov_max_req": om,
            "best_strict_tau_lb": best_s["tau_lb"] if best_s else None,
            "best_strict_tau_ub": best_s["tau_ub_all"] if best_s else None,
            "best_strict_seed": best_s["seed"] if best_s else None,
            "best_strict_min_w": best_s["min_w"] if best_s else None,
            "best_strict_max_ov": best_s["max_ov"] if best_s else None,
            "best_strict_g_eigs": best_s["g_eigs"] if best_s else None,
            "best_any_tau_lb": best_all["tau_lb"],
            "best_any_seed": best_all["seed"],
            "max_comp_err": max(r["max_comp_err"] for r in fr),
            "best_Vs_real": (best_s or best_all)["Vs_real"],
            "best_Vs_imag": (best_s or best_all)["Vs_imag"],
        }
        for r in fr:
            cr = {k: v for k, v in r.items() if k not in ("Vs_real", "Vs_imag")}
            compact_runs.append(cr)

    payload = {
        "claim_label": "negative search",
        "elapsed_s": round(time.time() - t0, 2),
        "fd_grad_check": fd,
        "controls_and_rank2": ctrl,
        "total_restarts": len(runs),
        "total_strict_valid": sum(1 for r in runs if r["strict_ok"]),
        "total_soft_valid": sum(1 for r in runs if r["soft_ok"]),
        "viable_found": sum(1 for r in runs if r["strict_ok"] and r["tau_lb"] < 1e-4),
        "family_summary": fam_summary,
        "runs": compact_runs,
    }
    os.makedirs(os.path.dirname(OUT_PATH), exist_ok=True)
    with open(OUT_PATH, "w") as f:
        json.dump(payload, f, indent=2)
    print(f"[3/3] Wrote {OUT_PATH} ({os.path.getsize(OUT_PATH)/1024:.1f} KB) in {time.time()-t0:.1f}s")
    for fam, s in fam_summary.items():
        print(f"  {fam:18s} {str(s['outcomes']):12s} strict={s['strict_valid']}/{s['restarts']} best_strict={s['best_strict_tau_lb']:.6f} (any={s['best_any_tau_lb']:.6f})" if s["best_strict_tau_lb"] is not None
              else f"  {fam:18s} {str(s['outcomes']):12s} strict=0/{s['restarts']} best_any={s['best_any_tau_lb']:.6f}")

if __name__ == "__main__":
    main()
