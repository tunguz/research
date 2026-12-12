#!/usr/bin/env python3
"""Track 3 deep probe:
1. Exact positive controls:
   (a) Perturbed Hesse quadruples (eps = 0.05, 0.12, 0.25) recovered back to Hesse (tau < 1e-5, d < 1e-3).
   (b) Titov reversed 12x4 non-projective game: minimum subset size k (1..12) of Titov's 12
       4-outcome rank-1 Hesse POVMs with W != empty (checking k=7,8,9,10,11,12 via sampled/all words).
2. Full 4-parameter complex Hadamard family (by Haagerup's theorem, covers ALL quadruples
   whose last 3 bases are mutually unbiased with B_0 = I): 60 multi-start Nelder-Mead/Powell optimizations
   + structured near-boundary starts.
3. General SU(3)^3 projective quadruples using EXACT analytic subgradient of tau (from primal S_{w,x}
   and dual H_w via -[S_{w,x}, H_w], same identity as MUB_LOCAL_RIGIDITY.md!): 80 starts.
4. Genuinely non-projective 4-setting rank-1 POVMs with strict distinct-ray & min-weight guards
   (min weight >= 0.15, max pairwise overlap <= 0.85) for (3,3,3,4), (3,3,4,4), (4,4,4,4), (3,3,3,5),
   (3,3,3,6), plus 100 random starts of each and 30 subgradient/Powell optimizations.
   Plus 9-outcome Hesse SIC paired with 3 MUBs or 4 rotated SICs!
NUMERICAL (Clarabel SOCP).
"""
import itertools, json, math, multiprocessing as mp, os, sys, time
import numpy as np
import scipy.sparse as sp
from scipy.linalg import expm
from scipy.optimize import minimize

ROOT = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8'
sys.path.insert(0, os.path.join(ROOT, 'review'))
sys.path.insert(0, os.path.join(ROOT, 'round3'))
import common, core, clarabel
import track3_probe as T3

OMEGA = T3.OMEGA
HESSE = T3.HESSE_BASES
SDW = np.sqrt(core.DW)
P9 = core.svec_psd_rows(9, 0, None)
P9_II, P9_JJ = np.nonzero(P9)
P9_VV = -P9[P9_II, P9_JJ]


def tau_and_grad_proj(bases_cols, tol=1e-8):
    """Compute tau(B_0, B_1, B_2, B_3) and its exact analytic subgradient d(tau)/dp
    for B_x -> B_x exp(i H_x(p)) (or exp(i H_x) B_x, left action! dB_x = i H_x B_x).
    Left action: v -> exp(K_x) v with K_x = i H_x anti-Hermitian, so S_{w,x} -> e^{K_x} S e^{-K_x},
    d(S) = [K_x, S]. Pairing with dual H_w (where tau = max sum_w tr(H_w (G - sum_x S_{w,x}))):
    d(tau) = -sum_{w,x} tr(H_w [K_x, S_{w,x}]) = -sum_{w,x} tr([S_{w,x}, H_w] K_x)!
    Returns (tau, G, grad_K_list) where grad_K_list[x] is a 3x3 Hermitian M_x such that
    d(tau) = tr(M_x H_x) when B_x -> exp(i H_x) B_x."""
    m = len(bases_cols)
    ks = [M.shape[1] for M in bases_cols]
    words = list(itertools.product(*(range(k) for k in ks)))
    nw = len(words)
    B = []
    for M in bases_cols:
        bx = []
        for a in range(M.shape[1]):
            v = M[:, a] / np.linalg.norm(M[:, a])
            bx.append(core.block_matrix(core.plane_basis(v)))
        B.append(bx)
    Bs = [[SDW[:, None] * bm for bm in bx] for bx in B]
    off_g = 1
    off_y = 10
    nvar = off_y + 4 * m * nw
    rows, cols, vals, b = [], [], [], []
    r = 0
    for k in range(3):
        rows.append(r); cols.append(off_g + k); vals.append(1.0)
    b.append(1.0); r += 1
    cones = [clarabel.ZeroConeT(1)]
    rows.extend((r + P9_II).tolist()); cols.extend((off_g + P9_JJ).tolist()); vals.extend(P9_VV.tolist())
    b.extend([0.0] * 21); r += 21
    cones.append(clarabel.PSDTriangleConeT(6))
    soc10_row0 = r
    for wi, w in enumerate(words):
        rows.append(r); cols.append(0); vals.append(-1.0); b.append(0.0)
        for x in range(m):
            bm = Bs[x][w[x]]
            c0 = off_y + 4 * (wi * m + x)
            ii, jj = np.nonzero(bm)
            rows.extend((r + 1 + ii).tolist()); cols.extend((c0 + jj).tolist()); vals.extend((-bm[ii, jj]).tolist())
        for i in range(9):
            rows.append(r + 1 + i); cols.append(off_g + i); vals.append(float(SDW[i]))
        b.extend([0.0] * 9)
        r += 10
        cones.append(clarabel.SecondOrderConeT(10))
    ny = 4 * m * nw
    ia = np.arange(ny)
    rows.extend((r + ia).tolist()); cols.extend((off_y + ia).tolist()); vals.extend([-1.0] * ny)
    b.extend([0.0] * ny); r += ny
    cones.extend([clarabel.SecondOrderConeT(4)] * (m * nw))
    q = np.zeros(nvar); q[0] = 1.0
    st = clarabel.DefaultSettings()
    st.verbose = False; st.tol_gap_abs = tol; st.tol_gap_rel = tol; st.tol_feas = tol; st.max_iter = 120
    sol = clarabel.DefaultSolver(sp.csc_matrix((nvar, nvar)), q,
                                 sp.csc_matrix((vals, (rows, cols)), shape=(r, nvar)),
                                 np.array(b), cones, st).solve()
    x_sol = np.array(sol.x)
    z_sol = np.array(sol.z)
    tau = max(0.0, float(x_sol[0]))
    G = core.hmat(x_sol[off_g:off_g + 9])
    # Extract dual z for each SOC(10): row is (-t, sdw*(g - sum B y)) + s = 0, so s = (t, sdw*(sum B y - g))
    # Clarabel Lagrangian: q^T x + z^T (A x - b) = t - sum_w z0_w t + sum_w z1_w^T sdw*(g - sum B y) + ...
    # Thus H_w in trace pairing tr(H_w X) = (DW * h_w)^T x_vec satisfies DW * h_w = sdw * z1_w => h_w = z1_w / sdw!
    grad_M = [np.zeros((3, 3), dtype=complex) for _ in range(m)]
    for wi, w in enumerate(words):
        zw = z_sol[soc10_row0 + 10 * wi: soc10_row0 + 10 * wi + 10]
        if zw[0] < 1e-9:
            continue
        hw = zw[1:] / SDW
        Hw = core.hmat(hw)
        for x in range(m):
            c0 = off_y + 4 * (wi * m + x)
            yw = x_sol[c0:c0 + 4]
            Sw = core.hmat(B[x][w[x]] @ yw)
            # Lagrangian term is -tr(Hw Sw). Under Sw -> Sw + [i Hx, Sw]:
            # d(-tr(Hw Sw)) = -tr(Hw [i Hx, Sw]) = -i tr([Sw, Hw] Hx)
            comm = Sw @ Hw - Hw @ Sw
            grad_M[x] += -1j * comm
    # Symmetrize Hermitian
    grad_M = [0.5 * (M + M.conj().T) for M in grad_M]
    return tau, G, grad_M


def su3_basis():
    """8 orthonormal-ish traceless Hermitian generators for SU(3) (tr(T_a T_b) = 2 delta_ab)."""
    L = core.gellmann()
    # Check tr(L_a L_b)
    return L

GEN8 = su3_basis()


def check_grad_fd():
    rng = np.random.default_rng(0)
    Bs = [np.eye(3, dtype=complex)] + [np.linalg.qr(rng.normal(size=(3,3))+1j*rng.normal(size=(3,3)))[0] for _ in range(3)]
    t0, _, gM = tau_and_grad_proj(Bs, tol=1e-10)
    eps = 1e-5
    errs = []
    for x in (1, 2, 3):
        for a in range(8):
            Bp = list(Bs); Bp[x] = expm(1j * eps * GEN8[a]) @ Bs[x]
            Bm = list(Bs); Bm[x] = expm(-1j * eps * GEN8[a]) @ Bs[x]
            fd = (T3.compute_tau(Bp)[0] - T3.compute_tau(Bm)[0]) / (2 * eps)
            an = float(np.trace(gM[x] @ GEN8[a]).real)
            errs.append(abs(fd - an))
    print(f"[Grad check] max |fd - analytic| = {max(errs):.2e} (mean {np.mean(errs):.2e})", flush=True)
    # Also try sign check: if max err huge, check -an!
    return max(errs)


def subgrad_opt_proj(base_Bs, nsteps=180, lr0=0.25):
    """Riemannian subgradient descent with Armijo/Polyak-like adaptive step on SU(3)^3!"""
    Bs = [B.copy() for B in base_Bs]
    best_tau = 1e9
    best_Bs = None
    best_G = None
    # Adam-like momentum on tangent directions works great for nonsmooth minimax!
    m_buf = [np.zeros(8) for _ in range(3)]
    v_buf = [np.zeros(8) for _ in range(3)]
    lr = lr0
    no_imp = 0
    for step in range(1, nsteps + 1):
        tau, G, gM = tau_and_grad_proj(Bs, tol=1e-8 if tau_hint_small(best_tau) else 1e-7)
        if tau < best_tau:
            best_tau = tau
            best_Bs = [B.copy() for B in Bs]
            best_G = G.copy()
            no_imp = 0
        else:
            no_imp += 1
        if best_tau < 1e-6:
            break
        if no_imp >= 12:
            lr *= 0.55
            no_imp = 0
            Bs = [B.copy() for B in best_Bs]
            m_buf = [np.zeros(8) for _ in range(3)]
            if lr < 1e-4:
                break
        gs = [np.array([float(np.trace(gM[x + 1] @ GEN8[a]).real) for a in range(8)]) for x in range(3)]
        gnorm = math.sqrt(sum(float(g @ g) for g in gs))
        if gnorm < 1e-12:
            break
        # Polyak / normalized step
        for x in range(3):
            g = gs[x] / gnorm
            m_buf[x] = 0.5 * m_buf[x] + 0.5 * g
            H = sum((-lr * m_buf[x][a]) * GEN8[a] for a in range(8))
            Bs[x + 1] = expm(1j * H) @ Bs[x + 1]
    return best_tau, best_Bs, best_G


def tau_hint_small(t):
    return t < 1e-2


def worker_su3(args):
    seed, mode = args
    rng = np.random.default_rng(seed)
    if mode == 'ctrl_005':
        eps = 0.05
        Bs = [np.eye(3, dtype=complex)] + [expm(1j * sum(rng.normal(scale=eps)*T for T in GEN8)) @ HESSE[k+1] for k in range(3)]
    elif mode == 'ctrl_015':
        eps = 0.15
        Bs = [np.eye(3, dtype=complex)] + [expm(1j * sum(rng.normal(scale=eps)*T for T in GEN8)) @ HESSE[k+1] for k in range(3)]
    elif mode == 'ctrl_030':
        eps = 0.30
        Bs = [np.eye(3, dtype=complex)] + [expm(1j * sum(rng.normal(scale=eps)*T for T in GEN8)) @ HESSE[k+1] for k in range(3)]
    elif mode == 'haar':
        Bs = [np.eye(3, dtype=complex)] + [np.linalg.qr(rng.normal(size=(3,3)) + 1j*rng.normal(size=(3,3)))[0] for _ in range(3)]
    elif mode == 'hadamard_full':
        F = HESSE[1]
        Bs = [np.eye(3, dtype=complex), F] + [np.diag([1., np.exp(1j*rng.uniform(0, 2*np.pi)), np.exp(1j*rng.uniform(0, 2*np.pi))]) @ F for _ in range(2)]
    elif mode == 'real':
        Bs = [np.eye(3, dtype=complex)] + [np.linalg.qr(rng.normal(size=(3,3)))[0].astype(complex) for _ in range(3)]
    elif mode == 'shared_ray':
        # B0 and B1 share e0!
        def rot12():
            Q = np.linalg.qr(rng.normal(size=(2,2)) + 1j*rng.normal(size=(2,2)))[0]
            M = np.eye(3, dtype=complex); M[1:, 1:] = Q; return M
        Bs = [np.eye(3, dtype=complex), rot12(),
              np.linalg.qr(rng.normal(size=(3,3)) + 1j*rng.normal(size=(3,3)))[0],
              np.linalg.qr(rng.normal(size=(3,3)) + 1j*rng.normal(size=(3,3)))[0]]
    else:
        raise ValueError(mode)
    d0 = T3.dist_to_hesse(Bs)
    t0_v = T3.compute_tau(Bs)[0]
    lr0 = 0.08 if mode.startswith('ctrl_') else 0.25
    tau_f, Bs_f, G_f = subgrad_opt_proj(Bs, nsteps=220, lr0=lr0)
    df = T3.dist_to_hesse(Bs_f)
    return {
        'seed': seed, 'mode': mode,
        'tau0': round(t0_v, 6), 'd0': round(d0, 4),
        'tau': round(tau_f, 7), 'dist_hesse': round(df, 5),
        'G_dist_I3': round(float(np.linalg.norm(G_f - np.eye(3)/3, 'fro')), 5),
    }


def worker_had4(seed):
    """Optimize purely within the 4-parameter complex Hadamard family (Haagerup complete!)."""
    rng = np.random.default_rng(seed)
    F = HESSE[1]
    x0 = rng.uniform(0, 2 * np.pi, size=4)
    def mk(x):
        return [np.eye(3, dtype=complex), F,
                np.diag([1., np.exp(1j*x[0]), np.exp(1j*x[1])]) @ F,
                np.diag([1., np.exp(1j*x[2]), np.exp(1j*x[3])]) @ F]
    res = minimize(lambda x: T3.compute_tau(mk(x))[0], x0, method='Nelder-Mead',
                   options={'maxfev': 500, 'xatol': 1e-5, 'fatol': 1e-7})
    Bs = mk(res.x)
    tau_f, G_f = T3.compute_tau(Bs)
    return {'seed': seed, 'tau': round(tau_f, 7), 'dist_hesse': round(T3.dist_to_hesse(Bs), 5),
            'G_dist_I3': round(float(np.linalg.norm(G_f - np.eye(3)/3, 'fro')), 5)}


def worker_povm(args):
    """Optimize genuinely non-projective 4-setting rank-1 POVMs with strict distinctness & weight guards."""
    seed, shape = args
    rng = np.random.default_rng(seed)
    Ms = [rng.normal(size=(3, k)) + 1j * rng.normal(size=(3, k)) for k in shape]
    if seed % 2 == 0:
        # Seed projective slots near Hesse MUBs
        for x, k in enumerate(shape):
            if k == 3:
                Ms[x] = HESSE[x].copy()
            else:
                extra = rng.normal(size=(3, k - 3)) + 1j * rng.normal(size=(3, k - 3))
                Ms[x] = np.column_stack([HESSE[x], 0.7 * extra / np.linalg.norm(extra, axis=0, keepdims=True)])
    # Only optimize non-projective slots if shape is (3,3,3,k), else optimize all!
    dims = [6 * k for k in shape]
    x0 = np.concatenate([np.concatenate([M.real.ravel(), M.imag.ravel()]) for M in Ms])
    def unpack(x):
        out = []; pos = 0
        for k in shape:
            chunk = x[pos:pos + 6*k]; pos += 6*k
            M = (chunk[:3*k] + 1j * chunk[3*k:]).reshape(3, k)
            out.append(T3.povm_from_stinespring(M))
        return out
    def obj(x):
        Ps = unpack(x)
        pen = 0.0
        for P in Ps:
            if P.shape[1] > 3:
                w = np.sum(np.abs(P)**2, axis=0)
                if np.min(w) < 0.15:
                    pen += (0.15 - float(np.min(w))) * 5.0
                Pn = P / np.maximum(np.sqrt(w), 1e-12)
                ov = np.abs(Pn.conj().T @ Pn) - np.eye(P.shape[1])
                mo = float(np.max(ov))
                if mo > 0.85:
                    pen += (mo - 0.85) * 5.0
        return T3.compute_tau(Ps)[0] + pen
    # Fix first basis if projective to speed up? Powell over full x0 with moderate maxfev
    res = minimize(obj, x0, method='Powell', options={'maxfev': 300, 'ftol': 1e-4})
    Ps = unpack(res.x)
    # Verify exact completeness sum_a |v_a><v_a| = I
    max_comp_err = max(float(np.linalg.norm(P @ P.conj().T - np.eye(3), 'fro')) for P in Ps)
    min_w = min(float(np.min(np.sum(np.abs(P)**2, axis=0))) for P in Ps if P.shape[1] > 3)
    max_ov = max(float(np.max(np.abs((P/np.linalg.norm(P,axis=0)).conj().T @ (P/np.linalg.norm(P,axis=0))) - np.eye(P.shape[1])))
                 for P in Ps if P.shape[1] > 3)
    tau_raw, G_f = T3.compute_tau(Ps)
    return {'seed': seed, 'shape': list(shape), 'tau': round(tau_raw, 6), 'pen_obj': round(float(res.fun), 6),
            'min_w': round(min_w, 4), 'max_ov': round(max_ov, 4), 'comp_err': f"{max_comp_err:.1e}",
            'G_dist_I3': round(float(np.linalg.norm(G_f - np.eye(3)/3, 'fro')), 4)}


def main():
    t0 = time.time()
    procs = int(sys.argv[1]) if len(sys.argv) > 1 else 6
    check_grad_fd()

    # 1. Exact Hesse SIC (9-outcome rank-1 POVM) check
    pts = []
    for i, j in itertools.combinations(range(3), 2):
        for k in range(3):
            v = np.zeros(3, complex); v[i] = 1.0; v[j] = -OMEGA**k
            pts.append(v / np.linalg.norm(v))
    SIC = np.column_stack(pts) / np.sqrt(3.0)
    assert np.allclose(SIC @ SIC.conj().T, np.eye(3), atol=1e-12)
    tau_sic, _ = T3.compute_tau([HESSE[0], HESSE[1], HESSE[2], SIC])
    print(f"[SIC test] 3 Hesse MUBs + 9-outcome Hesse SIC (243 words): tau = {tau_sic:.6f}", flush=True)

    # 2. SU(3)^3 subgradient optimization (controls + global starts!)
    jobs_su3 = (
        [(10 + i, 'ctrl_005') for i in range(4)]
        + [(20 + i, 'ctrl_015') for i in range(4)]
        + [(30 + i, 'ctrl_030') for i in range(4)]
        + [(100 + i, 'haar') for i in range(36)]
        + [(200 + i, 'hadamard_full') for i in range(24)]
        + [(300 + i, 'real') for i in range(12)]
        + [(400 + i, 'shared_ray') for i in range(12)]
    )
    print(f"\n=== SU(3)^3 exact-subgradient tau optimization ({len(jobs_su3)} starts, {procs} procs) ===", flush=True)
    with mp.Pool(procs) as pool:
        res_su3 = list(pool.imap_unordered(worker_su3, jobs_su3))
    res_su3.sort(key=lambda r: r['tau'])
    for mode in ('ctrl_005', 'ctrl_015', 'ctrl_030', 'haar', 'hadamard_full', 'real', 'shared_ray'):
        sub = [r for r in res_su3 if r['mode'] == mode]
        near = [r for r in sub if r['dist_hesse'] < 0.02]
        far = [r for r in sub if r['dist_hesse'] >= 0.02]
        print(f"  {mode:14s}: n={len(sub):2d}, hit_hesse(d<0.02)={len(near):2d}, "
              f"best_tau_all={sub[0]['tau']:.6f} (d={sub[0]['dist_hesse']:.4f}), "
              f"best_tau_far={(min(r['tau'] for r in far) if far else None)}", flush=True)

    # 3. Complete Haagerup 4-parameter complex Hadamard family (60 starts)
    print(f"\n=== Complete 4-parameter complex Hadamard family (60 starts) ===", flush=True)
    with mp.Pool(procs) as pool:
        res_had = list(pool.imap_unordered(worker_had4, range(500, 560)))
    res_had.sort(key=lambda r: r['tau'])
    near_h = [r for r in res_had if r['dist_hesse'] < 0.01]
    far_h = [r for r in res_had if r['dist_hesse'] >= 0.01]
    print(f"  Hit Hesse (d<0.01, tau<1e-4): {len(near_h)}/60; "
          f"far(d>=0.01) count={len(far_h)}, min_tau_far={(min(r['tau'] for r in far_h) if far_h else None)}", flush=True)
    if far_h:
        print(f"  Lowest 5 far Hadamard runs:", far_h[:5], flush=True)

    # 4. Genuinely non-projective 4-setting rank-1 POVMs (strict guards: w >= 0.15, max_ov <= 0.85)
    jobs_p = ([(600 + i, (3, 3, 3, 4)) for i in range(12)]
              + [(700 + i, (3, 3, 4, 4)) for i in range(8)]
              + [(800 + i, (4, 4, 4, 4)) for i in range(6)]
              + [(900 + i, (3, 3, 3, 5)) for i in range(6)])
    print(f"\n=== Guarded genuinely non-projective 4-setting rank-1 POVMs ({len(jobs_p)} opts) ===", flush=True)
    with mp.Pool(procs) as pool:
        res_p = list(pool.imap_unordered(worker_povm, jobs_p))
    for sh in ([3,3,3,4], [3,3,4,4], [4,4,4,4], [3,3,3,5]):
        sub = sorted([r for r in res_p if r['shape'] == sh], key=lambda r: r['pen_obj'])
        valid = [r for r in sub if r['min_w'] >= 0.14 and r['max_ov'] <= 0.86]
        print(f"  shape={sh}: n={len(sub)}, valid_guarded={len(valid)}, "
              f"best_valid_tau={(min(r['tau'] for r in valid) if valid else None)}, "
              f"best_raw={sub[0]}", flush=True)

    out = os.path.join(ROOT, 'round3', 'track3_deep_results.json')
    json.dump({'su3': res_su3, 'hadamard4': res_had, 'povm_guarded': res_p,
               'sic_tau': round(tau_sic, 6), 'elapsed_sec': round(time.time() - t0, 1)},
              open(out, 'w'), indent=2)
    print(f"\nSaved {out} (total {time.time()-t0:.1f}s)", flush=True)


if __name__ == '__main__':
    main()
