#!/usr/bin/env python3
"""Exact Riemannian subgradient optimizer for genuinely non-projective 4-setting
rank-one POVMs in C^3 (and R^3) on the Stinespring/Stiefel manifold {P_x : P_x P_x^* = I_3}.

Parametrization: P_x -> P_x exp(A_x) with A_x skew-Hermitian (complex) or skew-symmetric (real).
Maintains exact completeness P_x P_x^* = I_3 to ~1e-15 automatically (with periodic polar cleanup).

Exact analytic subgradient of tau = min_{G>=0, Tr G=1, S_{w,x} in PSD(u_{x,w_x}^perp)} max_w ||G - sum_x S_{w,x}||_F:
  d(tau) = sum_{x,a} Re < g_{x,a}, dv_{x,a} >
  where g_{x,a} = (2 / ||v_{x,a}||^2) * sum_{w: w_x = a} S_{w,x} H_w v_{x,a},
  and on the tangent space dP_x = P_x A_x:
    grad_{A_x} tau = 0.5 * (P_x^* G_x - G_x^* P_x)  (skew-Hermitian!).
Validated directly against central finite differences before optimization!
"""
import itertools, json, math, multiprocessing as mp, os, sys, time
import numpy as np
import scipy.sparse as sp
from scipy.linalg import expm
import clarabel

OMEGA = np.exp(2j * np.pi / 3)
ROOTS = [1.0 + 0j, OMEGA, OMEGA**2]
HESSE = [np.eye(3, dtype=complex)] + [
    np.array([[1., ROOTS[j], ROOTS[(b - j) % 3]] for j in range(3)], dtype=complex).T / np.sqrt(3)
    for b in range(3)
]

DW = np.array([1., 1., 1., 2., 2., 2., 2., 2., 2.])
SDW = np.sqrt(DW)

def hmat(v):
    H = np.zeros((3, 3), dtype=complex)
    H[0,0], H[1,1], H[2,2] = v[0], v[1], v[2]
    H[0,1] = v[3] + 1j*v[4]; H[1,0] = v[3] - 1j*v[4]
    H[0,2] = v[5] + 1j*v[6]; H[2,0] = v[5] - 1j*v[6]
    H[1,2] = v[7] + 1j*v[8]; H[2,1] = v[7] - 1j*v[8]
    return H

def hvec(H):
    return np.array([
        H[0,0].real, H[1,1].real, H[2,2].real,
        H[0,1].real, H[0,1].imag,
        H[0,2].real, H[0,2].imag,
        H[1,2].real, H[1,2].imag,
    ], dtype=float)

def plane_basis(v):
    v = v / np.linalg.norm(v)
    piv = int(np.argmax(np.abs(v)))
    cols = []
    for i in range(3):
        if i == piv: continue
        w = np.zeros(3, dtype=complex)
        w[i] = np.conj(v[piv]); w[piv] = -np.conj(v[i])
        cols.append(w)
    u0 = cols[0] / np.linalg.norm(cols[0])
    u1 = cols[1] - np.vdot(u0, cols[1]) * u0
    u1 /= np.linalg.norm(u1)
    return np.column_stack([u0, u1])

def block_matrix(U):
    """Map y = (y0, y1, y2, y3) in SOC(4) -> 9-vec of U [[(y0+y1)/2, (y2+i y3)/2], [(y2-i y3)/2, (y0-y1)/2]] U^*."""
    u0, u1 = U[:, 0], U[:, 1]
    E0 = 0.5 * (np.outer(u0, u0.conj()) + np.outer(u1, u1.conj()))
    E1 = 0.5 * (np.outer(u0, u0.conj()) - np.outer(u1, u1.conj()))
    E2 = 0.5 * (np.outer(u0, u1.conj()) + np.outer(u1, u0.conj()))
    E3 = 0.5j * (np.outer(u0, u1.conj()) - np.outer(u1, u0.conj()))
    return np.column_stack([hvec(E0), hvec(E1), hvec(E2), hvec(E3)])

P9 = np.column_stack([
    [np.block([[hmat(np.eye(9)[k]).real, -hmat(np.eye(9)[k]).imag],
               [hmat(np.eye(9)[k]).imag, hmat(np.eye(9)[k]).real]])[i, j] * (1. if i == j else math.sqrt(2.))
     for j in range(6) for i in range(j + 1)]
    for k in range(9)
])
P9_II, P9_JJ = np.nonzero(P9)
P9_VV = -P9[P9_II, P9_JJ]

def polar_retract(M):
    U, _, Vt = np.linalg.svd(M, full_matrices=False)
    return U @ Vt

def tau_and_grad_povm(Ps, tol=1e-8):
    """Compute tau(P_0..P_{m-1}), optimal G, and Euclidean column gradient G_list[x] (3 x k_x)
    such that d(tau) = sum_x Re Tr(G_list[x]^* dP_x)."""
    m = len(Ps)
    ks = [P.shape[1] for P in Ps]
    words = list(itertools.product(*(range(k) for k in ks)))
    nw = len(words)
    B = [[block_matrix(plane_basis(P[:, a])) for a in range(P.shape[1])] for P in Ps]
    Bs = [[SDW[:, None] * bm for bm in bx] for bx in B]
    off_g = 1
    off_y = 10
    nvar = off_y + 4 * m * nw
    ri, cj, vv, bl = [], [], [], []
    r = 0
    for k in range(3):
        ri.append(r); cj.append(off_g + k); vv.append(1.0)
    bl.append(1.0); r += 1
    cones = [clarabel.ZeroConeT(1)]
    ri.extend((r + P9_II).tolist()); cj.extend((off_g + P9_JJ).tolist()); vv.extend(P9_VV.tolist())
    bl.extend([0.0] * 21); r += 21
    cones.append(clarabel.PSDTriangleConeT(6))
    soc10_r0 = r
    for wi, w in enumerate(words):
        ri.append(r); cj.append(0); vv.append(-1.0); bl.append(0.0)
        for x in range(m):
            bm = Bs[x][w[x]]
            c0 = off_y + 4 * (wi * m + x)
            ii, jj = np.nonzero(bm)
            ri.extend((r + 1 + ii).tolist()); cj.extend((c0 + jj).tolist()); vv.extend((-bm[ii, jj]).tolist())
        for i in range(9):
            ri.append(r + 1 + i); cj.append(off_g + i); vv.append(float(SDW[i]))
        bl.extend([0.0] * 9); r += 10
        cones.append(clarabel.SecondOrderConeT(10))
    ny = 4 * m * nw
    ia = np.arange(ny)
    ri.extend((r + ia).tolist()); cj.extend((off_y + ia).tolist()); vv.extend([-1.0] * ny)
    bl.extend([0.0] * ny); r += ny
    cones.extend([clarabel.SecondOrderConeT(4)] * (m * nw))
    q = np.zeros(nvar); q[0] = 1.0
    st = clarabel.DefaultSettings()
    st.verbose = False; st.tol_gap_abs = tol; st.tol_gap_rel = tol; st.tol_feas = tol; st.max_iter = 120
    sol = clarabel.DefaultSolver(
        sp.csc_matrix((nvar, nvar)), q,
        sp.csc_matrix((vv, (ri, cj)), shape=(r, nvar)),
        np.array(bl), cones, st
    ).solve()
    xsol = np.array(sol.x)
    zsol = np.array(sol.z)
    tau = max(0.0, float(xsol[0]))
    G = hmat(xsol[off_g:off_g + 9])

    # Accumulate M_{x,a} = sum_{w: w_x = a} S_{w,x} H_w
    M_acc = [[np.zeros((3, 3), dtype=complex) for _ in range(ks[x])] for x in range(m)]
    for wi, w in enumerate(words):
        zw = zsol[soc10_r0 + 10 * wi: soc10_r0 + 10 * wi + 10]
        if zw[0] < 1e-10:
            continue
        Hw = hmat(zw[1:] / SDW)
        for x in range(m):
            c0 = off_y + 4 * (wi * m + x)
            Sw = hmat(B[x][w[x]] @ xsol[c0:c0 + 4])
            M_acc[x][w[x]] += Sw @ Hw

    G_list = [np.zeros_like(P, dtype=complex) for P in Ps]
    for x in range(m):
        for a in range(ks[x]):
            v = Ps[x][:, a]
            nv2 = float(np.vdot(v, v).real)
            if nv2 > 1e-14:
                # d(-Tr(Hw Sw)) = +2 Re(v^* Hw Sw dv) / ||v||^2 = Re < (2/||v||^2) Sw Hw v, dv >
                G_list[x][:, a] = (2.0 / nv2) * (M_acc[x][a] @ v)
    return tau, G, G_list

def penalty_and_grad(Ps, w_min, ov_max, pen_w=3.0):
    """Smooth quadratic hinge barrier on weights w_{x,a} >= w_min and pairwise |<u_a, u_b>|^2 <= ov_max^2."""
    val = 0.0
    G_pen = [np.zeros_like(P, dtype=complex) for P in Ps]
    ov2_max = ov_max * ov_max
    for x, P in enumerate(Ps):
        k = P.shape[1]
        if k <= 3:
            continue
        ws = np.sum(np.abs(P) ** 2, axis=0)
        for a in range(k):
            if ws[a] < w_min:
                diff = w_min - ws[a]
                val += pen_w * diff * diff
                # d(diff^2) = -2 diff * d(v^* v) = Re < -4 diff v, dv >
                G_pen[x][:, a] += (-4.0 * pen_w * diff) * P[:, a]
        for a in range(k):
            va = P[:, a]; na2 = max(ws[a], 1e-12)
            for b in range(a + 1, k):
                vb = P[:, b]; nb2 = max(ws[b], 1e-12)
                ip = np.vdot(va, vb)  # va^* vb
                ov2 = float((ip * ip.conj()).real) / (na2 * nb2)
                if ov2 > ov2_max:
                    diff = ov2 - ov2_max
                    val += pen_w * diff * diff
                    # d(ov2) = 2 Re(ip^* (dva^* vb + va^* dvb))/(na2*nb2) - ov2*(d(na2)/na2 + d(nb2)/nb2)
                    # Note Re(ip^* dva^* vb) = Re(dva^* (ip^* vb)) = Re < ip^* vb, dva >
                    # Wait ip = va^* vb => (ip^* dva^* vb)^* = ip vb^* dva => Re < ip^* vb, dva >?
                    # Check: <c, dva> = c^* dva = (ip vb^*) dva = ip (vb^* dva), real part = Re(ip^* dva^* vb)! YES!
                    fac = 2.0 * pen_w * diff
                    G_pen[x][:, a] += fac * (2.0 * (ip.conj() * vb) / (na2 * nb2) - 2.0 * ov2 * va / na2)
                    G_pen[x][:, b] += fac * (2.0 * (ip * va) / (na2 * nb2) - 2.0 * ov2 * vb / nb2)
    return val, G_pen

def check_fd():
    rng = np.random.default_rng(42)
    Ps = [polar_retract(rng.normal(size=(3, k)) + 1j * rng.normal(size=(3, k))) for k in (3, 3, 3, 4)]
    t0, _, G_tau = tau_and_grad_povm(Ps, tol=1e-11)
    p0, G_pen = penalty_and_grad(Ps, w_min=0.9, ov_max=0.3, pen_w=2.0)  # force active barriers
    eps = 1e-5
    errs_tau, errs_pen = [], []
    for _ in range(12):
        x = int(rng.integers(0, 4))
        k = Ps[x].shape[1]
        M = rng.normal(size=(k, k)) + 1j * rng.normal(size=(k, k))
        A = 0.5 * (M - M.conj().T)
        A /= np.linalg.norm(A, 'fro')
        Pp = list(Ps); Pp[x] = Ps[x] @ expm(eps * A)
        Pm = list(Ps); Pm[x] = Ps[x] @ expm(-eps * A)
        tp, _, _ = tau_and_grad_povm(Pp, tol=1e-11)
        tm, _, _ = tau_and_grad_povm(Pm, tol=1e-11)
        fd_t = (tp - tm) / (2 * eps)
        gradA = 0.5 * (Ps[x].conj().T @ G_tau[x] - G_tau[x].conj().T @ Ps[x])
        # inner product Re Tr(gradA^* A) = -Re Tr(gradA A) since gradA skew-Herm!
        an_t = float(np.trace(gradA.conj().T @ A).real)
        errs_tau.append(abs(fd_t - an_t))
        pp, _ = penalty_and_grad(Pp, 0.9, 0.3, 2.0)
        pm, _ = penalty_and_grad(Pm, 0.9, 0.3, 2.0)
        fd_p = (pp - pm) / (2 * eps)
        gradAp = 0.5 * (Ps[x].conj().T @ G_pen[x] - G_pen[x].conj().T @ Ps[x])
        an_p = float(np.trace(gradAp.conj().T @ A).real)
        errs_pen.append(abs(fd_p - an_p))
    print(f"[FD Check] tau: max_err={max(errs_tau):.2e} (mean {np.mean(errs_tau):.2e}) | "
          f"pen: max_err={max(errs_pen):.2e} (mean {np.mean(errs_pen):.2e})", flush=True)
    assert max(errs_tau) < 5e-5 and max(errs_pen) < 1e-6, "FD check failed!"
    return max(errs_tau), max(errs_pen)

def povm_stats(Ps):
    comp = max(float(np.linalg.norm(P @ P.conj().T - np.eye(3), 'fro')) for P in Ps)
    ws = [float(np.min(np.sum(np.abs(P)**2, axis=0))) for P in Ps if P.shape[1] > 3]
    ovs = []
    for P in Ps:
        if P.shape[1] > 3:
            Pn = P / np.maximum(np.linalg.norm(P, axis=0, keepdims=True), 1e-12)
            O = np.abs(Pn.conj().T @ Pn) - np.eye(P.shape[1])
            ovs.append(float(np.max(O)))
    return (min(ws) if ws else 1.0), (max(ovs) if ovs else 0.0), comp

def optimize_one(args):
    seed, shape, mode, real_only, w_min, ov_max, nsteps = args
    rng = np.random.default_rng(seed)
    Ps = []
    for x, k in enumerate(shape):
        if mode == 'near_hesse' and not real_only:
            if k == 3:
                M = HESSE[x] + 0.08 * (rng.normal(size=(3,3)) + 1j*rng.normal(size=(3,3)))
            else:
                # Split last ray / add generic extra rays near Hesse
                extra = rng.normal(size=(3, k - 3)) + 1j * rng.normal(size=(3, k - 3))
                extra /= np.linalg.norm(extra, axis=0, keepdims=True)
                M = np.column_stack([HESSE[x], 0.65 * extra])
        elif mode == 'icosa_real' and real_only and k == 6:
            phi = (1.0 + math.sqrt(5.0)) / 2.0
            ico = np.array([
                [0, 1, phi], [0, -1, phi], [1, phi, 0], [-1, phi, 0], [phi, 0, 1], [phi, 0, -1]
            ], dtype=float).T
            Q, _ = np.linalg.qr(rng.normal(size=(3, 3)))
            M = Q @ ico
        else:
            M = rng.normal(size=(3, k)) if real_only else (rng.normal(size=(3, k)) + 1j * rng.normal(size=(3, k)))
        Ps.append(polar_retract(M.astype(complex)))

    # Fix P_0 = I if shape[0] == 3
    opt_idx = [x for x in range(4) if not (x == 0 and shape[0] == 3)]
    if shape[0] == 3:
        U0 = Ps[0].conj().T
        Ps = [U0 @ P for P in Ps]
        Ps[0] = np.eye(3, dtype=complex)

    best_obj = 1e9; best_tau = 1e9; best_Ps = None; best_G = None
    best_valid_tau = 1e9; best_valid_info = None
    mom = {x: np.zeros((shape[x], shape[x]), dtype=complex) for x in opt_idx}
    lr = 0.22; no_imp = 0

    for step in range(1, nsteps + 1):
        tol = 1e-8 if best_tau < 1e-2 else 1e-7
        tau, G, Gt = tau_and_grad_povm(Ps, tol=tol)
        pv, Gp = penalty_and_grad(Ps, w_min, ov_max, pen_w=8.0)
        obj = tau + pv
        mw, mo, ce = povm_stats(Ps)
        if mw >= w_min - 0.01 and mo <= ov_max + 0.01 and tau < best_valid_tau:
            best_valid_tau = tau
            best_valid_info = (mw, mo, ce, float(np.linalg.norm(G - np.eye(3)/3, 'fro')))
        if obj < best_obj - 1e-6:
            best_obj = obj; best_tau = tau
            best_Ps = [P.copy() for P in Ps]; best_G = G.copy()
            no_imp = 0
        else:
            no_imp += 1
        if best_obj < 1e-5:
            break
        if no_imp >= 14:
            lr *= 0.55; no_imp = 0
            Ps = [P.copy() for P in best_Ps]
            for x in opt_idx: mom[x].fill(0.0)
            if lr < 2e-4:
                break
        grads = {}
        gn2 = 0.0
        for x in opt_idx:
            Gx = Gt[x] + Gp[x]
            Ax = 0.5 * (Ps[x].conj().T @ Gx - Gx.conj().T @ Ps[x])
            if real_only:
                Ax = Ax.real.astype(complex)
            grads[x] = Ax
            gn2 += float(np.sum(np.abs(Ax) ** 2))
        gn = math.sqrt(gn2)
        if gn < 1e-12:
            break
        for x in opt_idx:
            mom[x] = 0.5 * mom[x] + 0.5 * (grads[x] / gn)
            Ps[x] = Ps[x] @ expm(-lr * mom[x])
            if step % 25 == 0:
                Ps[x] = polar_retract(Ps[x].real if real_only else Ps[x]).astype(complex)

    # Final tight check on best_Ps
    tau_f, G_f, _ = tau_and_grad_povm(best_Ps, tol=1e-9)
    mw, mo, ce = povm_stats(best_Ps)
    return {
        "seed": seed, "shape": list(shape), "mode": mode, "real": real_only,
        "w_min_guard": w_min, "ov_max_guard": ov_max,
        "tau_best_obj": round(tau_f, 6), "obj": round(best_obj, 6),
        "min_w": round(mw, 4), "max_ov": round(mo, 4), "comp_err": f"{ce:.1e}",
        "G_dist_I3": round(float(np.linalg.norm(G_f - np.eye(3)/3, 'fro')), 4),
        "best_valid_tau": round(best_valid_tau, 6) if best_valid_info else None,
        "best_valid_mw": round(best_valid_info[0], 4) if best_valid_info else None,
        "best_valid_mo": round(best_valid_info[1], 4) if best_valid_info else None,
    }

def main():
    t0 = time.time()
    procs = int(sys.argv[1]) if len(sys.argv) > 1 else 6
    fd_tau, fd_pen = check_fd()

    jobs = (
        # Strict guard (w_min=0.15, ov_max=0.85) — direct exact-subgradient upgrade of round3!
        [(100+i, (3,3,3,4), 'near_hesse' if i<10 else 'random', False, 0.15, 0.85, 160) for i in range(20)]
        + [(200+i, (3,3,4,4), 'near_hesse' if i<6 else 'random', False, 0.15, 0.85, 140) for i in range(12)]
        + [(300+i, (3,4,4,4), 'random', False, 0.15, 0.85, 110) for i in range(6)]
        + [(400+i, (4,4,4,4), 'random', False, 0.15, 0.85, 90) for i in range(6)]
        + [(500+i, (3,3,3,5), 'near_hesse' if i<4 else 'random', False, 0.12, 0.85, 140) for i in range(8)]
        + [(600+i, (3,3,3,6), 'random', False, 0.10, 0.85, 120) for i in range(6)]
        # Relaxed guard (w_min=0.05, ov_max=0.95) on (3,3,3,4) to test if valley bends toward 0!
        + [(700+i, (3,3,3,4), 'near_hesse' if i<6 else 'random', False, 0.05, 0.95, 160) for i in range(12)]
        # REAL R^3 projective (3,3,3,3) and non-projective rank-one POVMs!
        + [(800+i, (3,3,3,3), 'random', True, 0.15, 0.85, 180) for i in range(16)]
        + [(900+i, (3,3,3,4), 'random', True, 0.15, 0.85, 150) for i in range(10)]
        + [(950+i, (4,4,4,4), 'random', True, 0.15, 0.85, 90) for i in range(6)]
        + [(980+i, (3,3,3,6), 'icosa_real', True, 0.10, 0.85, 100) for i in range(4)]
    )
    print(f"Running {len(jobs)} exact Stinespring Riemannian subgradient optimizations on {procs} cores...", flush=True)
    with mp.Pool(procs) as pool:
        results = list(pool.imap_unordered(optimize_one, jobs, chunksize=1))

    # Summarize by (real, shape, w_min_guard, ov_max_guard)
    groups = {}
    for r in results:
        key = (r["real"], tuple(r["shape"]), r["w_min_guard"], r["ov_max_guard"])
        groups.setdefault(key, []).append(r)
    print("\n=== Summary ===")
    summary = []
    for key in sorted(groups.keys()):
        real_f, sh, wm, om = key
        sub = groups[key]
        valids = [r for r in sub if r["best_valid_tau"] is not None]
        valids.sort(key=lambda r: r["best_valid_tau"])
        raw_min = min(r["tau_best_obj"] for r in sub)
        bvt = valids[0]["best_valid_tau"] if valids else None
        bm = (valids[0]["best_valid_mw"], valids[0]["best_valid_mo"]) if valids else None
        lbl = "REAL" if real_f else "CPLX"
        print(f"  {lbl} shape={list(sh)} guard=({wm:.2f},{om:.2f}): n={len(sub):2d}, valid={len(valids):2d}, "
              f"min_valid_tau={bvt} (mw,mo={bm}), min_raw_tau={raw_min:.6f}")
        summary.append({"field": lbl, "shape": list(sh), "w_min": wm, "ov_max": om,
                        "n": len(sub), "valid": len(valids), "min_valid_tau": bvt, "min_raw_tau": raw_min})

    out_path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "povm_subgrad_results.json")
    with open(out_path, "w") as f:
        json.dump({"fd_max_err_tau": fd_tau, "fd_max_err_pen": fd_pen,
                   "elapsed_sec": round(time.time() - t0, 1),
                   "summary": summary, "runs": sorted(results, key=lambda r: r["seed"])}, f, indent=2)
    print(f"Saved {out_path} in {time.time()-t0:.1f}s.", flush=True)

if __name__ == "__main__":
    main()
