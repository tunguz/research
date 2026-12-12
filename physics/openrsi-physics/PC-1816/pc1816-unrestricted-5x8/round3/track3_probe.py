#!/usr/bin/env python3
"""Track 3 probe:
1. Positive control: Titov's 4x12 Hesse game in reversed orientation (12 4-outcome rank-one POVMs),
   checking every word of the 12 POVMs is excluded by one of the 4 Hesse MUBs, and checking the
   minimum k <= 12 subset of Titov's 12 POVMs with W != empty (exact/numerical).
2. Projective 4-setting global search outside the Hesse neighborhood:
   Minimize tau(U_0, U_1, U_2, U_3) = min_{G>=0, tr G=1} max_{w in [3]^4} dist_or_negmargin(G, K(w))
   over arbitrary SU(3) quadruples (fixing U_0 = I, U_1[:,0] real nonneg) from many starts:
   Haar-random, real SO(3), complex Hadamard family, near-MUB and medium-distance starts.
   Also compute aligned Frobenius distance to the Hesse MUB quadruple.
3. Non-projective 4-setting rank-one POVMs (e.g., (3,3,3,4), (4,4,4,4), (3,3,4,4), (4,4,4,4)
   real/complex cube/unbiased frames, and random/optimized 4-outcome POVMs).
NUMERICAL (Clarabel SOCP + SciPy optimization), except the Titov reversal check.
"""
import itertools
import json
import math
import multiprocessing as mp
import os
import sys
import time
import numpy as np
import scipy.sparse as sp
from scipy.optimize import minimize

ROOT = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8'
sys.path.insert(0, os.path.join(ROOT, 'review'))
import common
import core
import clarabel

OMEGA = np.exp(2j * np.pi / 3)
HESSE_BASES = [
    np.eye(3, dtype=complex),
    np.array([[1, 1, 1], [1, OMEGA, OMEGA**2], [1, OMEGA**2, OMEGA]], dtype=complex).T / np.sqrt(3),
    np.array([[1, 1, OMEGA], [1, OMEGA, 1], [1, OMEGA**2, OMEGA**2]], dtype=complex).T / np.sqrt(3),
    np.array([[1, 1, OMEGA**2], [1, OMEGA, OMEGA], [1, OMEGA**2, 1]], dtype=complex).T / np.sqrt(3),
]
# Columns of each 3x3 matrix are unit rays! Wait check orthogonality:
for B in HESSE_BASES:
    assert np.allclose(B.conj().T @ B, np.eye(3), atol=1e-12)


def hesse_projectors(bases_cols):
    """Return list of 4 lists of 3 3x3 projector matrices."""
    return [[np.outer(B[:, j], B[:, j].conj()) for j in range(B.shape[1])] for B in bases_cols]


def dist_to_hesse(bases_cols):
    """Approximate (tight) minimum max-projector Frobenius distance to the Hesse MUB quadruple
    modulo global U in U(3), basis permutations, and outcome relabelings.
    Since U(3) maps any one basis to I and aligns a single ray's phases (if nonzero),
    we try all 4 choices of which basis maps to I, all 6 outcome perms of that basis,
    and all 3 choices of which basis maps to B_1 and which outcome maps to (1,1,1)/sqrt(3),
    fixing diagonal phases of U to make that ray real positive, then matching remaining bases/rays."""
    H_proj = hesse_projectors(HESSE_BASES)
    # Normalize columns
    Bs = [B / np.linalg.norm(B, axis=0, keepdims=True) for B in bases_cols]
    best = 1e9
    for b0 in range(4):
        # Transform so Bs[b0] = I (try 1 outcome perm since Hesse is S3-symmetric on e0,e1,e2!)
        U0 = Bs[b0].conj().T
        rem = [U0 @ Bs[b] for b in range(4) if b != b0]
        # Try mapping rem[0][:, o0] to have real nonnegative entries (fixes diagonal phases up to global phase)
        # Try each of 3 bases as rem0? Since Hesse permutes B1,B2,B3 cyclically/S3-transitively up to conj!
        for conj in (False, True):
            r_c = [M.conj() if conj else M for M in rem]
            for i1 in range(3):
                for o1 in range(3):
                    v = r_c[i1][:, o1]
                    phases = np.where(np.abs(v) > 1e-12, np.conj(v) / np.abs(v), 1.0)
                    D = np.diag(phases)
                    aligned = [np.eye(3, dtype=complex)] + [D @ M for M in r_c]
                    # Compute best matching of aligned[1:] to HESSE_BASES[1:]
                    ap = [[np.outer(M[:, j], M[:, j].conj()) for j in range(3)] for M in aligned[1:]]
                    # Pairwise basis distance (best outcome matching)
                    bdist = np.zeros((3, 3))
                    for ii in range(3):
                        for jj in range(3):
                            md = 1e9
                            for perm in itertools.permutations(range(3)):
                                d = max(np.linalg.norm(ap[ii][a] - H_proj[jj + 1][perm[a]], 'fro') for a in range(3))
                                if d < md:
                                    md = d
                            bdist[ii, jj] = md
                    for bp in itertools.permutations(range(3)):
                        val = max(bdist[ii, bp[ii]] for ii in range(3))
                        if val < best:
                            best = val
    return float(best)


def titov_reversed_control():
    """Verify Titov's 4x12 Hesse game in reversed orientation (12 4-outcome rank-one POVMs)."""
    lines = [B[:, j] for B in HESSE_BASES for j in range(3)]
    pts = []
    for i, j in itertools.combinations(range(3), 2):
        for k in range(3):
            v = np.zeros(3, dtype=complex)
            v[i] = 1.0; v[j] = -OMEGA**k
            pts.append(v / np.linalg.norm(v))
    povms = []
    for ln in lines:
        inc = [p for p in pts if abs(np.vdot(ln, p)) < 1e-10]
        assert len(inc) == 3
        # Check completeness: |ln><ln| + (2/3) sum |p><p| = 3 I? Wait: tr = 1 + 2 = 3 = tr(I)!
        S = np.outer(ln, ln.conj()) + (2.0 / 3.0) * sum(np.outer(p, p.conj()) for p in inc)
        assert np.allclose(S, np.eye(3), atol=1e-12)
        povms.append([ln] + inc)
    # Check that the 4 Hesse MUBs exclude ALL 4^12 words of the 12 POVMs!
    # A word w in {0,1,2,3}^12 is NOT excluded by basis B_x iff there exists outcome a in {0,1,2}
    # of B_x that has NONZERO overlap with every ray of w!
    # So w survives ALL 4 Hesse bases iff there exists a Hesse word h in {0,1,2}^4 such that
    # for every POVM y in 0..11, w_y is non-orthogonal to all 4 rays of h!
    # We just check for each of the 81 Hesse words h, there exists y in 0..11 where EVERY outcome
    # of povms[y] is orthogonal to some ray of h! (Equivalent by de Morgan!)
    surviving = 0
    for h in itertools.product(range(3), repeat=4):
        h_rays = [HESSE_BASES[x][:, h[x]] for x in range(4)]
        excluded = any(all(any(abs(np.vdot(u, r)) < 1e-10 for r in h_rays) for u in P) for P in povms)
        if not excluded:
            surviving += 1
    assert surviving == 0
    # Now check subsets of size k = 3, 4, 5, 6 of Titov's 12 POVMs for W != empty!
    # Use tau_W at G = I/3 first, and general G!
    print(f"[Positive control] Titov reversed (12 4-outcome rank-1 POVMs vs 4 projective MUBs): "
          f"all 4^12 = {4**12} words excluded (0 surviving Hesse words).", flush=True)
    # Test W non-emptiness for random/representative 4-subsets of Titov's 12 POVMs
    # Note: the 12 POVMs correspond to the 12 Hesse lines (4 bases x 3 lines)
    types = [
        ("same-basis-3 + 1", [0, 1, 2, 3]),
        ("2+2", [0, 1, 3, 4]),
        ("2+1+1", [0, 1, 3, 6]),
        ("1+1+1+1 (collinear-like)", [0, 3, 6, 9]),
        ("1+1+1+1 (other)", [0, 3, 6, 10]),
        ("1+1+1+1 (other2)", [0, 3, 7, 10]),
    ]
    for label, sub in types:
        tau_val, G = compute_tau([np.column_stack(povms[y]) for y in sub])
        print(f"  Titov 4-POVM subset {label:25s} {sub}: tau = {tau_val:.6f}", flush=True)
    # Also test k=5, 6
    for k in (5, 6):
        sub = list(range(k))
        tau_val, _ = compute_tau([np.column_stack(povms[y]) for y in sub])
        print(f"  Titov {k}-POVM subset {sub}: tau = {tau_val:.6f}", flush=True)
    # Test k=4,5,6 with 1 from each basis + extras
    for sub in ([0, 3, 6, 9, 1], [0, 3, 6, 9, 1, 4], [0, 1, 2, 3, 4, 5]):
        tau_val, _ = compute_tau([np.column_stack(povms[y]) for y in sub])
        print(f"  Titov {len(sub)}-POVM subset {sub}: tau = {tau_val:.6f}", flush=True)


def compute_tau(ray_mats, fixed_I=False):
    """Compute tau = min_{G>=0, tr G=1, G_w in K(w)} max_w ||G - G_w||_F (in hvec DW-norm,
    exact Frobenius norm of Hermitian 3x3 matrix!). Zero iff W != empty.
    ray_mats: list of m complex arrays of shape (3, k_x), columns are nonzero outcome rays."""
    m = len(ray_mats)
    ks = [M.shape[1] for M in ray_mats]
    words = list(itertools.product(*(range(k) for k in ks)))
    nw = len(words)
    # Precompute plane block matrices B[x][a] (9x4)
    B = []
    for M in ray_mats:
        bx = []
        for a in range(M.shape[1]):
            v = M[:, a]
            v = v / np.linalg.norm(v)
            bx.append(core.block_matrix(core.plane_basis(v)))
        B.append(bx)
    # Variables: t (idx 0), g (9 if not fixed_I else 0), y_{w,x} (4*m*nw)
    off_g = 1
    off_y = 1 + (0 if fixed_I else 9)
    nvar = off_y + 4 * m * nw
    rows, cols, vals, b = [], [], [], []
    r = 0
    cones = []
    if not fixed_I:
        # tr G = 1
        for k in range(3):
            rows.append(r); cols.append(off_g + k); vals.append(1.0)
        b.append(1.0); r += 1
        cones.append(clarabel.ZeroConeT(1))
        # G >= 0 via PSDTriangleConeT(6)
        P9 = core.svec_psd_rows(9, 0, None)
        ii, jj = np.nonzero(P9)
        rows.extend((r + ii).tolist()); cols.extend((off_g + jj).tolist()); vals.extend((-P9[ii, jj]).tolist())
        b.extend([0.0] * 21); r += 21
        cones.append(clarabel.PSDTriangleConeT(6))
    # For each word w: ||sqrt(DW) * (sum_x B[x][w_x] y_{w,x} - g)||_2 <= t  (SOC 10)
    sdw = np.sqrt(core.DW)
    gI = np.array([1.0/3, 1.0/3, 1.0/3, 0, 0, 0, 0, 0, 0])
    # Pre-scale B by sdw
    Bs = [[sdw[:, None] * bm for bm in bx] for bx in B]
    for wi, w in enumerate(words):
        rows.append(r); cols.append(0); vals.append(-1.0); b.append(0.0)
        for x in range(m):
            bm = Bs[x][w[x]]
            c0 = off_y + 4 * (wi * m + x)
            ii, jj = np.nonzero(bm)
            rows.extend((r + 1 + ii).tolist()); cols.extend((c0 + jj).tolist()); vals.extend((-bm[ii, jj]).tolist())
        if not fixed_I:
            for i in range(9):
                rows.append(r + 1 + i); cols.append(off_g + i); vals.append(float(sdw[i]))
            b.extend([0.0] * 9)
        else:
            b.extend((-sdw * gI).tolist())
        r += 10
        cones.append(clarabel.SecondOrderConeT(10))
    # SOC(4) for each y_{w,x}
    ny = 4 * m * nw
    ia = np.arange(ny)
    rows.extend((r + ia).tolist()); cols.extend((off_y + ia).tolist()); vals.extend([-1.0] * ny)
    b.extend([0.0] * ny); r += ny
    cones.extend([clarabel.SecondOrderConeT(4)] * (m * nw))

    q = np.zeros(nvar); q[0] = 1.0
    st = clarabel.DefaultSettings()
    st.verbose = False
    st.tol_gap_abs = 1e-7; st.tol_gap_rel = 1e-7; st.tol_feas = 1e-7
    st.max_iter = 100
    sol = clarabel.DefaultSolver(sp.csc_matrix((nvar, nvar)), q,
                                 sp.csc_matrix((vals, (rows, cols)), shape=(r, nvar)),
                                 np.array(b), cones, st).solve()
    tau = max(0.0, float(sol.x[0])) if sol.x is not None and len(sol.x) else 1.0
    G = np.eye(3, dtype=complex) / 3 if fixed_I else core.hmat(np.array(sol.x[off_g:off_g+9]))
    return tau, G


def su3_from_params(p):
    """Map 8 reals -> SU(3) unitary via matrix exponential of traceless anti-Hermitian."""
    from scipy.linalg import expm
    H = np.array([
        [p[0], p[2] + 1j * p[3], p[4] + 1j * p[5]],
        [p[2] - 1j * p[3], p[1], p[6] + 1j * p[7]],
        [p[4] - 1j * p[5], p[6] - 1j * p[7], -(p[0] + p[1])],
    ], dtype=complex)
    return expm(1j * H)


def opt_proj_worker(args):
    seed, mode = args
    rng = np.random.default_rng(seed)
    if mode == 'haar':
        # 3 random unitaries (U0 = I) -> 24 params via expm(i H_k) applied to base U_k
        base = [np.linalg.qr(rng.normal(size=(3, 3)) + 1j * rng.normal(size=(3, 3)))[0] for _ in range(3)]
    elif mode == 'hadamard':
        # Fourier phase copies diag(1, e^{ia}, e^{ib}) F (only 4 params? allow full 24 after phase opt!)
        F = HESSE_BASES[1]
        base = [F] + [np.diag([1.0, np.exp(1j * rng.uniform(0, 2*np.pi)), np.exp(1j * rng.uniform(0, 2*np.pi))]) @ F for _ in range(2)]
    elif mode == 'real':
        base = [np.linalg.qr(rng.normal(size=(3, 3)))[0].astype(complex) for _ in range(3)]
    elif mode == 'far_mub':
        # Large perturbation (0.4 to 1.2 rad) away from Hesse!
        eps = rng.uniform(0.4, 1.2)
        base = [HESSE_BASES[k + 1] @ su3_from_params(rng.normal(scale=eps, size=8)) for k in range(3)]
    else:
        raise ValueError(mode)

    def make_bases(x):
        return [np.eye(3, dtype=complex)] + [base[k] @ su3_from_params(x[8*k:8*k+8]) for k in range(3)]

    def obj(x):
        return compute_tau(make_bases(x))[0]

    # Fast Powell / Nelder-Mead / L-BFGS-B? tau is piecewise smooth; Powell or Nelder-Mead or finite-diff BFGS!
    # First quick Powell/BFGS with moderate budget
    x0 = np.zeros(24)
    t0_val = obj(x0)
    res = minimize(obj, x0, method='Powell', options={'maxfev': 320, 'xtol': 1e-3, 'ftol': 1e-5})
    if res.fun < 0.015:
        res2 = minimize(obj, res.x, method='Nelder-Mead', options={'maxfev': 600, 'xatol': 1e-4, 'fatol': 1e-7})
        if res2.fun < res.fun:
            res = res2
    Bs = make_bases(res.x)
    tau_f, G_f = compute_tau(Bs)
    d_hesse = dist_to_hesse(Bs)
    return {
        'seed': seed, 'mode': mode, 'tau0': round(t0_val, 6),
        'tau': round(tau_f, 7), 'dist_hesse': round(d_hesse, 5),
        'G_dist_I3': round(float(np.linalg.norm(G_f - np.eye(3)/3, 'fro')), 5),
        'nfev': int(res.nfev),
    }


def povm_from_stinespring(M_rect):
    """Given 3 x k complex matrix with full row rank, orthonormalize rows via M -> (M M^dag)^{-1/2} M.
    Its columns v_a then satisfy sum_a |v_a><v_a| = I exactly! (Complete rank-1 POVM.)"""
    G = M_rect @ M_rect.conj().T
    evals, evecs = np.linalg.eigh(G)
    evals = np.maximum(evals, 1e-12)
    inv_sqrt = evecs @ np.diag(1.0 / np.sqrt(evals)) @ evecs.conj().T
    return inv_sqrt @ M_rect


def test_structured_povms():
    print("\n=== Structured 4-setting non-projective rank-one POVMs ===", flush=True)
    # 1. Real cube/tetrahedron 4-outcome POVM: (1,1,1), (1,1,-1), (1,-1,1), (-1,1,1)
    T4 = np.array([[1, 1, 1, -1], [1, 1, -1, 1], [1, -1, 1, 1]], dtype=complex) / 2.0
    assert np.allclose(T4 @ T4.conj().T, np.eye(3), atol=1e-12)
    configs = [
        ("std + F0 + F1 + T4", [HESSE_BASES[0], HESSE_BASES[1], HESSE_BASES[2], T4]),
        ("std + F0 + F1 + diag(1,w,w^2)T4", [HESSE_BASES[0], HESSE_BASES[1], HESSE_BASES[2], np.diag([1, OMEGA, OMEGA**2]) @ T4]),
        ("F0 + F1 + F2 + T4", [HESSE_BASES[1], HESSE_BASES[2], HESSE_BASES[3], T4]),
        ("4 diag-phase T4 (1,w,w^2)", [T4, np.diag([1, 1, OMEGA]) @ T4, np.diag([1, OMEGA, 1]) @ T4, np.diag([1, OMEGA, OMEGA**2]) @ T4]),
        ("4 diag-phase T4 (1,i,-1)", [T4, np.diag([1, 1, 1j]) @ T4, np.diag([1, 1j, 1]) @ T4, np.diag([1, 1j, -1]) @ T4]),
    ]
    for label, ms in configs:
        for M in ms:
            assert np.allclose(M @ M.conj().T, np.eye(3), atol=1e-11)
        tau, G = compute_tau(ms)
        print(f"  {label:35s} (words={math.prod(M.shape[1] for M in ms):3d}): tau={tau:.6f} dist_I3={np.linalg.norm(G-np.eye(3)/3):.4f}", flush=True)

    # 2. Random 4-setting rank-1 POVMs with shapes (3,3,3,4), (3,3,4,4), (4,4,4,4)
    rng = np.random.default_rng(123)
    for shape in [(3, 3, 3, 4), (3, 3, 4, 4), (4, 4, 4, 4), (3, 3, 3, 5)]:
        vals = []
        for _ in range(30):
            ms = [povm_from_stinespring(rng.normal(size=(3, k)) + 1j * rng.normal(size=(3, k))) for k in shape]
            tau, _ = compute_tau(ms)
            vals.append(tau)
        print(f"  Random POVM shape {shape} (30 samples): min tau={min(vals):.5f}, med={np.median(vals):.5f}", flush=True)

    # 3. Also test splitting/replacing 1 basis of Hesse by an optimized 4-outcome rank-1 POVM!
    best_3334 = (1e9, None)
    for s in range(12):
        r = np.random.default_rng(500 + s)
        # Start near Hesse[3] + tiny 4th outcome, or completely random 4-outcome
        if s < 6:
            M0 = np.column_stack([HESSE_BASES[3], r.normal(size=3) + 1j * r.normal(size=3)])
            M0[:, 3] *= 0.3 * (s + 1) / 6.0
        else:
            M0 = r.normal(size=(3, 4)) + 1j * r.normal(size=(3, 4))
        x0 = np.concatenate([M0.real.ravel(), M0.imag.ravel()])
        def obj4(x):
            M = (x[:12] + 1j * x[12:]).reshape(3, 4)
            # Check not degenerate (keep 4th ray nontrivial!)
            P = povm_from_stinespring(M)
            norms = np.linalg.norm(P, axis=0)
            if np.min(norms) < 0.05:
                return 0.5
            # Also penalize collinear rays
            Pn = P / norms
            ov = np.abs(Pn.conj().T @ Pn) - np.eye(4)
            pen = max(0.0, float(np.max(ov)) - 0.98) * 10.0
            return compute_tau([HESSE_BASES[0], HESSE_BASES[1], HESSE_BASES[2], P])[0] + pen
        res = minimize(obj4, x0, method='Powell', options={'maxfev': 350, 'ftol': 1e-5})
        P = povm_from_stinespring((res.x[:12] + 1j * res.x[12:]).reshape(3, 4))
        norms = np.round(np.linalg.norm(P, axis=0), 3)
        Pn = P / np.linalg.norm(P, axis=0)
        max_ov = float(np.max(np.abs(Pn.conj().T @ Pn) - np.eye(4)))
        tau_raw, G = compute_tau([HESSE_BASES[0], HESSE_BASES[1], HESSE_BASES[2], P])
        print(f"  Opt (3,3,3,4) start {s:2d}: tau={tau_raw:.6f}, max_ov={max_ov:.4f}, weights={np.round(norms**2,3)}", flush=True)
        if tau_raw < best_3334[0]:
            best_3334 = (tau_raw, max_ov)


def main():
    t0 = time.time()
    # Sanity check Hesse itself!
    tau_h, G_h = compute_tau(HESSE_BASES)
    dh = dist_to_hesse(HESSE_BASES)
    print(f"[Sanity] Hesse MUB quadruple: tau={tau_h:.2e}, dist_hesse={dh:.2e}, G_dist_I3={np.linalg.norm(G_h-np.eye(3)/3):.2e}", flush=True)

    titov_reversed_control()

    # Global optimization of 4 projective bases outside Hesse neighborhood
    procs = int(sys.argv[1]) if len(sys.argv) > 1 else 6
    jobs = ([(1000 + i, 'haar') for i in range(24)]
            + [(2000 + i, 'hadamard') for i in range(24)]
            + [(3000 + i, 'real') for i in range(12)]
            + [(4000 + i, 'far_mub') for i in range(24)])
    print(f"\n=== Projective 4-setting global tau optimization ({len(jobs)} starts, {procs} procs) ===", flush=True)
    with mp.Pool(procs) as pool:
        results = list(pool.imap_unordered(opt_proj_worker, jobs))
    results.sort(key=lambda r: r['tau'])
    for mode in ('haar', 'hadamard', 'real', 'far_mub'):
        sub = [r for r in results if r['mode'] == mode]
        near_h = [r for r in sub if r['dist_hesse'] < 0.05]
        far_h = [r for r in sub if r['dist_hesse'] >= 0.05]
        min_far = min((r['tau'] for r in far_h), default=None)
        print(f"  mode={mode:10s}: n={len(sub)}, converged_to_hesse(d<0.05)={len(near_h)}, "
              f"best_tau_far={min_far}, overall_best={sub[0]['tau']} (d={sub[0]['dist_hesse']})", flush=True)
    print("  Top 10 lowest-tau projective runs:")
    for r in results[:10]:
        print("   ", r)

    # Also test 2D Fourier phase-copy grid? Handled well by hadamard starts + finer run if needed.
    test_structured_povms()

    out = os.path.join(ROOT, 'round3', 'track3_probe_results.json')
    os.makedirs(os.path.dirname(out), exist_ok=True)
    json.dump({'proj_opt': results, 'elapsed_sec': round(time.time() - t0, 1)}, open(out, 'w'), indent=2)
    print(f"\nSaved {out} (total {time.time()-t0:.1f}s)", flush=True)


if __name__ == '__main__':
    main()
