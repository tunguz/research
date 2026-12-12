#!/usr/bin/env python3
"""Track 3 follow-up:
1. Find the minimum subset size k (among Titov's 12 4-outcome Hesse POVMs) that has I/3 in W
   (and check W != empty!).
2. Re-optimize the lowest non-Hesse SU(3)^3 local minima from track3_deep.py for 600 steps to
   check if they stay near tau ~ 0.029 or descend into Hesse.
3. Also verify exact-subgradient optimization on (3,3,3,4) genuinely non-projective POVMs!
"""
import itertools, json, os, sys, time
import numpy as np
from scipy.linalg import expm

ROOT = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8'
sys.path.insert(0, os.path.join(ROOT, 'review'))
sys.path.insert(0, os.path.join(ROOT, 'round3'))
import common, core, clarabel
import track3_probe as T3
import track3_deep as T3D

OMEGA = T3.OMEGA
HESSE = T3.HESSE_BASES

def titov_povms():
    lines = [B[:, j] for B in HESSE for j in range(3)]
    pts = []
    for i, j in itertools.combinations(range(3), 2):
        for k in range(3):
            v = np.zeros(3, complex); v[i] = 1.0; v[j] = -OMEGA**k
            pts.append(v / np.linalg.norm(v))
    povms = []
    for ln in lines:
        inc = [p for p in pts if abs(np.vdot(ln, p)) < 1e-10]
        povms.append([ln] + inc)
    return povms

def check_I3_in_W_titov(povms, sub):
    """Test if every word of `sub` (k of Titov's 12 POVMs) is excludable at G = I/3!
    Note: there are only 21 distinct rays (12 lines + 9 SIC points)! Deduplicate minimal raysets!"""
    # Map each ray to canonical ID 0..20
    all_rays = []
    def rid(v):
        for i, u in enumerate(all_rays):
            if abs(np.vdot(u, v)) > 1 - 1e-9:
                return i
        all_rays.append(v); return len(all_rays) - 1
    p_ids = [[rid(v) for v in povms[y]] for y in sub]
    # Intersection-pruned minimal raysets!
    cur = {frozenset()}
    for P in p_ids:
        nxt = set()
        for s in cur:
            if any(r in s for r in P):
                nxt.add(s)
            else:
                for r in P:
                    nxt.add(s | {r})
        cur = nxt
    # Precompute L_ray for 21 rays
    import scipy.sparse as sp
    L = []
    for r in all_rays:
        U = core.plane_basis(r)
        lin = np.zeros((4, 9))
        for k in range(9):
            e = np.zeros(9); e[k] = 1.0
            Hk = core.hmat(e)
            p = (U[:,0].conj()@Hk@U[:,0]).real; s_ = (U[:,1].conj()@Hk@U[:,1]).real; z = U[:,0].conj()@Hk@U[:,1]
            lin[:, k] = [p+s_, p-s_, 2*z.real, 2*z.imag]
        L.append(lin)
    qI = core.DW * np.array([1/3,1/3,1/3,0,0,0,0,0,0])
    nb_blk = np.zeros((10, 9))
    for k in range(9): nb_blk[k+1, k] = -np.sqrt(core.DW[k])
    st = clarabel.DefaultSettings()
    st.verbose = False; st.tol_gap_abs = 1e-7; st.tol_gap_rel = 1e-7; st.tol_feas = 1e-7
    worst = 0.0; worst_rs = None
    # Sort smallest first (most likely to fail!)
    for rs in sorted(cur, key=len):
        rows = [-L[r] for r in rs] + [nb_blk]
        b = np.zeros(4*len(rs) + 10); b[4*len(rs)] = 1.0
        cones = [clarabel.SecondOrderConeT(4)]*len(rs) + [clarabel.SecondOrderConeT(10)]
        sol = clarabel.DefaultSolver(sp.csc_matrix((9,9)), qI, sp.csc_matrix(np.vstack(rows)), b, cones, st).solve()
        v = float(sol.obj_val)
        if v < worst:
            worst = v; worst_rs = sorted(rs)
        if v < -1e-4:
            return False, v, len(cur), worst_rs
    return True, worst, len(cur), worst_rs

povms = titov_povms()
print("=== Titov reversed 12-POVM subsets: testing I/3 in W ===", flush=True)
rng = np.random.default_rng(7)
for k in range(4, 13):
    if k == 12:
        ok, w, nm, _ = check_I3_in_W_titov(povms, list(range(12)))
        print(f"  k=12 (full reversed game): I/3 in W? {ok} (worst_margin={w:.2e}, pruned_raysets={nm})", flush=True)
    else:
        # Test 20 random subsets of size k plus [0..k-1]
        subs = [list(range(k))] + [sorted(rng.choice(12, size=k, replace=False).tolist()) for _ in range(25)]
        n_ok = 0; best_w = -999
        for s in subs:
            ok, w, nm, _ = check_I3_in_W_titov(povms, s)
            if ok: n_ok += 1
            if w > best_w: best_w = w
        print(f"  k={k:2d}: {n_ok}/{len(subs)} subsets have I/3 in W (best worst_margin={best_w:+.5f})", flush=True)

# 2. Check the exact deepest non-Hesse SU(3)^3 start from track3_deep_results.json (600 steps + restarts)
print("\n=== Re-optimizing lowest far-from-Hesse SU(3)^3 starts (600 steps) ===", flush=True)
d = json.load(open(os.path.join(ROOT, 'round3/track3_deep_results.json')))
far = [r for r in d['su3'] if r['dist_hesse'] >= 0.02]
far.sort(key=lambda r: r['tau'])
for r in far[:6]:
    seed, mode = r['seed'], r['mode']
    rng2 = np.random.default_rng(seed)
    if mode == 'haar':
        Bs = [np.eye(3, dtype=complex)] + [np.linalg.qr(rng2.normal(size=(3,3))+1j*rng2.normal(size=(3,3)))[0] for _ in range(3)]
    elif mode == 'hadamard_full':
        F = HESSE[1]
        Bs = [np.eye(3, dtype=complex), F] + [np.diag([1., np.exp(1j*rng2.uniform(0,2*np.pi)), np.exp(1j*rng2.uniform(0,2*np.pi))]) @ F for _ in range(2)]
    elif mode == 'shared_ray':
        def rot12():
            Q = np.linalg.qr(rng2.normal(size=(2,2))+1j*rng2.normal(size=(2,2)))[0]
            M = np.eye(3, dtype=complex); M[1:,1:] = Q; return M
        Bs = [np.eye(3, dtype=complex), rot12(),
              np.linalg.qr(rng2.normal(size=(3,3))+1j*rng2.normal(size=(3,3)))[0],
              np.linalg.qr(rng2.normal(size=(3,3))+1j*rng2.normal(size=(3,3)))[0]]
    elif mode == 'ctrl_030':
        Bs = [np.eye(3, dtype=complex)] + [expm(1j*sum(rng2.normal(scale=0.30)*T for T in T3D.GEN8)) @ HESSE[k+1] for k in range(3)]
    else:
        continue
    tf, Bsf, Gf = T3D.subgrad_opt_proj(Bs, nsteps=600, lr0=0.25)
    df = T3.dist_to_hesse(Bsf)
    # Also try a mild random kick of 0.15 from Bsf!
    Bs_k = [Bsf[0]] + [expm(1j*sum(np.random.default_rng(seed+999).normal(scale=0.15)*T for T in T3D.GEN8)) @ Bsf[k+1] for k in range(3)]
    tf2, Bsf2, _ = T3D.subgrad_opt_proj(Bs_k, nsteps=400, lr0=0.18)
    df2 = T3.dist_to_hesse(Bsf2)
    print(f"  seed={seed} ({mode:13s}): 220-step tau={r['tau']:.6f} d={r['dist_hesse']:.4f} -> "
          f"600-step tau={tf:.6f} d={df:.4f} -> kicked tau={tf2:.6f} d={df2:.4f}", flush=True)
