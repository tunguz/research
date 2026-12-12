"""Step 1: Find clean exact integer bases K_c for all 40 dual matrices of deg-5 phase-free SOS,
and verify that at EXACT t == 1 (EPS = 0), maximizing lambda_min(W_c) is STRICTLY POSITIVE
with residual ~1e-14!
Then Step 2: Round to exact integers with exact rational residual projection and save cert_c2_exact_t1.json.gz!
"""
import gzip, json, math, os, time
from fractions import Fraction
import numpy as np
import scipy.sparse as sp
import clarabel

from explore_c2_dual import pt_mask
from test_polya_homog import build_homog_w_polys, elevate_deg
from solve_s4_pf_all8 import build_s4_rep_all8, perm_mon
from solve_s4_pf_sparse import build_sparse_pf_bases
from facial_reduce_deg4 import int_range_basis
from inspect_t1_nullspace import rref_float, int_nullspace_frac


def lll_reduce_cols(B_int):
    """Simple greedy Euclidean column reduction to shrink integer entries of small matrix B_int (m x r)."""
    B = B_int.astype(object).copy()
    m, r = B.shape
    if r <= 1:
        return B
    for _ in range(10):
        changed = False
        # Sort cols by squared norm
        norms = [sum(int(B[i, j])**2 for i in range(m)) for j in range(r)]
        order = sorted(range(r), key=lambda j: norms[j])
        B = B[:, order]
        for j in range(r):
            for i in range(j):
                ni = sum(int(B[t, i])**2 for t in range(m))
                if ni == 0: continue
                dot = sum(int(B[t, i]) * int(B[t, j]) for t in range(m))
                q = round(dot / ni)
                if q != 0:
                    B[:, j] = B[:, j] - q * B[:, i]
                    changed = True
            g = math.gcd(*[abs(int(B[t, j])) for t in range(m) if B[t, j] != 0])
            if g > 1:
                B[:, j] //= g; changed = True
        if not changed:
            break
    return B


def get_deg5_setup():
    Gten, Od, Cs = build_homog_w_polys()
    rep, CANON = build_s4_rep_all8(Gten, Od, Cs)
    G5 = {k: m.astype(np.int64) for k, m in elevate_deg(Gten, 4, 5).items()}
    Od5 = {k: m.astype(np.int64) for k, m in elevate_deg(Od, 4, 5).items()}
    Cs5 = [{k: m.astype(np.int64) for k, m in elevate_deg(C, 4, 5).items()} for C in Cs]
    slot5 = {k: lll_reduce_cols(int_range_basis(Gk)).astype(np.int64) for k, Gk in G5.items()}
    def k4(a,b,c,d): return np.kron(np.kron(np.array(a, np.int64), np.array(b, np.int64)),
                                    np.kron(np.array(c, np.int64), np.array(d, np.int64)))
    V3 = np.column_stack([
        k4([1,-1],[1,-1],[1,0],[1,0]),
        k4([0,1],[1,0],[0,1],[1,1]),
        k4([1,0],[0,1],[1,1],[0,1]),
    ])
    slot5_v3 = {}
    for k, B in slot5.items():
        null = int_nullspace_frac(V3.T @ B)
        C = lll_reduce_cols(B.astype(object) @ null).astype(np.int64)
        assert np.array_equal(V3.T @ C, np.zeros((3, C.shape[1]), dtype=np.int64))
        slot5_v3[k] = C
    print("LLL-reduced slot5_v3 max|entry| =", max(int(np.max(np.abs(B))) for B in slot5_v3.values()))
    def e(i): t=[0,0,0,0]; t[i]=1; return tuple(t)
    vec4 = [e(0), e(1), e(2), e(3)]
    fams = [
        ("g001", (2,1,0,0), vec4),
        ("g012", (1,1,1,0), vec4),
        ("m3200", (3,2,0,0), [(0,0,0,0)]),
        ("m2111", (2,1,1,1), [(0,0,0,0)]),
    ]
    # Enumerate exact 40 (fn, gm, vms, r_idx, m) cone reps
    mm_by_pi = {pi: mm for pi, _, _, mm, _ in rep}
    cm_by_pi = {pi: cm for pi, _, _, _, cm in rep}
    specs = []
    for fn, gm, vms in fams:
        vset = set(vms)
        stab_g = [pi for pi, *_ in rep if perm_mon(gm, pi) == gm and all(perm_mon(v, pi) in vset for v in vms)]
        rm_seen = set()
        for r_idx in range(3):
            for m in CANON:
                if (r_idx, m) in rm_seen: continue
                for pi in stab_g:
                    ro, _ = cm_by_pi[pi][r_idx]; mo, _ = mm_by_pi[pi][m]
                    rm_seen.add((ro, mo))
                specs.append((fn, gm, vms, r_idx, m))
    print(f"Total specs: {len(specs)}")
    return G5, Od5, Cs5, rep, CANON, slot5_v3, specs


def solve_with_Kc(G5, Od5, Cs5, rep, slot5_v3, specs, K_map, basis_rho, basis_S,
                  static_reg_eps=1e-11, tol=1e-12, threads=4, verbose=False, fix_t1=False):
    """Solve primal moment SDP with exact bases K_map[(fn,r,m)] (size 2*dh x r_c, mapping W_c -> Z_c = K_c W_c K_c^T
    in slot5_v3 integer coordinates!).
    Wait: if fix_t1=True, minimize sum_c Tr(M_c) or solve max s s.t. W_c >= s I and A_eq(W) == rhs(t=1)!
    Dual of (max s s.t. W_c - s I >= 0, A_eq(W) == rhs):
      min <rhs, y>  s.t.  sum_c Tr(X_c) = 1,  X_c >= 0,  A_eq^*(y) == X  (i.e. <y, A_eq(W)> = <X, W>)!
    In our moment variables y = (rho, S):
      min Tr((G5 - Od5) rho) - sum_r Tr(Cs5[r]^T S_r)
      s.t.  sum_c Tr(K_c^T M_c(rho, S) K_c) = 1,  K_c^T M_c(rho, S) K_c >= 0!!
    If optimal value s* > 0, then dual W_c satisfies W_c >= s* I (STRICTLY PD!!) AND
      t == 1 EXACTLY (ZERO GAP!!)!"""
    t0 = time.time()
    n_rho, n_S = len(basis_rho), len(basis_S); nv = n_rho + n_S
    s2 = math.sqrt(2.0)
    ri_l, rj_l, rv_l, bl, cones = [], [], [], [], []
    rc = 0
    tr_vec = np.zeros(nv)
    unpack = []
    # Reserve row 0 for normalization eq
    rc = 1
    dims = []
    for (fn, gm, vms, r_idx, m) in specs:
        sz = len(vms)
        B_ints = [slot5_v3[tuple(gm[t]+2*v[t] for t in range(4))].astype(float) for v in vms]
        B_qs = []; B_rs = []
        for Bi in B_ints:
            Qb, Rb = np.linalg.qr(Bi, mode="reduced")
            B_qs.append(Qb); B_rs.append(Rb)
        offs = [0]
        for B in B_ints: offs.append(offs[-1] + B.shape[1])
        dh = offs[-1]
        K_int = K_map[(fn, r_idx, m)].astype(float)  # (2*dh) x r_c
        K_in_q = np.zeros_like(K_int)
        for h in (0, 1):
            for a in range(sz):
                s0, s1 = h*dh + offs[a], h*dh + offs[a+1]
                K_in_q[s0:s1, :] = B_rs[a] @ K_int[s0:s1, :]
        r_c = K_int.shape[1]
        Q_k, R_k = np.linalg.qr(K_in_q, mode="reduced")  # Q_k: 2*dh x r_c, K_in_q = Q_k @ R_k
        dims.append(r_c)
        kD = r_c * (r_c + 1) // 2
        iu_r, iu_c = np.triu_indices(r_c); ti = iu_c*(iu_c+1)//2 + iu_r
        sc = np.where(iu_r == iu_c, -1.0, -s2)
        K0s = [B_qs[a] @ Q_k[offs[a]:offs[a+1], :] for a in range(sz)]
        K1s = [B_qs[a] @ Q_k[dh+offs[a]:dh+offs[a+1], :] for a in range(sz)]
        B_list = B_qs
        needed = {tuple(gm[t]+vms[a][t]+vms[b][t] for t in range(4)) for a in range(sz) for b in range(a, sz)}
        for vi, bd in enumerate(basis_rho):
            if not any(mk in bd for mk in needed): continue
            M = np.zeros((r_c, r_c))
            for a in range(sz):
                for b in range(a, sz):
                    mk = tuple(gm[t]+vms[a][t]+vms[b][t] for t in range(4))
                    if mk not in bd: continue
                    br = pt_mask(bd[mk], m)
                    T0 = K0s[a].T @ br @ K0s[b] + K1s[a].T @ br @ K1s[b]
                    M += T0 if a == b else (T0 + T0.T)
            if fix_t1:
                tr_vec[vi] += float(np.trace(M))
            vals = M[iu_r, iu_c] * sc
            nz = np.flatnonzero(np.abs(vals) > 1e-13)
            if len(nz):
                ri_l.append(rc + ti[nz]); rj_l.append(np.full(len(nz), vi, np.int64)); rv_l.append(vals[nz])
        for si, sd in enumerate(basis_S):
            if not any((r_idx, mk) in sd for mk in needed): continue
            M = np.zeros((r_c, r_c))
            for a in range(sz):
                for b in range(sz):
                    mk = tuple(gm[t]+vms[a][t]+vms[b][t] for t in range(4))
                    if (r_idx, mk) not in sd: continue
                    bs = pt_mask(sd[(r_idx, mk)], m)
                    T01 = K0s[a].T @ bs @ K1s[b]
                    M += T01 + T01.T
            if fix_t1:
                tr_vec[n_rho + si] += float(np.trace(M))
            vals = M[iu_r, iu_c] * sc
            nz = np.flatnonzero(np.abs(vals) > 1e-13)
            if len(nz):
                ri_l.append(rc + ti[nz]); rj_l.append(np.full(len(nz), n_rho+si, np.int64)); rv_l.append(vals[nz])
        unpack.append((fn, gm, vms, r_idx, m, B_list, offs, dh, r_c, kD, rc, Q_k, R_k))
        bl.append(np.zeros(kD)); cones.append(clarabel.PSDTriangleConeT(r_c)); rc += kD

    if not fix_t1:
        gv = np.array([sum(float(np.sum(G5[k]*M)) for k, M in bd.items() if k in G5) for bd in basis_rho] + [0.0]*n_S)
        nz0 = np.flatnonzero(np.abs(gv) > 1e-14)
        ri_0 = np.zeros(len(nz0), np.int64); rj_0 = nz0; rv_0 = gv[nz0]
        qv = np.zeros(nv)
        for vi, bd in enumerate(basis_rho):
            qv[vi] = -sum(float(np.sum(Od5[k]*M)) for k, M in bd.items() if k in Od5)
        for si, sd in enumerate(basis_S):
            qv[n_rho+si] = -sum(float(np.sum(Cs5[r][k]*M)) for (r,k), M in sd.items() if k in Cs5[r])
    else:
        nz0 = np.flatnonzero(np.abs(tr_vec) > 1e-14)
        ri_0 = np.zeros(len(nz0), np.int64); rj_0 = nz0; rv_0 = tr_vec[nz0]
        qv = np.zeros(nv)
        for vi, bd in enumerate(basis_rho):
            qv[vi] = sum(float(np.sum((G5[k] - Od5.get(k, 0))*M)) for k, M in bd.items() if k in G5)
        for si, sd in enumerate(basis_S):
            qv[n_rho+si] = -sum(float(np.sum(Cs5[r][k]*M)) for (r,k), M in sd.items() if k in Cs5[r])

    ri = np.concatenate([ri_0] + ri_l); rj = np.concatenate([rj_0] + rj_l); rv = np.concatenate([rv_0] + rv_l)
    bl_all = np.concatenate([np.array([1.0])] + bl)
    cones_all = [clarabel.ZeroConeT(1)] + cones
    A = sp.csc_matrix((rv, (ri, rj)), shape=(rc, nv))
    col_nnz = np.diff(A.indptr)
    act = np.flatnonzero(col_nnz > 0); dead = np.flatnonzero(col_nnz == 0)
    max_qd = float(np.max(np.abs(qv[dead]))) if len(dead) else 0.0
    if max_qd > 1e-10:
        print(f"  WARNING: dead column has nonzero obj {max_qd:.3e} -> INFEASIBLE K_c!")
        return None
    A_act = A[:, act]; qv_act = qv[act]; nva = len(act)
    # Remove any linearly dependent columns of A_act (checking qv_act vanishes on ker(A_act)!)
    Ad = A_act.toarray()
    # Row 0 is normalization; check column rank of Ad[1:, :] (the PSD operator A_eq^*!)
    import scipy.linalg as la
    _, R_c, P_c = la.qr(Ad[1:, :], pivoting=True, mode="economic")
    diag_r = np.abs(np.diag(R_c))
    rk_c = int(np.sum(diag_r > 1e-9 * diag_r[0]))
    if rk_c < nva:
        # Check residual of qv_act in ker(Ad[1:, :])!
        piv_c = P_c[:rk_c]
        # Wait: qv_act = c^T y must be 0 whenever Ad[1:] y = 0 <=> qv_act in rowspace(Ad[1:])!
        coef_q, *_ = la.lstsq(Ad[1:, :].T, qv_act)
        q_perp = float(np.linalg.norm(Ad[1:, :].T @ coef_q - qv_act))
        print(f"  [col-reduce] nva={nva} -> rk_c={rk_c} (dropped {nva-rk_c} dep cols! ||qv_perp||={q_perp:.3e})")
        assert q_perp < 1e-6, f"K_c INFEASIBLE: q_perp={q_perp}!"
        A_act = A_act[:, piv_c].tocsc()
        qv_act = qv_act[piv_c]
        nva = rk_c
    st = clarabel.DefaultSettings(); st.verbose = verbose; st.max_iter = 200
    st.max_threads = threads
    st.chordal_decomposition_enable = False
    st.static_regularization_constant = static_reg_eps
    st.tol_gap_abs = tol; st.tol_gap_rel = tol; st.tol_feas = tol
    ts = time.time()
    sol = clarabel.DefaultSolver(sp.csc_matrix((nva,nva)), qv_act, A_act, bl_all, cones_all, st).solve()
    # Unpack W_orth and W_int (in K_int coordinates: Q_k W_orth Q_k^T = K_int (R_k^{-1} W_orth R_k^{-T}) K_int^T!)
    z = np.asarray(sol.z)
    z0 = float(z[0])
    W_orth_map = {}; W_int_map = {}
    mon = sorted(G5.keys()); z16 = np.zeros((16,16))
    rec_d = {k: np.zeros((16,16)) for k in mon}
    rec_c = [{k: np.zeros((16,16)) for k in mon} for _ in range(3)]
    for (fn, gm, vms, r_idx, m, B_list, offs, dh, r_c, kD, off, Q_k, R_k) in unpack:
        zm = z[off:off+kD]; Wo = np.zeros((r_c, r_c))
        iu_r, iu_c = np.triu_indices(r_c); ti = iu_c*(iu_c+1)//2 + iu_r
        Wo[iu_r, iu_c] = zm[ti] / np.where(iu_r == iu_c, 1.0, s2)
        Wo = Wo + Wo.T - np.diag(np.diag(Wo))
        if fix_t1:
            # Dual constraint: A_eq^*(W + s*I) = rhs -> s = -z0 (or +z0)
            pass
        W_orth_map[(fn, r_idx, m)] = Wo
        Rinv = np.linalg.inv(R_k)
        W_int_map[(fn, r_idx, m)] = Rinv @ Wo @ Rinv.T

    if fix_t1:
        s_val = float(sol.obj_val)
        # Check which sign of z0 makes W_tot = Wo + s*I reconstruct G5 - Od5!
        for s_try in (-z0, z0):
            rec_d = {k: np.zeros((16,16)) for k in mon}
            rec_c = [{k: np.zeros((16,16)) for k in mon} for _ in range(3)]
            for (fn, gm, vms, r_idx, m, B_list, offs, dh, r_c, kD, off, Q_k, R_k) in unpack:
                Wo = W_orth_map[(fn, r_idx, m)] + s_try * np.eye(r_c)
                Zf = Q_k @ Wo @ Q_k.T
                P, R, Q = Zf[:dh,:dh], Zf[dh:,dh:], Zf[:dh,dh:]
                sz = len(vms); ld = {}; lq = {}
                for a in range(sz):
                    for b in range(sz):
                        mk = tuple(gm[t]+vms[a][t]+vms[b][t] for t in range(4))
                        bd_ = pt_mask(B_list[a] @ (P[offs[a]:offs[a+1],offs[b]:offs[b+1]] + R[offs[a]:offs[a+1],offs[b]:offs[b+1]]) @ B_list[b].T, m)
                        bq_ = pt_mask(B_list[a] @ Q[offs[a]:offs[a+1],offs[b]:offs[b+1]] @ B_list[b].T, m)
                        ld[mk] = ld[mk]+bd_ if mk in ld else bd_
                        lq[mk] = lq[mk]+bq_ if mk in lq else bq_
                for pi, U, _, mm, cm in rep:
                    r_in = [r for r in range(3) if cm[r][0] == r_idx][0]; tr_c = cm[r_in][1]
                    for k in mon:
                        pk = perm_mon(k, pi)
                        if pk in ld: rec_d[k] += (U.T @ ld[pk] @ U) / 24.0
                        if pk in lq:
                            Mq = U.T @ lq[pk] @ U
                            if tr_c: Mq = Mq.T
                            rec_c[r_in][k] += Mq / 24.0
            mrd = max(np.linalg.norm(G5[k] - Od5.get(k, z16) - rec_d[k]) for k in mon)
            mrc = max(np.linalg.norm(rec_c[r][k] + 0.5*Cs5[r].get(k, z16)) for r in range(3) for k in mon)
            if mrd < 1e-4 and mrc < 1e-4:
                W_final_int = {}
                W_final_orth = {}
                for (fn, gm, vms, r_idx, m, B_list, offs, dh, r_c, kD, off, Q_k, R_k) in unpack:
                    Wo = W_orth_map[(fn, r_idx, m)] + s_try * np.eye(r_c)
                    W_final_orth[(fn, r_idx, m)] = Wo
                    Rinv = np.linalg.inv(R_k)
                    Wi = Rinv @ Wo @ Rinv.T
                    W_final_int[(fn, r_idx, m)] = 0.5 * (Wi + Wi.T)
                me_o = min(float(np.linalg.eigvalsh(W)[0]) for W in W_final_orth.values())
                me_i = min(float(np.linalg.eigvalsh(W)[0]) for W in W_final_int.values())
                print(f"  [FIX_T1] status={sol.status} s*={s_val:+.6e} s_try={s_try:+.6e} max_rd={mrd:.2e} max_rc={mrc:.2e} min_eig(orth)={me_o:+.3e} min_eig(int)={me_i:+.3e} ({time.time()-ts:.2f}s)")
                return s_val, mrd, mrc, W_final_orth, W_final_int
        print(f"  [FIX_T1] status={sol.status} s*={s_val:+.6e} (high res: mrd={mrd:.2e} mrc={mrc:.2e}) ({time.time()-ts:.2f}s)")
        return s_val, mrd, mrc, W_orth_map, W_int_map
    else:
        val = -float(sol.obj_val)
        print(f"  [FREE_T] status={sol.status} val={val:.14f} z0={z0:.14f} ({time.time()-ts:.2f}s)")
        return val, W_orth_map, W_int_map, unpack


def main():
    G5, Od5, Cs5, rep, CANON, slot5_v3, specs = get_deg5_setup()
    mon = sorted(G5.keys())
    basis_rho, basis_S = build_sparse_pf_bases(mon, rep)
    # Start with K_map = identity (in LLL-reduced slot5_v3 coordinates!)
    K_id = {}
    for (fn, gm, vms, r_idx, m) in specs:
        dh = sum(slot5_v3[tuple(gm[t]+2*v[t] for t in range(4))].shape[1] for v in vms)
        K_id[(fn, r_idx, m)] = np.eye(2*dh, dtype=np.int64)

    print("\n=== Step 1: High-precision orthonormalized solve (static_reg=1e-8) to snap EXACT integer kernels! ===")
    val, Wo_map, Wi_map, unpack = solve_with_Kc(
        G5, Od5, Cs5, rep, slot5_v3, specs, K_id, basis_rho, basis_S,
        static_reg_eps=1e-8, tol=1e-12, threads=4, verbose=False, fix_t1=False
    )
    # Snap every single nullspace to exact integer RREF (compute gap in well-conditioned Wo, map kernel via R_k.T)!
    K_snap = {}
    worst_err = 0.0; max_den = 1; tot_rk = 0; tot_dim = 0
    for (fn, gm, vms, r_idx, m, B_list, offs, dh, r_c, kD, off, Q_k, R_k) in unpack:
        Zo = Wo_map[(fn, r_idx, m)]
        Zo = 0.5 * (Zo + Zo.T)
        evs, vecs = np.linalg.eigh(Zo)
        best_ratio = 0.0; nt = 0
        for i in range(len(evs) - 1):
            if evs[i] < 1e-3 and evs[i+1] > 1e-3:
                rat = evs[i+1] / max(abs(evs[i]), 1e-15)
                if rat > best_ratio:
                    best_ratio = rat; nt = i + 1
        assert best_ratio > 20.0, f"Weak gap on {(fn,r_idx,m)}: {best_ratio}, evs={evs}"
        # Zo u = 0 => Wi (R_k.T u) = R_k^{-1} Zo u = 0!
        Nmat = R_k.T @ vecs[:, :nt]  # 2*dh x nt (exact integer coordinates!)
        rr, pivs = rref_float(Nmat.T, tol=1e-3)
        assert rr.shape[0] == nt
        # Snap each entry of rr to small rational!
        rows_int = []
        loc_err = 0.0; loc_den = 1
        for ri in range(nt):
            frs = [Fraction(0) if abs(x) < 1e-4 else Fraction(float(x)).limit_denominator(240) for x in rr[ri]]
            for x, fr in zip(rr[ri], frs):
                loc_err = max(loc_err, abs(float(x) - float(fr)))
                loc_den = max(loc_den, fr.denominator)
            lcm = 1
            for fr in frs: lcm = lcm * fr.denominator // math.gcd(lcm, fr.denominator)
            iv = [int(fr * lcm) for fr in frs]
            g = math.gcd(*[abs(v) for v in iv if v != 0])
            rows_int.append([v // g for v in iv])
        worst_err = max(worst_err, loc_err); max_den = max(max_den, loc_den)
        N_int = np.array(rows_int, dtype=object)  # nt x 2*dh
        # Compute exact integer nullspace K_c of N_int! (so N_int @ K_c == 0!)
        Kc = lll_reduce_cols(int_nullspace_frac(N_int))
        assert Kc.shape == (2*dh, 2*dh - nt)
        # Verify N_int @ Kc == 0 identically!
        prod = N_int @ Kc
        assert all(int(x) == 0 for x in prod.ravel())
        K_snap[(fn, r_idx, m)] = Kc
        tot_dim += 2*dh; tot_rk += Kc.shape[1]
        if loc_err > 1e-4 or best_ratio < 200:
            print(f"  {(fn,r_idx,m)}: dim={2*dh} nt={nt} rk={Kc.shape[1]} gap={best_ratio:.0f}x snap_err={loc_err:.2e} max_den={loc_den} max|Kc|={max(abs(int(x)) for x in Kc.ravel())}")
    print(f"ALL 40 EXACT INTEGER KERNELS SNAPPED! tot_dim={tot_dim} -> tot_rk={tot_rk}, worst_snap_err={worst_err:.3e}, max_den={max_den}")
    max_kc = max(abs(int(x)) for Kc in K_snap.values() for x in Kc.ravel())
    print(f"Max |entry| in LLL-reduced K_snap = {max_kc}")

    print("\n=== Step 2: STRICTLY POSITIVE DEFINITE SOLVE AT *EXACT* t == 1 (EPS = 0)!! ===")
    res = solve_with_Kc(
        G5, Od5, Cs5, rep, slot5_v3, specs, K_snap, basis_rho, basis_S,
        static_reg_eps=1e-10, tol=1e-12, threads=4, verbose=True, fix_t1=True
    )
    if res is not None:
        s_val, mrd, mrc, Wo_f, Wi_f = res
        bdir = "/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round6/rigidity_c2"
        np.savez(f"{bdir}/t1_strict_pd_float.npz",
                 s_val=s_val,
                 **{f"K_{fn}_{r}_{m}": K_snap[(fn,r,m)].astype(np.int64) for (fn,r,m) in K_snap},
                 **{f"W_{fn}_{r}_{m}": Wi_f[(fn,r,m)] for (fn,r,m) in Wi_f})
        print("Saved t1_strict_pd_float.npz!!")


if __name__ == "__main__":
    main()
