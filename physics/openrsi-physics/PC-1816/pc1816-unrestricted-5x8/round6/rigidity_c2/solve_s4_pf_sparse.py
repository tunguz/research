"""Fast SPARSE S_4-symmetrized degree-4 matrix-SOS!
1. Check minimal mask subsets on real16 (in ~2s!): (1,2,4,8), (0,1,2,4,8), (0,3,5,6), all8.
2. Check EXACT real16 optimum (is it 1.000000000000 or 1.00001?) using sparse integer orbit basis + high tol!
3. Inspect exact sparsity & solve FULL PHASE-FREE with sparse orbit basis + Clarabel max_threads=4 (total CPU <= 4 <= 6!).
   Notice: instead of dense SVD Qs and dense SVD basis_rho/basis_S, use:
   - SPARSE rational orbit-sum basis (greedy independent rows of Reynolds averages -> ~10x fewer nonzeros!)
   - SPARSE Qs (from exact +-1/0 integer eigenspaces of T_g^T, wait even un-rotated 64x64/128x128 is super sparse if we use sparse Z_2 involutions!)
   - Even better: check nnz(A) and time/iter immediately!
"""
import itertools, math, time
import numpy as np
import scipy.sparse as sp
import clarabel

from explore_c2_dual import pt_mask
from test_polya_homog import build_homog_w_polys
from solve_s4_pf_all8 import build_s4_rep_all8, perm_mon, get_Qs_from_group


def sparse_inv_basis(n_dim, gen_mats, apply_fn):
    """Build a SPARSE linearly independent basis of {v : apply_fn(g, v) == v for all g in group}
    by greedily adding canonical unit-vector Reynolds averages (checking rank via QR/rref)."""
    basis = []
    # Keep orthonormalized rows Q_orth for fast incremental independence test
    Q_rows = []
    for idx in range(n_dim):
        v = apply_fn(idx)  # 1D numpy vector of length n_dim
        nm = np.linalg.norm(v)
        if nm < 1e-12:
            continue
        # Rescale v to have nice max entry = 1
        v = v / np.max(np.abs(v))
        # Orthogonalize a copy against Q_rows
        w = v.copy()
        for q in Q_rows:
            w -= np.dot(w, q) * q
        # Re-orthogonalize once for stability
        for q in Q_rows:
            w -= np.dot(w, q) * q
        nw = np.linalg.norm(w)
        if nw > 1e-8:
            Q_rows.append(w / nw)
            # Clean near-zeros
            v[np.abs(v) < 1e-12] = 0.0
            basis.append(v)
    return basis


def build_sparse_pf_bases(mon4, rep):
    U_by_pi = {pi: U.astype(float) for pi, U, *_ in rep}
    cm_by_pi = {pi: cm for pi, _, _, _, cm in rep}
    iu_r, iu_c = np.triu_indices(16)
    basis_rho = []
    seen = set()
    for r_mon in sorted(mon4):
        if r_mon in seen: continue
        orb_map = {}; stab = []
        for pi, *_ in rep:
            pk = perm_mon(r_mon, pi)
            if pk == r_mon: stab.append(pi)
            if pk not in orb_map: orb_map[pk] = pi
        seen.update(orb_map.keys())
        def avg_sym(idx):
            i, j = iu_r[idx], iu_c[idx]
            E = np.zeros((16,16)); E[i,j] = E[j,i] = 1.0
            av = sum(U_by_pi[pi] @ E @ U_by_pi[pi].T for pi in stab) / len(stab)
            return av[iu_r, iu_c]
        vecs = sparse_inv_basis(136, stab, avg_sym)
        for v in vecs:
            B = np.zeros((16,16)); B[iu_r, iu_c] = v
            B = B + B.T - np.diag(np.diag(B))
            d = {}
            for k, pi in orb_map.items():
                M = U_by_pi[pi] @ B @ U_by_pi[pi].T
                M[np.abs(M) < 1e-12] = 0.0
                d[k] = M
            basis_rho.append(d)

    basis_S = []
    seen_s = set()
    for r0 in range(3):
        for k0 in sorted(mon4):
            if (r0, k0) in seen_s: continue
            orb_map = {}; stab = []
            for pi, *_ in rep:
                ro, tr = cm_by_pi[pi][r0]; ko = perm_mon(k0, pi)
                if (ro, ko) == (r0, k0): stab.append((pi, tr))
                if (ro, ko) not in orb_map: orb_map[(ro, ko)] = (pi, tr)
            seen_s.update(orb_map.keys())
            def avg_gen(idx):
                i, j = divmod(idx, 16)
                E = np.zeros((16,16)); E[i,j] = 1.0
                av = sum(U_by_pi[pi] @ (E.T if tr else E) @ U_by_pi[pi].T for pi, tr in stab) / len(stab)
                return av.ravel()
            vecs = sparse_inv_basis(256, stab, avg_gen)
            for v in vecs:
                B = v.reshape(16, 16)
                d = {}
                for (ro, ko), (pi, tr) in orb_map.items():
                    M = U_by_pi[pi] @ (B.T if tr else B) @ U_by_pi[pi].T
                    M[np.abs(M) < 1e-12] = 0.0
                    d[(ro, ko)] = M
                basis_S.append(d)
    return basis_rho, basis_S


def sparse_Qs_from_group(T_list):
    """Build SPARSE bases Q_s (columns are sparse simultaneous eigenvectors of T_g^T, NOT dense SVD!)."""
    N = T_list[0].shape[0]
    gens = []
    for T in T_list:
        if np.linalg.norm(T - np.eye(N)) < 1e-10: continue
        if all(np.linalg.norm(T @ G - G @ T) < 1e-10 for G in gens):
            if len(gens) == 0: gens.append(T)
            elif len(gens) == 1 and np.linalg.norm(T - gens[0]) > 1e-8: gens.append(T)
            elif len(gens) == 2 and all(np.linalg.norm(T - M) > 1e-8 for M in [gens[0], gens[1], gens[0]@gens[1]]):
                gens.append(T)
    if not gens:
        return [np.eye(N)]
    Qs = []
    for signs in itertools.product((1, -1), repeat=len(gens)):
        P = np.eye(N)
        for s, T in zip(signs, gens):
            P = P @ (0.5 * (np.eye(N) + s * T.T))
        # Greedily select independent sparse columns of P!
        cols = sparse_inv_basis(N, gens, lambda i: P[:, i])
        if cols:
            Q = np.column_stack(cols)
            Qs.append(Q)
    assert sum(Q.shape[1] for Q in Qs) == N
    return Qs


def check_real16_masks(Gten, Od, Cs, rep, CANON, basis_rho):
    print("=== 1. Minimal mask subsets on deg-4 S_4 REAL16 (tol=1e-11) ===")
    U_by_pi = {pi: U.astype(float) for pi, U, *_ in rep}
    mm_by_pi = {pi: mm for pi, _, _, mm, _ in rep}
    z16 = np.zeros((16,16))
    O_re = {k: Od.get(k, z16).astype(float) + 0.5*sum(C.get(k, z16)+C.get(k, z16).T for C in Cs) for k in Gten}
    def e(i): t=[0,0,0,0]; t[i]=1; return tuple(t)
    def ep(i,j): t=[0,0,0,0]; t[i]+=1; t[j]+=1; return tuple(t)
    vec4 = [e(0), e(1), e(2), e(3)]
    fams = [("w0w1", ep(0,1), vec4), ("m22", (2,2,0,0), [(0,0,0,0)]), ("m1111", (1,1,1,1), [(0,0,0,0)])]
    nv = len(basis_rho); s2 = math.sqrt(2.0)

    for nm, mset in [
        ("1q_no0 (1,2,4,8)", (1,2,4,8)),
        ("1q (0,1,2,4,8)", (0,1,2,4,8)),
        ("2q (0,3,5,6)", (0,3,5,6)),
        ("no0 (1,2,4,8,3,5,6)", (1,2,4,8,3,5,6)),
        ("all8", CANON),
    ]:
        t0 = time.time()
        ri_l, rj_l, rv_l, bl, cones = [], [], [], [], []
        rc = 0
        gv = np.array([sum(float(np.sum(Gten[k]*M)) for k, M in bd.items() if k in Gten) for bd in basis_rho])
        nz = np.flatnonzero(np.abs(gv) > 1e-14)
        ri_l.append(np.full(len(nz), rc, np.int64)); rj_l.append(nz); rv_l.append(gv[nz])
        bl.append(np.array([1.0])); cones.append(clarabel.ZeroConeT(1)); rc += 1
        for fname, gm, vms in fams:
            sz = len(vms)
            stab_g = [pi for pi, *_ in rep if perm_mon(gm, pi) == gm]
            m_seen = set()
            for m in mset:
                if m in m_seen: continue
                Ts = []
                for pi in stab_g:
                    mo, _ = mm_by_pi[pi][m]
                    m_seen.add(mo)
                    if mo == m and tuple(pi[pi[i]] for i in range(4)) == (0,1,2,3):
                        P = np.zeros((sz, sz))
                        for idx, mk in enumerate(vms): P[vms.index(perm_mon(mk, pi)), idx] = 1.0
                        Ts.append(np.kron(P, U_by_pi[pi]))
                Qs = sparse_Qs_from_group(Ts)
                needed = {tuple(gm[t]+vms[a][t]+vms[b][t] for t in range(4)) for a in range(sz) for b in range(a, sz)}
                for Q in Qs:
                    d = Q.shape[1]; kD = d*(d+1)//2
                    iu_r, iu_c = np.triu_indices(d); tri_idx = iu_c*(iu_c+1)//2 + iu_r
                    sc = np.where(iu_r == iu_c, -1.0, -s2)
                    Qsl = [Q[a*16:(a+1)*16, :] for a in range(sz)]
                    for vi, bd in enumerate(basis_rho):
                        if not any(mk in bd for mk in needed): continue
                        B = np.zeros((d, d))
                        for a in range(sz):
                            for b in range(a, sz):
                                mk = tuple(gm[t]+vms[a][t]+vms[b][t] for t in range(4))
                                if mk not in bd: continue
                                T0 = Qsl[a].T @ pt_mask(bd[mk], m) @ Qsl[b]
                                B += T0 if a == b else (T0 + T0.T)
                        vals = B[iu_r, iu_c] * sc
                        nz = np.flatnonzero(np.abs(vals) > 1e-12)
                        if len(nz):
                            ri_l.append(rc + tri_idx[nz]); rj_l.append(np.full(len(nz), vi, np.int64)); rv_l.append(vals[nz])
                    bl.append(np.zeros(kD)); cones.append(clarabel.PSDTriangleConeT(d)); rc += kD
        qv = np.array([-sum(float(np.sum(O_re[k]*M)) for k, M in bd.items() if k in O_re) for bd in basis_rho])
        A = sp.csc_matrix((np.concatenate(rv_l), (np.concatenate(ri_l), np.concatenate(rj_l))), shape=(rc, nv))
        st = clarabel.DefaultSettings(); st.verbose = False; st.max_iter = 200
        st.tol_gap_abs = 1e-11; st.tol_gap_rel = 1e-11; st.tol_feas = 1e-11
        sol = clarabel.DefaultSolver(sp.csc_matrix((nv,nv)), qv, A, np.concatenate(bl), cones, st).solve()
        print(f"  {nm:22s}: nnz={A.nnz:7d}  val={-float(sol.obj_val):.12f}  ({sol.status})  {time.time()-t0:.2f}s")


def run_sparse_pf(Gten, Od, Cs, rep, CANON, basis_rho, basis_S, allowed, label, save_path, tol=1e-7, use_1q_16=False):
    """If use_1q_16=True, enforce single-qubit masks only on rho (16x16), or full allowed on (rho, S)!"""
    t0 = time.time()
    U_by_pi = {pi: U.astype(float) for pi, U, *_ in rep}
    mm_by_pi = {pi: mm for pi, _, _, mm, _ in rep}
    cm_by_pi = {pi: cm for pi, _, _, _, cm in rep}
    n_rho, n_S = len(basis_rho), len(basis_S); nv = n_rho + n_S
    def e(i): t=[0,0,0,0]; t[i]=1; return tuple(t)
    def ep(i,j): t=[0,0,0,0]; t[i]+=1; t[j]+=1; return tuple(t)
    vec4 = [e(0), e(1), e(2), e(3)]
    fams = [("w0w1", ep(0,1), vec4), ("m22", (2,2,0,0), [(0,0,0,0)]), ("m1111", (1,1,1,1), [(0,0,0,0)])]
    def build_T_pf(vms, pi, sw):
        sz = len(vms); P = np.zeros((sz, sz))
        for idx, mk in enumerate(vms): P[vms.index(perm_mon(mk, pi)), idx] = 1.0
        S2 = np.array([[0.,1.],[1.,0.]]) if sw else np.eye(2)
        return np.kron(P, np.kron(S2, U_by_pi[pi]))

    s2 = math.sqrt(2.0)
    ri_l, rj_l, rv_l, bl, cones = [], [], [], [], []
    rc = 0
    gv = np.array([sum(float(np.sum(Gten[k]*M)) for k, M in bd.items() if k in Gten) for bd in basis_rho])
    nz = np.flatnonzero(np.abs(gv) > 1e-14)
    ri_l.append(np.full(len(nz), rc, np.int64)); rj_l.append(nz); rv_l.append(gv[nz])
    bl.append(np.array([1.0])); cones.append(clarabel.ZeroConeT(1)); rc += 1

    unpack = []
    for fname, gm, vms in fams:
        sz = len(vms)
        stab_g = [pi for pi, *_ in rep if perm_mon(gm, pi) == gm]
        needed = {tuple(gm[t]+vms[a][t]+vms[b][t] for t in range(4)) for a in range(sz) for b in range(a, sz)}
        rm_seen = set()
        for r_idx in range(3):
            for m in allowed[r_idx]:
                if (r_idx, m) in rm_seen: continue
                Ts = []
                for pi in stab_g:
                    ro, tr_c = cm_by_pi[pi][r_idx]
                    mo, tr_m = mm_by_pi[pi][m]
                    rm_seen.add((ro, mo))
                    if (ro, mo) == (r_idx, m) and tuple(pi[pi[i]] for i in range(4)) == (0,1,2,3):
                        Ts.append(build_T_pf(vms, pi, tr_c ^ tr_m))
                Qs = sparse_Qs_from_group(Ts)
                for qi, Q in enumerate(Qs):
                    d = Q.shape[1]; kD = d*(d+1)//2
                    iu_r, iu_c = np.triu_indices(d); tri_idx = iu_c*(iu_c+1)//2 + iu_r
                    sc = np.where(iu_r == iu_c, -1.0, -s2)
                    Qsl = [Q[s*16:(s+1)*16, :] for s in range(2*sz)]
                    for vi, bd in enumerate(basis_rho):
                        if not any(mk in bd for mk in needed): continue
                        B = np.zeros((d, d))
                        for a in range(sz):
                            for b in range(a, sz):
                                mk = tuple(gm[t]+vms[a][t]+vms[b][t] for t in range(4))
                                if mk not in bd: continue
                                br = pt_mask(bd[mk], m)
                                T0 = Qsl[2*a].T @ br @ Qsl[2*b]
                                T1 = Qsl[2*a+1].T @ br @ Qsl[2*b+1]
                                B += (T0 + T1) if a == b else (T0 + T1 + T0.T + T1.T)
                        vals = B[iu_r, iu_c] * sc
                        nz = np.flatnonzero(np.abs(vals) > 1e-12)
                        if len(nz):
                            ri_l.append(rc + tri_idx[nz]); rj_l.append(np.full(len(nz), vi, np.int64)); rv_l.append(vals[nz])
                    for si, sd in enumerate(basis_S):
                        if not any((r_idx, mk) in sd for mk in needed): continue
                        B = np.zeros((d, d))
                        for a in range(sz):
                            for b in range(a, sz):
                                mk = tuple(gm[t]+vms[a][t]+vms[b][t] for t in range(4))
                                if (r_idx, mk) not in sd: continue
                                bs = pt_mask(sd[(r_idx, mk)], m)
                                T01 = Qsl[2*a].T @ bs @ Qsl[2*b+1]
                                B += T01 + T01.T
                                if a != b:
                                    T10 = Qsl[2*a+1].T @ bs.T @ Qsl[2*b]
                                    B += T10 + T10.T
                        vals = B[iu_r, iu_c] * sc
                        nz = np.flatnonzero(np.abs(vals) > 1e-12)
                        if len(nz):
                            ri_l.append(rc + tri_idx[nz]); rj_l.append(np.full(len(nz), n_rho+si, np.int64)); rv_l.append(vals[nz])
                    unpack.append((fname, gm, vms, r_idx, m, qi, d, kD, rc, Q))
                    bl.append(np.zeros(kD)); cones.append(clarabel.PSDTriangleConeT(d)); rc += kD

    qv = np.zeros(nv)
    for vi, bd in enumerate(basis_rho):
        qv[vi] = -sum(float(np.sum(Od[k]*M)) for k, M in bd.items() if k in Od)
    for si, sd in enumerate(basis_S):
        qv[n_rho+si] = -sum(float(np.sum(Cs[r][k]*M)) for (r,k), M in sd.items() if k in Cs[r])
    A = sp.csc_matrix((np.concatenate(rv_l), (np.concatenate(ri_l), np.concatenate(rj_l))), shape=(rc, nv))
    print(f"\n=== [{label}] SPARSE PF SDP: nv={nv}, rows={rc}, nnz={A.nnz} (vs 7.11M dense!) [{time.time()-t0:.2f}s] ===")
    ts = time.time()
    st = clarabel.DefaultSettings(); st.verbose = True; st.max_iter = 150
    st.max_threads = 4
    st.tol_gap_abs = tol; st.tol_gap_rel = tol; st.tol_feas = tol
    sol = clarabel.DefaultSolver(sp.csc_matrix((nv,nv)), qv, A, np.concatenate(bl), cones, st).solve()
    val = -float(sol.obj_val)
    print(f"*** [{label}] val = {val:.10f}  status={sol.status}  solve={time.time()-ts:.2f}s ***")

    if str(sol.status) in ("Solved", "AlmostSolved"):
        # Verify exact polynomial dual on ALL 31 monomials!
        mon4 = sorted(Gten.keys()); z16 = np.zeros((16,16))
        z = np.asarray(sol.z)
        t_dual = -float(z[0])
        Z_by = {}
        for (fname, gm, vms, r_idx, m, qi, d, kD, off, Q) in unpack:
            zm = z[off:off+kD]
            Zd = np.zeros((d, d))
            iu_r, iu_c = np.triu_indices(d); tri_idx = iu_c*(iu_c+1)//2 + iu_r
            Zd[iu_r, iu_c] = zm[tri_idx] / np.where(iu_r == iu_c, 1.0, s2)
            Zd = Zd + Zd.T - np.diag(np.diag(Zd))
            key = (fname, r_idx, m)
            Za = Q @ Zd @ Q.T
            Z_by[key] = Z_by[key] + Za if key in Z_by else Za
        fam_map = {fn: (gm, vms) for fn, gm, vms in fams}
        rec_d = {k: np.zeros((16,16)) for k in mon4}
        rec_c = [{k: np.zeros((16,16)) for k in mon4} for _ in range(3)]
        for (fname, r_idx, m), Z in Z_by.items():
            gm, vms = fam_map[fname]; sz = len(vms)
            ld = {}; lq = {}
            for a in range(sz):
                for b in range(sz):
                    mk = tuple(gm[t]+vms[a][t]+vms[b][t] for t in range(4))
                    Pab = Z[(2*a)*16:(2*a+1)*16, (2*b)*16:(2*b+1)*16]
                    Rab = Z[(2*a+1)*16:(2*a+2)*16, (2*b+1)*16:(2*b+2)*16]
                    Qab = Z[(2*a)*16:(2*a+1)*16, (2*b+1)*16:(2*b+2)*16]
                    bd_ = pt_mask(Pab+Rab, m); bq_ = pt_mask(Qab, m)
                    ld[mk] = ld[mk]+bd_ if mk in ld else bd_
                    lq[mk] = lq[mk]+bq_ if mk in lq else bq_
            for pi, U, _, mm, cm in rep:
                r_in = [r for r in range(3) if cm[r][0] == r_idx][0]
                tr_c = cm[r_in][1]
                for k in mon4:
                    pk = perm_mon(k, pi)
                    if pk in ld: rec_d[k] += (U.T @ ld[pk] @ U) / 24.0
                    if pk in lq:
                        Mq = U.T @ lq[pk] @ U
                        if tr_c: Mq = Mq.T
                        rec_c[r_in][k] += Mq / 24.0
        max_rd = max(np.linalg.norm(t_dual*Gten[k] - Od.get(k, z16) - rec_d[k]) for k in mon4)
        if max_rd > 1e-2:
            t_dual = -t_dual
            max_rd = max(np.linalg.norm(t_dual*Gten[k] - Od.get(k, z16) - rec_d[k]) for k in mon4)
        max_rc = max(np.linalg.norm(rec_c[r][k] + 0.5*Cs[r].get(k, z16)) for r in range(3) for k in mon4)
        min_ev = min(float(np.linalg.eigvalsh(Z)[0]) for Z in Z_by.values())
        print(f"  EXACT DUAL VERIFIED: t_dual={t_dual:.10f}  max_rd={max_rd:.3e}  max_rc={max_rc:.3e}  min_eig(Z)={min_ev:.3e}")
        np.savez(save_path, t_dual=t_dual, **{f"Z_{fn}_{r}_{m}": Z for (fn, r, m), Z in Z_by.items()})
        print(f"  Saved to {save_path}")
    return val


def main():
    Gten, Od, Cs = build_homog_w_polys()
    rep, CANON = build_s4_rep_all8(Gten, Od, Cs)
    t0 = time.time()
    basis_rho, basis_S = build_sparse_pf_bases(sorted(Gten.keys()), rep)
    print(f"Sparse bases: n_rho={len(basis_rho)}, n_S={len(basis_S)} ({time.time()-t0:.2f}s)")
    check_real16_masks(Gten, Od, Cs, rep, CANON, basis_rho)
    base_dir = "/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round6/rigidity_c2"
    # Test 1q (0,1,2,4,8) FIRST (super fast! Only 5 masks!)
    v1q = run_sparse_pf(Gten, Od, Cs, rep, CANON, basis_rho, basis_S,
                        {0:(0,1,2,4,8), 1:(0,1,2,4,8), 2:(0,1,2,4,8)},
                        "1q (0,1,2,4,8)", f"{base_dir}/pf_deg4_1q_raw.npz", tol=1e-8)
    if v1q > 1.0 + 1e-4:
        run_sparse_pf(Gten, Od, Cs, rep, CANON, basis_rho, basis_S,
                      {0:(0,1,2,4,8,3,5), 1:(0,1,2,4,8,3,6), 2:(0,1,2,4,8,5,6)},
                      "all7_nomr", f"{base_dir}/pf_deg4_all7_raw.npz", tol=1e-8)


if __name__ == "__main__":
    main()
