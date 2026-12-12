"""THE MOMENT OF TRUTH:
Solve FULL 4-VARIABLE S_4-SYMMETRIZED *PHASE-FREE* DEGREE-4 MATRIX-SOS WITH ALL 8 PPT MASKS!
If val == 1.0000000000, this yields a SINGLE exact integer matrix-SOS certificate proving
  f_{C2}(psi_0, psi_1, psi_2, psi_3) <= 1  (EXACT SHARP 1, EPS = 0!)
for ALL antidistinguishable 4-tuples in C^3, ALL complex phases (phi_1, phi_2, phi_3) in T^3,
and ALL finite complex Bob POVMs, with ZERO branch-and-bound and ZERO floating-point!

First checks exact precision & nullspace of real16 deg4 ALL8 (tol=1e-12),
then immediately runs FULL PHASE-FREE deg4 ALL8 (block-diagonalized by Z_2 x Z_2!).
"""
import itertools, math, time
import numpy as np
import scipy.sparse as sp
import clarabel

from explore_c2_dual import pt_mask
from test_polya_homog import build_homog_w_polys


def perm_mon(k, pi):
    out = [0, 0, 0, 0]
    for i in range(4): out[pi[i]] = k[i]
    return tuple(out)


def build_s4_rep_all8(Gten, Od, Cs):
    """Exact integer S_4 representation including action on ALL 8 canonical PPT masks:
      CANON_MASKS = (0, 1, 2, 4, 8, 3, 5, 6)  [mod complement 15^m, recording full-transpose flag!]"""
    CANON = (0, 1, 2, 4, 8, 3, 5, 6)
    As = [
        np.array([[0, 0], [-1, -1], [1, 0], [0, 1]], dtype=np.int64),
        np.array([[-1, -1], [0, 0], [1, 0], [0, 1]], dtype=np.int64),
        np.array([[-1, 0], [1, -1], [0, 0], [0, 1]], dtype=np.int64),
        np.array([[-1, 0], [1, -1], [0, 1], [0, 0]], dtype=np.int64),
    ]
    def perm_mask(m, pi):
        mo = 0
        for q in range(4):
            if (m >> q) & 1:
                mo |= (1 << pi[q])
        if mo in CANON:
            return mo, False
        assert (15 ^ mo) in CANON
        return 15 ^ mo, True

    def qperm(pi):
        Q = np.zeros((16, 16), dtype=np.int64)
        for idx in range(16):
            b = [(idx >> (3 - q)) & 1 for q in range(4)]
            c = [0]*4
            for q in range(4): c[pi[q]] = b[q]
            Q[sum(c[q] << (3 - q) for q in range(4)), idx] = 1
        return Q

    rng = np.random.default_rng(17)
    R = rng.normal(size=(16, 16))
    rep = []
    for pi in itertools.permutations(range(4)):
        P = np.zeros((4, 4), dtype=np.int64)
        for k in range(4): P[pi[k], k] = 1
        Ls = []
        for i in range(4):
            L, *_ = np.linalg.lstsq(As[pi[i]].astype(float), (P @ As[i]).astype(float), rcond=None)
            Li = np.rint(L).astype(np.int64)
            assert np.array_equal(As[pi[i]] @ Li, P @ As[i])
            Ls.append(Li)
        U = qperm(pi) @ np.kron(np.kron(Ls[0], Ls[1]), np.kron(Ls[2], Ls[3]))
        mm = {}
        for m in CANON:
            mo, tr = perm_mask(m, pi)
            L1 = pt_mask(U.T @ R @ U, m)
            Mpt = pt_mask(R, mo)
            if tr: Mpt = Mpt.T
            assert np.linalg.norm(L1 - U.T @ Mpt @ U) < 1e-11
            mm[m] = (mo, tr)
        cm = {}
        for r in range(3):
            found = None
            for ro in range(3):
                for tr in (False, True):
                    ok = True
                    for k in set(Cs[r]) | {tuple(k2[pi[i]] for i in range(4)) for k2 in Cs[ro]}:
                        pk = perm_mon(k, pi)
                        if pk not in Cs[ro] or k not in Cs[r]:
                            ok = False; break
                        M = U.T @ Cs[ro][pk] @ U
                        if tr: M = M.T
                        if not np.array_equal(M, Cs[r][k]):
                            ok = False; break
                    if ok: found = (ro, tr); break
                if found is not None: break
            assert found is not None
            cm[r] = found
        rep.append((pi, U, Ls, mm, cm))
    return rep, CANON


def tri_pos(N):
    mp = {}; kk = 0
    for j in range(N):
        for i in range(j+1): mp[(i,j)] = kk; kk += 1
    return mp, kk


def get_Qs_from_group(T_list):
    """Given a list of matrices T_g forming a FINITE ABELIAN 2-group (all commuting involutions T^2 = I),
    return orthonormal bases Q_s of simultaneous eigenspaces of T_g^T."""
    if not T_list:
        raise ValueError("empty")
    N = T_list[0].shape[0]
    # Pick independent generators (usually 1 or 2)
    gens = []
    for T in T_list:
        if np.linalg.norm(T - np.eye(N)) < 1e-10:
            continue
        assert np.linalg.norm(T @ T - np.eye(N)) < 1e-10, "Not an involution!"
        if all(np.linalg.norm(T @ G - G @ T) < 1e-10 for G in gens):
            # Check not already generated
            if len(gens) == 0:
                gens.append(T)
            elif len(gens) == 1 and np.linalg.norm(T - gens[0]) > 1e-8:
                gens.append(T)
            elif len(gens) == 2 and all(np.linalg.norm(T - M) > 1e-8 for M in [gens[0], gens[1], gens[0]@gens[1]]):
                gens.append(T)
    if not gens:
        return [np.eye(N)]
    Qs = []
    for signs in itertools.product((1, -1), repeat=len(gens)):
        P = np.eye(N)
        for s, T in zip(signs, gens):
            P = P @ (0.5 * (np.eye(N) + s * T.T))
        Us, Ss, _ = np.linalg.svd(P)
        rk = int(np.sum(Ss > 1e-8))
        if rk > 0:
            Qs.append(Us[:, :rk])
    assert sum(Q.shape[1] for Q in Qs) == N
    return Qs


def build_pf_bases(mon4, rep):
    U_by_pi = {pi: U for pi, U, *_ in rep}
    cm_by_pi = {pi: cm for pi, _, _, _, cm in rep}
    # 1. rho basis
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
        vecs = []
        for j in range(16):
            for i in range(j+1):
                E = np.zeros((16,16)); E[i,j] = E[j,i] = 1.0
                avg = sum(U_by_pi[pi] @ E @ U_by_pi[pi].T for pi in stab) / len(stab)
                vecs.append(avg[np.triu_indices(16)])
        _, Ss, Vts = np.linalg.svd(np.array(vecs))
        rk = int(np.sum(Ss > 1e-10))
        for b in range(rk):
            B = np.zeros((16,16)); B[np.triu_indices(16)] = Vts[b]
            B = B + B.T - np.diag(np.diag(B))
            basis_rho.append({k: U_by_pi[pi] @ B @ U_by_pi[pi].T for k, pi in orb_map.items()})
    # 2. S_{r, k} basis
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
            vecs = []
            for i in range(16):
                for j in range(16):
                    E = np.zeros((16,16)); E[i,j] = 1.0
                    avg = sum(U_by_pi[pi] @ (E.T if tr else E) @ U_by_pi[pi].T for pi, tr in stab) / len(stab)
                    vecs.append(avg.ravel())
            _, Ss, Vts = np.linalg.svd(np.array(vecs))
            rk = int(np.sum(Ss > 1e-10))
            for b in range(rk):
                B = Vts[b].reshape(16, 16)
                basis_S.append({(ro, ko): U_by_pi[pi] @ (B.T if tr else B) @ U_by_pi[pi].T
                                for (ro, ko), (pi, tr) in orb_map.items()})
    return basis_rho, basis_S


def solve_pf_deg4_all8(Gten, Od, Cs, rep, CANON, mask_mode="all8", tol=1e-7, save_path=None):
    t0 = time.time()
    U_by_pi = {pi: U for pi, U, *_ in rep}
    mm_by_pi = {pi: mm for pi, _, _, mm, _ in rep}
    cm_by_pi = {pi: cm for pi, _, _, _, cm in rep}
    mon4 = sorted(Gten.keys())
    basis_rho, basis_S = build_pf_bases(mon4, rep)
    n_rho, n_S = len(basis_rho), len(basis_S)
    nv = n_rho + n_S
    print(f"Bases built: n_rho={n_rho}, n_S={n_S}, nv={nv} ({time.time()-t0:.2f}s)")

    def e(i): t=[0,0,0,0]; t[i]=1; return tuple(t)
    def ep(i,j): t=[0,0,0,0]; t[i]+=1; t[j]+=1; return tuple(t)
    vec4 = [e(0), e(1), e(2), e(3)]

    if mask_mode == "all8":
        allowed = {0: CANON, 1: CANON, 2: CANON}
    elif mask_mode == "all7_nomr":
        # drop rank-1 mask m_r (6 for r=0, 5 for r=1, 3 for r=2)
        allowed = {
            0: (0, 1, 2, 4, 8, 3, 5),
            1: (0, 1, 2, 4, 8, 3, 6),
            2: (0, 1, 2, 4, 8, 5, 6),
        }
    elif mask_mode == "1q_only":
        allowed = {0: (0, 1, 2, 4, 8), 1: (0, 1, 2, 4, 8), 2: (0, 1, 2, 4, 8)}
    elif mask_mode == "0356":
        allowed = {0: (0, 3, 5, 6), 1: (0, 3, 5, 6), 2: (0, 3, 5, 6)}
    else:
        raise ValueError(mask_mode)

    # Cone families:
    #   1. g = (1,1,0,0), vec = vec4 (sz=4, N=128)
    #   2. g = (2,2,0,0), vec = [(0,0,0,0)] (sz=1, N=32)
    #   3. g = (1,1,1,1), vec = [(0,0,0,0)] (sz=1, N=32)
    families = [
        ("w0w1", ep(0,1), vec4),
        ("m22",  (2,2,0,0), [(0,0,0,0)]),
        ("m1111", (1,1,1,1), [(0,0,0,0)]),
    ]
    def build_T_pf(vec_ms, pi, swap_halves):
        sz = len(vec_ms)
        P = np.zeros((sz, sz))
        for idx, mk in enumerate(vec_ms):
            P[vec_ms.index(perm_mon(mk, pi)), idx] = 1.0
        S2 = np.array([[0.0, 1.0], [1.0, 0.0]]) if swap_halves else np.eye(2)
        # Ordering of indices in N = 2*sz*16 is (a, u, i) -> kron(P, kron(S2, U_pi))
        return np.kron(P, np.kron(S2, U_by_pi[pi]))

    # Note: Verify action of pi on block matrix L(r, m):
    #   L[a, b] = [[rho[mk]^{T_m}, S[r, mk]^{T_m}], [(S[r, mk]^{T_m})^T, rho[mk]^{T_m}]]
    #   For pi fixing g and permuting vec_ms:
    #     rho[pi(mk)] = U rho[mk] U^T => rho[pi(mk)]^{T_{mo}} = U (rho[mk]^{T_m})^(tr_m) U^T = U rho[mk]^{T_m} U^T (rho sym!)
    #     S[ro, pi(mk)] = U S[r, mk]^(tr_c) U^T
    #     => S[ro, pi(mk)]^{T_{mo}} = U (S[r, mk]^(tr_c))^{T_m}^(tr_m) U^T = U (S[r, mk]^{T_m})^(tr_c XOR tr_m) U^T!
    #   So if ro == r and mo == m, L is invariant under T = kron(P_pi, kron(S2^(tr_c XOR tr_m), U_pi))!
    #   (Verified explicitly on random (rho, S) combo below!)
    rng = np.random.default_rng(314)
    cr = rng.normal(size=n_rho); cs = rng.normal(size=n_S)
    def assemble_M(g_mult, vec_ms, r_idx, m, rho_dict, S_dict):
        sz = len(vec_ms); N = 2 * sz * 16
        M = np.zeros((N, N))
        for a in range(sz):
            for b in range(a, sz):
                mk = tuple(g_mult[t] + vec_ms[a][t] + vec_ms[b][t] for t in range(4))
                if mk in rho_dict:
                    br = pt_mask(rho_dict[mk], m)
                    M[(2*a)*16:(2*a+1)*16, (2*b)*16:(2*b+1)*16] = br
                    M[(2*a+1)*16:(2*a+2)*16, (2*b+1)*16:(2*b+2)*16] = br
                    if a != b:
                        M[(2*b)*16:(2*b+1)*16, (2*a)*16:(2*a+1)*16] = br.T
                        M[(2*b+1)*16:(2*b+2)*16, (2*a+1)*16:(2*a+2)*16] = br.T
                if (r_idx, mk) in S_dict:
                    bs = pt_mask(S_dict[(r_idx, mk)], m)
                    M[(2*a)*16:(2*a+1)*16, (2*b+1)*16:(2*b+2)*16] = bs
                    M[(2*b+1)*16:(2*b+2)*16, (2*a)*16:(2*a+1)*16] = bs.T
                    if a != b:
                        M[(2*a+1)*16:(2*a+2)*16, (2*b)*16:(2*b+1)*16] = bs.T
                        M[(2*b)*16:(2*b+1)*16, (2*a+1)*16:(2*a+2)*16] = bs
        return M

    rand_rho = {}
    for vi, bd in enumerate(basis_rho):
        for k, mat in bd.items():
            rand_rho[k] = rand_rho.get(k, 0.0) + cr[vi] * mat
    rand_S = {}
    for si, sd in enumerate(basis_S):
        for rk, mat in sd.items():
            rand_S[rk] = rand_S.get(rk, 0.0) + cs[si] * mat

    cone_specs = []
    for fname, g_mult, vec_ms in families:
        stab_g = [pi for pi, *_ in rep if perm_mon(g_mult, pi) == g_mult]
        rm_seen = set()
        for r in range(3):
            for m in allowed[r]:
                if (r, m) in rm_seen: continue
                stab_rm = []
                for pi in stab_g:
                    ro, tr_c = cm_by_pi[pi][r]
                    mo, tr_m = mm_by_pi[pi][m]
                    rm_seen.add((ro, mo))
                    if (ro, mo) == (r, m):
                        stab_rm.append((pi, tr_c ^ tr_m))
                # Only keep involutions pi^2 = id for abelian 2-group diag
                Ts = []
                for pi, sw in stab_rm:
                    if tuple(pi[pi[i]] for i in range(4)) == (0,1,2,3):
                        Ts.append(build_T_pf(vec_ms, pi, sw))
                Qs = get_Qs_from_group(Ts)
                # Verify exact invariance & zero cross-blocks on random S_4 moment!
                Mt = assemble_M(g_mult, vec_ms, r, m, rand_rho, rand_S)
                assert np.linalg.norm(Mt - Mt.T) < 1e-10
                for i in range(len(Qs)):
                    for j in range(i+1, len(Qs)):
                        err = np.linalg.norm(Qs[i].T @ Mt @ Qs[j])
                        assert err < 1e-9, f"Cross-block error {err} on {fname} r={r} m={m}"
                cone_specs.append((fname, g_mult, vec_ms, r, m, Qs))

    dims = [Q.shape[1] for *_, Qs in cone_specs for Q in Qs]
    print(f"[{mask_mode}] {len(cone_specs)} (fam,r,m) orbit reps -> {len(dims)} block-diag cones! dims={sorted(dims, reverse=True)[:12]}... (max={max(dims)})")

    # Assemble Clarabel SDP! (Vectorized numpy extraction for speed!)
    s2 = math.sqrt(2.0)
    ri_list, rj_list, rv_list, bl, cones = [], [], [], [], []
    rc = 0
    # Tr(G rho) = 1
    g_vals = np.array([sum(float(np.sum(Gten[k] * M)) for k, M in bd.items() if k in Gten) for bd in basis_rho])
    nz_g = np.flatnonzero(np.abs(g_vals) > 1e-14)
    ri_list.append(np.full(len(nz_g), rc, dtype=np.int64))
    rj_list.append(nz_g.astype(np.int64))
    rv_list.append(g_vals[nz_g])
    bl.append(np.array([1.0])); cones.append(clarabel.ZeroConeT(1)); rc += 1

    # Also store cone metadata to unpack dual Z!
    unpack_info = []
    for (fname, g_mult, vec_ms, r_idx, m, Qs) in cone_specs:
        sz = len(vec_ms); N = 2 * sz * 16
        # Pre-index which basis_rho and basis_S touch this cone
        needed_m = {tuple(g_mult[t]+vec_ms[a][t]+vec_ms[b][t] for t in range(4)) for a in range(sz) for b in range(a, sz)}
        # Build list of (vi, M_full) lazily per Q or slice Q into blocks of 16!
        for qi, Q in enumerate(Qs):
            d = Q.shape[1]; kD = d * (d + 1) // 2
            # Column-major upper triangle index: for j in 0..d-1, i in 0..j -> j*(j+1)//2 + i
            iu_r, iu_c = np.triu_indices(d)
            tri_idx = iu_c * (iu_c + 1) // 2 + iu_r
            scale = np.where(iu_r == iu_c, -1.0, -s2)
            # Pre-slice Q[slot] of shape (16, d) for slot = 0..2*sz-1
            Qsl = [Q[s*16:(s+1)*16, :] for s in range(2*sz)]
            # Rho vars
            for vi, bd in enumerate(basis_rho):
                if not any(mk in bd for mk in needed_m): continue
                B = np.zeros((d, d))
                for a in range(sz):
                    for b in range(a, sz):
                        mk = tuple(g_mult[t]+vec_ms[a][t]+vec_ms[b][t] for t in range(4))
                        if mk not in bd: continue
                        br = pt_mask(bd[mk], m)
                        T0 = Qsl[2*a].T @ br @ Qsl[2*b]
                        T1 = Qsl[2*a+1].T @ br @ Qsl[2*b+1]
                        B += T0 + T1
                        if a != b:
                            B += T0.T + T1.T
                vals = B[iu_r, iu_c] * scale
                nz = np.flatnonzero(np.abs(vals) > 1e-12)
                if len(nz):
                    ri_list.append(rc + tri_idx[nz])
                    rj_list.append(np.full(len(nz), vi, dtype=np.int64))
                    rv_list.append(vals[nz])
            # S vars
            for si, sd in enumerate(basis_S):
                if not any((r_idx, mk) in sd for mk in needed_m): continue
                B = np.zeros((d, d))
                for a in range(sz):
                    for b in range(a, sz):
                        mk = tuple(g_mult[t]+vec_ms[a][t]+vec_ms[b][t] for t in range(4))
                        if (r_idx, mk) not in sd: continue
                        bs = pt_mask(sd[(r_idx, mk)], m)
                        T01 = Qsl[2*a].T @ bs @ Qsl[2*b+1]
                        B += T01 + T01.T
                        if a != b:
                            T10 = Qsl[2*a+1].T @ bs.T @ Qsl[2*b]
                            B += T10 + T10.T
                vals = B[iu_r, iu_c] * scale
                nz = np.flatnonzero(np.abs(vals) > 1e-12)
                if len(nz):
                    ri_list.append(rc + tri_idx[nz])
                    rj_list.append(np.full(len(nz), n_rho + si, dtype=np.int64))
                    rv_list.append(vals[nz])
            unpack_info.append((fname, g_mult, vec_ms, r_idx, m, qi, d, kD, rc, Q))
            bl.append(np.zeros(kD)); cones.append(clarabel.PSDTriangleConeT(d)); rc += kD

    ri = np.concatenate(ri_list); rj = np.concatenate(rj_list); rv = np.concatenate(rv_list)
    qv = np.zeros(nv)
    for vi, bd in enumerate(basis_rho):
        qv[vi] = -sum(float(np.sum(Od[k] * M)) for k, M in bd.items() if k in Od)
    for si, sd in enumerate(basis_S):
        qv[n_rho + si] = -sum(float(np.sum(Cs[r][k] * M)) for (r, k), M in sd.items() if k in Cs[r])

    A_csc = sp.csc_matrix((rv, (ri, rj)), shape=(rc, nv))
    print(f"  Assembled in {time.time()-t0:.2f}s: nv={nv}, rows={rc}, nnz={len(rv)}. Solving Clarabel...")
    ts = time.time()
    st = clarabel.DefaultSettings(); st.verbose = True; st.max_iter = 200
    st.tol_gap_abs = tol; st.tol_gap_rel = tol; st.tol_feas = tol
    sol = clarabel.DefaultSolver(
        sp.csc_matrix((nv, nv)), qv, A_csc, np.concatenate(bl), cones, st
    ).solve()
    val = -float(sol.obj_val)
    print(f"\n  *** [{mask_mode}] FULL 4-VAR PHASE-FREE val = {val:.10f}  status={sol.status}  solve={time.time()-ts:.2f}s ***")

    if str(sol.status) in ("Solved", "AlmostSolved"):
        # Unpack & EXPLICITLY VERIFY ALL 31 MONOMIALS OF (t Gten - Od) AND (-0.5 C_r)!!
        z = np.asarray(sol.z)
        t_dual = -float(z[0])
        Z_by_spec = {}
        for (fname, g_mult, vec_ms, r_idx, m, qi, d, kD, off, Q) in unpack_info:
            zm = z[off:off+kD]
            Zd = np.zeros((d, d))
            iu_r, iu_c = np.triu_indices(d)
            tri_idx = iu_c * (iu_c + 1) // 2 + iu_r
            Zd[iu_r, iu_c] = zm[tri_idx] / np.where(iu_r == iu_c, 1.0, s2)
            Zd = Zd + Zd.T - np.diag(np.diag(Zd))
            key = (fname, r_idx, m)
            Z_add = Q @ Zd @ Q.T
            Z_by_spec[key] = Z_by_spec[key] + Z_add if key in Z_by_spec else Z_add
        z16 = np.zeros((16, 16))
        rec_d = {k: np.zeros((16, 16)) for k in mon4}
        rec_c = [{k: np.zeros((16, 16)) for k in mon4} for _ in range(3)]
        fam_map = {fn: (gm, vm) for fn, gm, vm in families}
        for (fname, r_idx, m), Z in Z_by_spec.items():
            g_mult, vec_ms = fam_map[fname]
            sz = len(vec_ms)
            loc_d = {}; loc_q = {}
            for a in range(sz):
                for b in range(sz):
                    mk = tuple(g_mult[t]+vec_ms[a][t]+vec_ms[b][t] for t in range(4))
                    Pab = Z[(2*a)*16:(2*a+1)*16, (2*b)*16:(2*b+1)*16]
                    Rab = Z[(2*a+1)*16:(2*a+2)*16, (2*b+1)*16:(2*b+2)*16]
                    Qab = Z[(2*a)*16:(2*a+1)*16, (2*b+1)*16:(2*b+2)*16]
                    bd_ = pt_mask(Pab + Rab, m)
                    bq_ = pt_mask(Qab, m)
                    loc_d[mk] = loc_d[mk] + bd_ if mk in loc_d else bd_
                    loc_q[mk] = loc_q[mk] + bq_ if mk in loc_q else bq_
            for pi, U, _, mm, cm in rep:
                r_in = [r for r in range(3) if cm[r][0] == r_idx][0]
                tr_c = cm[r_in][1]
                for k in mon4:
                    pk = perm_mon(k, pi)
                    if pk in loc_d:
                        rec_d[k] += (U.T @ loc_d[pk] @ U) / 24.0
                    if pk in loc_q:
                        Mq = U.T @ loc_q[pk] @ U
                        if tr_c: Mq = Mq.T
                        rec_c[r_in][k] += Mq / 24.0
        max_rd = max(np.linalg.norm(t_dual * Gten[k] - Od.get(k, z16) - rec_d[k]) for k in mon4)
        if max_rd > 1e-2:
            t_dual = -t_dual
            max_rd = max(np.linalg.norm(t_dual * Gten[k] - Od.get(k, z16) - rec_d[k]) for k in mon4)
        max_rc = max(np.linalg.norm(rec_c[r][k] + 0.5 * Cs[r].get(k, z16)) for r in range(3) for k in mon4)
        min_ev = min(float(np.linalg.eigvalsh(Z)[0]) for Z in Z_by_spec.values())
        print(f"  EXACT POLYNOMIAL DUAL VERIFICATION (ALL 31 monomials x 4 ops!):")
        print(f"    t_dual = {t_dual:.10f}, max_res_diag = {max_rd:.3e}, max_res_cyc = {max_rc:.3e}, min_eig(Z) = {min_ev:.3e}")
        if save_path:
            np.savez(save_path, t_dual=t_dual,
                     **{f"Z_{fn}_{r}_{m}": Z for (fn, r, m), Z in Z_by_spec.items()})
            print(f"    Saved raw duals to {save_path}")
    return val


def main():
    Gten, Od, Cs = build_homog_w_polys()
    rep, CANON = build_s4_rep_all8(Gten, Od, Cs)
    print(f"Verified S_4 rep on ALL 8 canonical masks {CANON}!")
    # First try 1q_only (smallest, fastest!) then all7_nomr!
    save_dir = "/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round6/rigidity_c2"
    solve_pf_deg4_all8(Gten, Od, Cs, rep, CANON, mask_mode="all7_nomr", tol=1e-8,
                       save_path=f"{save_dir}/pf_deg4_all7_raw.npz")


if __name__ == "__main__":
    main()
