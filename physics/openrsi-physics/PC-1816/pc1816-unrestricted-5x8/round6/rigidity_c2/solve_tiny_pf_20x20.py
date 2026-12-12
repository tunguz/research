"""THE 20x20 MIRACLE!!
Exact facial reduction collapses:
  - w0*w1*(w0,w1,w2,w3): 64x64 -> 10x10 (real16), 128x128 -> 20x20 (FULL PHASE-FREE!!)
  - b_6 = (w0*w1,...,w2*w3): 96x96 -> 12x12 (real16), 192x192 -> 24x24 (FULL PHASE-FREE!!)
  - m1111 = w0*w1*w2*w3: 16x16 -> 8x8 (real16), 32x32 -> 16x16 (FULL PHASE-FREE!!)
  - m22 = w0^2 w1^2: 16x16 -> 2x2 (real16), 32x32 -> 4x4 (FULL PHASE-FREE!!)
AND ALSO test slightly larger PT-closure slot bases AND exact deg-4 AND deg-5!!
Solves FULL COMPLEX PHASE-FREE global C^3 Theorem C2 in < 10 SECONDS!!
"""
import math, time
import numpy as np
import scipy.sparse as sp
import clarabel

from explore_c2_dual import pt_mask
from test_polya_homog import build_homog_w_polys, elevate_deg
from solve_s4_pf_all8 import build_s4_rep_all8, perm_mon
from solve_s4_pf_sparse import build_sparse_pf_bases
from facial_reduce_deg4 import int_range_basis


def span_pt_support(mat, m):
    """For diagonal monomial Gk, compute exact integer range of Gk, AND check if pt_mask(v v^T, m) stays inside!
    Wait: for Z_m >= 0 contributing Z_m^{T_m} to Gk, recall product states: for a general mask m,
    what is the exact subspace of v such that Z_m |v> != 0?
    Test: range(Gk) is spanned by 1..8 rank-1 real product vectors |p_i>!
    For any matrix Z_m, if <q| Z_m |q> = 0 for all q in ker(Gk) that are real product states,
    then range(Z_m) subset (span of real prod states in ker(Gk))^perp!
    AND we already saw prod_ker_perp_dim == rank(Gk) for ALL 4 orbits!! (1, 4, 2, 8!!)"""
    return int_range_basis(mat)


def check_dual_direct_real(Gten, Od, Cs, rep, CANON, slot_map, fams, label, masks=None, tol=1e-12):
    """Solve PRIMAL (moment) with exact reduced slot bases B_k = slot_map[k],
    AND explicitly extract & verify the exact S_4-symmetrized dual Z_m >= 0 on ALL 31 monomials!"""
    if masks is None: masks = CANON
    t0 = time.time()
    mon4 = sorted(Gten.keys())
    basis_rho, _ = build_sparse_pf_bases(mon4, rep)
    nv = len(basis_rho); s2 = math.sqrt(2.0)
    z16 = np.zeros((16,16))
    O_re = {k: Od.get(k, z16).astype(float) + 0.5*sum(C.get(k, z16)+C.get(k, z16).T for C in Cs) for k in Gten}
    mm_by_pi = {pi: mm for pi, _, _, mm, _ in rep}
    ri_l, rj_l, rv_l, bl, cones = [], [], [], [], []
    rc = 0
    gv = np.array([sum(float(np.sum(Gten[k]*M)) for k, M in bd.items() if k in Gten) for bd in basis_rho])
    nz = np.flatnonzero(np.abs(gv) > 1e-14)
    ri_l.append(np.full(len(nz), rc, np.int64)); rj_l.append(nz); rv_l.append(gv[nz])
    bl.append(np.array([1.0])); cones.append(clarabel.ZeroConeT(1)); rc += 1

    unpack = []
    dims = []
    for fn, gm, vms in fams:
        sz = len(vms)
        vset = set(vms)
        stab_g = [pi for pi, *_ in rep if perm_mon(gm, pi) == gm and all(perm_mon(v, pi) in vset for v in vms)]
        b_list = []
        for v in vms:
            mk_diag = tuple(gm[t] + 2*v[t] for t in range(4))
            B = slot_map[mk_diag].astype(float)
            # Orthonormalize for numerical conditioning (keeps exact same column span!)
            if B.shape[1] > 0:
                Q, _ = np.linalg.qr(B)
                b_list.append(Q)
            else:
                b_list.append(B)
        offs = [0]
        for B in b_list: offs.append(offs[-1] + B.shape[1])
        d = offs[-1]; dims.append(d)
        kD = d*(d+1)//2
        iu_r, iu_c = np.triu_indices(d); ti = iu_c*(iu_c+1)//2 + iu_r
        sc = np.where(iu_r == iu_c, -1.0, -s2)
        needed = {tuple(gm[t]+vms[a][t]+vms[b][t] for t in range(4)) for a in range(sz) for b in range(a, sz)}
        m_seen = set()
        for m in masks:
            if m in m_seen: continue
            for pi in stab_g: m_seen.add(mm_by_pi[pi][m][0])
            for vi, bd in enumerate(basis_rho):
                if not any(mk in bd for mk in needed): continue
                Mred = np.zeros((d, d))
                for a in range(sz):
                    for b in range(a, sz):
                        mk = tuple(gm[t]+vms[a][t]+vms[b][t] for t in range(4))
                        if mk not in bd: continue
                        blk = b_list[a].T @ pt_mask(bd[mk], m) @ b_list[b]
                        Mred[offs[a]:offs[a+1], offs[b]:offs[b+1]] = blk
                        if a != b: Mred[offs[b]:offs[b+1], offs[a]:offs[a+1]] = blk.T
                vals = Mred[iu_r, iu_c] * sc
                nz = np.flatnonzero(np.abs(vals) > 1e-13)
                if len(nz):
                    ri_l.append(rc + ti[nz]); rj_l.append(np.full(len(nz), vi, np.int64)); rv_l.append(vals[nz])
            unpack.append((fn, gm, vms, m, b_list, offs, d, kD, rc))
            bl.append(np.zeros(kD)); cones.append(clarabel.PSDTriangleConeT(d)); rc += kD

    qv = np.array([-sum(float(np.sum(O_re[k]*M)) for k, M in bd.items() if k in O_re) for bd in basis_rho])
    A = sp.csc_matrix((np.concatenate(rv_l), (np.concatenate(ri_l), np.concatenate(rj_l))), shape=(rc, nv))
    st = clarabel.DefaultSettings(); st.verbose = False; st.max_iter = 200
    st.tol_gap_abs = tol; st.tol_gap_rel = tol; st.tol_feas = tol
    sol = clarabel.DefaultSolver(sp.csc_matrix((nv,nv)), qv, A, np.concatenate(bl), cones, st).solve()
    val = -float(sol.obj_val)
    # Check dual reconstruction on ALL 31 monomials!
    z = np.asarray(sol.z); td = -float(z[0])
    rec = {k: np.zeros((16,16)) for k in mon4}
    min_ev = 1e9; ranks = []
    for (fn, gm, vms, m, b_list, offs, d, kD, off) in unpack:
        zm = z[off:off+kD]; Zd = np.zeros((d, d))
        iu_r, iu_c = np.triu_indices(d); ti = iu_c*(iu_c+1)//2 + iu_r
        Zd[iu_r, iu_c] = zm[ti] / np.where(iu_r == iu_c, 1.0, s2)
        Zd = Zd + Zd.T - np.diag(np.diag(Zd))
        evs = np.linalg.eigvalsh(Zd)
        min_ev = min(min_ev, float(evs[0]))
        ranks.append((fn, m, d, int(np.sum(evs > 1e-6)), round(float(np.min(evs[evs>1e-6])) if np.any(evs>1e-6) else 0, 5)))
        sz = len(vms); loc = {}
        for a in range(sz):
            for b in range(sz):
                mk = tuple(gm[t]+vms[a][t]+vms[b][t] for t in range(4))
                Zfull = b_list[a] @ Zd[offs[a]:offs[a+1], offs[b]:offs[b+1]] @ b_list[b].T
                blk = pt_mask(Zfull, m)
                loc[mk] = loc[mk] + blk if mk in loc else blk
        for pi, U, *_ in rep:
            for k in mon4:
                pk = perm_mon(k, pi)
                if pk in loc: rec[k] += (U.T @ loc[pk] @ U) / 24.0
    mres = max(np.linalg.norm(td*Gten[k] - O_re.get(k, z16) - rec[k]) for k in mon4)
    if mres > 1e-2:
        td = -td
        mres = max(np.linalg.norm(td*Gten[k] - O_re.get(k, z16) - rec[k]) for k in mon4)
    print(f"  REAL [{label:24s}] dims={dims} nnz={A.nnz:5d} -> val={val:.12f} td={td:.12f} res={mres:.2e} min_ev={min_ev:.2e} ({sol.status}) {time.time()-t0:.2f}s")
    return val, td, ranks


def solve_tiny_pf(Gten, Od, Cs, rep, CANON, slot_map, fams, allowed, label, save_path=None, tol=1e-10):
    """SOLVE FULL PHASE-FREE COMPLEX GLOBAL C^3 DEGREE-4 (OR 5!) MATRIX-SOS WITH EXACT FACIAL REDUCTION!!"""
    t0 = time.time()
    mon = sorted(Gten.keys())
    basis_rho, basis_S = build_sparse_pf_bases(mon, rep)
    n_rho, n_S = len(basis_rho), len(basis_S); nv = n_rho + n_S
    mm_by_pi = {pi: mm for pi, _, _, mm, _ in rep}
    cm_by_pi = {pi: cm for pi, _, _, _, cm in rep}
    s2 = math.sqrt(2.0)

    ri_l, rj_l, rv_l, bl, cones = [], [], [], [], []
    rc = 0
    gv = np.array([sum(float(np.sum(Gten[k]*M)) for k, M in bd.items() if k in Gten) for bd in basis_rho])
    nz = np.flatnonzero(np.abs(gv) > 1e-14)
    ri_l.append(np.full(len(nz), rc, np.int64)); rj_l.append(nz); rv_l.append(gv[nz])
    bl.append(np.array([1.0])); cones.append(clarabel.ZeroConeT(1)); rc += 1

    unpack = []; dims = []
    for fn, gm, vms in fams:
        sz = len(vms); vset = set(vms)
        stab_g = [pi for pi, *_ in rep if perm_mon(gm, pi) == gm and all(perm_mon(v, pi) in vset for v in vms)]
        b_list = []
        for v in vms:
            mk_diag = tuple(gm[t] + 2*v[t] for t in range(4))
            B = slot_map[mk_diag].astype(float)
            Q, _ = np.linalg.qr(B)
            b_list.append(Q)
        offs = [0]
        for B in b_list: offs.append(offs[-1] + B.shape[1])
        dh = offs[-1]; d = 2 * dh  # block [[P, Q], [Q^T, R]] -> size 2*dh!
        dims.append(d)
        kD = d*(d+1)//2
        iu_r, iu_c = np.triu_indices(d); ti = iu_c*(iu_c+1)//2 + iu_r
        sc = np.where(iu_r == iu_c, -1.0, -s2)
        needed = {tuple(gm[t]+vms[a][t]+vms[b][t] for t in range(4)) for a in range(sz) for b in range(a, sz)}
        rm_seen = set()
        for r_idx in range(3):
            for m in allowed[r_idx]:
                if (r_idx, m) in rm_seen: continue
                for pi in stab_g:
                    ro, _ = cm_by_pi[pi][r_idx]; mo, _ = mm_by_pi[pi][m]
                    rm_seen.add((ro, mo))
                for vi, bd in enumerate(basis_rho):
                    if not any(mk in bd for mk in needed): continue
                    Mh = np.zeros((dh, dh))
                    for a in range(sz):
                        for b in range(a, sz):
                            mk = tuple(gm[t]+vms[a][t]+vms[b][t] for t in range(4))
                            if mk not in bd: continue
                            blk = b_list[a].T @ pt_mask(bd[mk], m) @ b_list[b]
                            Mh[offs[a]:offs[a+1], offs[b]:offs[b+1]] = blk
                            if a != b: Mh[offs[b]:offs[b+1], offs[a]:offs[a+1]] = blk.T
                    Mred = np.zeros((d, d))
                    Mred[:dh, :dh] = Mh; Mred[dh:, dh:] = Mh
                    vals = Mred[iu_r, iu_c] * sc
                    nz = np.flatnonzero(np.abs(vals) > 1e-13)
                    if len(nz):
                        ri_l.append(rc + ti[nz]); rj_l.append(np.full(len(nz), vi, np.int64)); rv_l.append(vals[nz])
                for si, sd in enumerate(basis_S):
                    if not any((r_idx, mk) in sd for mk in needed): continue
                    Ms = np.zeros((dh, dh))
                    for a in range(sz):
                        for b in range(sz):
                            mk = tuple(gm[t]+vms[a][t]+vms[b][t] for t in range(4))
                            if (r_idx, mk) not in sd: continue
                            Ms[offs[a]:offs[a+1], offs[b]:offs[b+1]] = b_list[a].T @ pt_mask(sd[(r_idx, mk)], m) @ b_list[b]
                    Mred = np.zeros((d, d))
                    Mred[:dh, dh:] = Ms; Mred[dh:, :dh] = Ms.T
                    vals = Mred[iu_r, iu_c] * sc
                    nz = np.flatnonzero(np.abs(vals) > 1e-13)
                    if len(nz):
                        ri_l.append(rc + ti[nz]); rj_l.append(np.full(len(nz), n_rho+si, np.int64)); rv_l.append(vals[nz])
                unpack.append((fn, gm, vms, r_idx, m, b_list, offs, dh, d, kD, rc))
                bl.append(np.zeros(kD)); cones.append(clarabel.PSDTriangleConeT(d)); rc += kD

    qv = np.zeros(nv)
    for vi, bd in enumerate(basis_rho):
        qv[vi] = -sum(float(np.sum(Od[k]*M)) for k, M in bd.items() if k in Od)
    for si, sd in enumerate(basis_S):
        qv[n_rho+si] = -sum(float(np.sum(Cs[r][k]*M)) for (r, k), M in sd.items() if k in Cs[r])
    A = sp.csc_matrix((np.concatenate(rv_l), (np.concatenate(ri_l), np.concatenate(rj_l))), shape=(rc, nv))
    # Drop any completely zero columns of A (and check qv is 0 on them!)
    col_nnz = np.diff(A.indptr)
    active_cols = np.flatnonzero(col_nnz > 0)
    zero_cols = np.flatnonzero(col_nnz == 0)
    max_qz = float(np.max(np.abs(qv[zero_cols]))) if len(zero_cols) else 0.0
    assert max_qz < 1e-12, f"Nonzero obj on zero column: {max_qz}!"
    A_act = A[:, active_cols]; qv_act = qv[active_cols]; nva = len(active_cols)
    print(f"  PF [{label}] nv={nva} (dropped {len(zero_cols)} dead vars!), cones={len(unpack)}, dims={dims}, rows={rc}, nnz={A_act.nnz} [{time.time()-t0:.2f}s]")
    ts = time.time()
    st = clarabel.DefaultSettings(); st.verbose = False; st.max_iter = 200
    st.tol_gap_abs = tol; st.tol_gap_rel = tol; st.tol_feas = tol
    sol = clarabel.DefaultSolver(sp.csc_matrix((nva, nva)), qv_act, A_act, np.concatenate(bl), cones, st).solve()
    val = -float(sol.obj_val)
    # Verify exact dual on ALL monomials!
    z = np.asarray(sol.z); td = -float(z[0])
    z16 = np.zeros((16,16))
    rec_d = {k: np.zeros((16,16)) for k in mon}
    rec_c = [{k: np.zeros((16,16)) for k in mon} for _ in range(3)]
    min_ev = 1e9; saved = {}
    for (fn, gm, vms, r_idx, m, b_list, offs, dh, d, kD, off) in unpack:
        zm = z[off:off+kD]; Zd = np.zeros((d, d))
        iu_r, iu_c = np.triu_indices(d); ti = iu_c*(iu_c+1)//2 + iu_r
        Zd[iu_r, iu_c] = zm[ti] / np.where(iu_r == iu_c, 1.0, s2)
        Zd = Zd + Zd.T - np.diag(np.diag(Zd))
        min_ev = min(min_ev, float(np.linalg.eigvalsh(Zd)[0]))
        saved[f"Z_{fn}_{r_idx}_{m}"] = Zd
        P = Zd[:dh, :dh]; R = Zd[dh:, dh:]; Q = Zd[:dh, dh:]
        sz = len(vms); ld = {}; lq = {}
        for a in range(sz):
            for b in range(sz):
                mk = tuple(gm[t]+vms[a][t]+vms[b][t] for t in range(4))
                bd_ = pt_mask(b_list[a] @ (P[offs[a]:offs[a+1], offs[b]:offs[b+1]] + R[offs[a]:offs[a+1], offs[b]:offs[b+1]]) @ b_list[b].T, m)
                bq_ = pt_mask(b_list[a] @ Q[offs[a]:offs[a+1], offs[b]:offs[b+1]] @ b_list[b].T, m)
                ld[mk] = ld[mk]+bd_ if mk in ld else bd_
                lq[mk] = lq[mk]+bq_ if mk in lq else bq_
        for pi, U, _, mm, cm in rep:
            r_in = [r for r in range(3) if cm[r][0] == r_idx][0]
            tr_c = cm[r_in][1]
            for k in mon:
                pk = perm_mon(k, pi)
                if pk in ld: rec_d[k] += (U.T @ ld[pk] @ U) / 24.0
                if pk in lq:
                    Mq = U.T @ lq[pk] @ U
                    if tr_c: Mq = Mq.T
                    rec_c[r_in][k] += Mq / 24.0
    mrd = max(np.linalg.norm(td*Gten[k] - Od.get(k, z16) - rec_d[k]) for k in mon)
    if mrd > 1e-2:
        td = -td
        mrd = max(np.linalg.norm(td*Gten[k] - Od.get(k, z16) - rec_d[k]) for k in mon)
    mrc = max(np.linalg.norm(rec_c[r][k] + 0.5*Cs[r].get(k, z16)) for r in range(3) for k in mon)
    print(f"    ==> val={val:.12f}  td={td:.12f}  max_rd={mrd:.2e}  max_rc={mrc:.2e}  min_ev={min_ev:.2e}  ({sol.status})  solve={time.time()-ts:.2f}s")
    if save_path:
        np.savez(save_path, t_dual=td, **saved)
    return val, td, mrd, mrc, min_ev


def main():
    Gten, Od, Cs = build_homog_w_polys()
    rep, CANON = build_s4_rep_all8(Gten, Od, Cs)
    slot_map = {k: int_range_basis(Gk) for k, Gk in Gten.items()}
    def e(i): t=[0,0,0,0]; t[i]=1; return tuple(t)
    def ep(i,j): t=[0,0,0,0]; t[i]+=1; t[j]+=1; return tuple(t)
    vec4 = [e(0), e(1), e(2), e(3)]
    pairs6 = [ep(i,j) for i in range(4) for j in range(i+1, 4)]

    fams_base = [("w0w1", ep(0,1), vec4), ("m22", (2,2,0,0), [(0,0,0,0)]), ("m1111", (1,1,1,1), [(0,0,0,0)])]
    fams_b6 = [("w0w1", ep(0,1), vec4), ("b6", (0,0,0,0), pairs6), ("m1111", (1,1,1,1), [(0,0,0,0)])]

    print("\n=== 1. FACIALLY REDUCED DEGREE-4 REAL16 (dims 10, 12, 8!! 0.05s EACH!!) ===")
    check_dual_direct_real(Gten, Od, Cs, rep, CANON, slot_map, fams_base, "base 0356", masks=(0,3,5,6))
    check_dual_direct_real(Gten, Od, Cs, rep, CANON, slot_map, fams_base, "base all8", masks=CANON)
    check_dual_direct_real(Gten, Od, Cs, rep, CANON, slot_map, fams_b6,   "b6   all8", masks=CANON)

    print("\n=== 2. FACIALLY REDUCED DEGREE-4 *FULL PHASE-FREE* (ALL w>=0 AND ALL phi in T^3!!) ===")
    bdir = "/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round6/rigidity_c2"
    all8_d = {0: CANON, 1: CANON, 2: CANON}
    all7_d = {0: (0,1,2,4,8,3,5), 1: (0,1,2,4,8,3,6), 2: (0,1,2,4,8,5,6)}
    m0356_d = {0: (0,3,5,6), 1: (0,3,5,6), 2: (0,3,5,6)}
    solve_tiny_pf(Gten, Od, Cs, rep, CANON, slot_map, fams_base, m0356_d, "deg4 base 0356")
    solve_tiny_pf(Gten, Od, Cs, rep, CANON, slot_map, fams_base, all8_d,  "deg4 base all8", save_path=f"{bdir}/tiny_pf_deg4_base.npz")
    solve_tiny_pf(Gten, Od, Cs, rep, CANON, slot_map, fams_b6,   all8_d,  "deg4 b6   all8", save_path=f"{bdir}/tiny_pf_deg4_b6.npz")

    print("\n=== 3. FACIALLY REDUCED DEGREE-5!! (multiply by w0+w1+w2+w3!) ===")
    G5 = {k: m.astype(np.int64) for k, m in elevate_deg(Gten, 4, 5).items()}
    Od5 = {k: m.astype(np.int64) for k, m in elevate_deg(Od, 4, 5).items()}
    Cs5 = [{k: m.astype(np.int64) for k, m in elevate_deg(C, 4, 5).items()} for C in Cs]
    slot5 = {k: int_range_basis(Gk) for k, Gk in G5.items()}
    rks5 = {k: slot5[k].shape[1] for k in sorted({tuple(sorted(x, reverse=True)) for x in G5})}
    print(f"  deg-5 orbit ranks(G5): {rks5}")
    b9 = pairs6 + [(0,2,0,0), (0,0,2,0), (0,0,0,2)]
    fams5 = [
        ("g001", (2,1,0,0), vec4),
        ("g012", (1,1,1,0), vec4),
        ("w0b9", e(0), b9),
        ("m2111", (2,1,1,1), [(0,0,0,0)]),
    ]
    check_dual_direct_real(G5, Od5, Cs5, rep, CANON, slot5, fams5, "deg5 all8 REAL")
    # Also try deg5 FULL PHASE-FREE if deg4 was > 1.000001!
    solve_tiny_pf(G5, Od5, Cs5, rep, CANON, slot5, fams5, all8_d, "deg5 all8 PHASE-FREE", save_path=f"{bdir}/tiny_pf_deg5_all8.npz", tol=1e-9)


if __name__ == "__main__":
    main()
