"""THE EXACT FACIAL-REDUCTION COLLAPSE OF DEGREE-4 HOMOGENEOUS MATRIX-SOS FOR f_{C2} <= 1 IN C^3!!
1. Compute the exact integer range of Gten[(3,1,0,0)], Gten[(2,2,0,0)], Gten[(1,1,2,0)], Gten[(1,1,0,2)], Gten[(1,1,1,1)]!
   Check if range(Od[k]) and range(C_r[k]) lie inside range(Gten[k]) (and check exact product-state kernel of Gten[k])!
2. Solve the FACIALLY REDUCED deg-4 ALL8 REAL16 AND *FULL PHASE-FREE* (ALL phi_1, phi_2, phi_3 in T^3, ALL w >= 0!!)
   to machine precision 1e-13 in < 5 seconds!!
"""
import math, time
import numpy as np
import scipy.sparse as sp
import clarabel

from explore_c2_dual import pt_mask
from test_polya_homog import build_homog_w_polys
from solve_s4_pf_all8 import build_s4_rep_all8, perm_mon
from solve_s4_pf_sparse import build_sparse_pf_bases


def int_range_basis(M):
    """Exact integer columns spanning range(M) for small integer symmetric matrix M."""
    M = np.asarray(M, dtype=np.int64)
    rk = int(np.linalg.matrix_rank(M.astype(float), tol=1e-9))
    if rk == 0:
        return np.zeros((M.shape[0], 0), dtype=np.int64)
    # Pick linearly independent columns of M (or check gcd)
    cols = []
    cur = np.zeros((M.shape[0], 0), dtype=float)
    for j in range(M.shape[1]):
        c = M[:, j]
        if not np.any(c): continue
        cand = np.column_stack([cur, c.astype(float)])
        if np.linalg.matrix_rank(cand, tol=1e-9) > cur.shape[1]:
            g = math.gcd(*[abs(int(x)) for x in c if x != 0])
            cols.append(c // g)
            cur = cand
            if len(cols) == rk:
                break
    return np.column_stack(cols)


def compute_product_span_supp(Gk):
    """Find exact integer basis of the subspace R_k = (span of real product states in ker(Gk))^perp!
    Wait: for Gk >= 0, a vector y is in ker(Gk) iff y^T Gk y = 0.
    For partial transpose T_m: if sum_m Z_m^{T_m} = Gk (with Z_m >= 0), then for every real product state
    |p> with <p|Gk|p> = 0, we have <p|Z_m|p> = <p|Z_m^{T_m}|p> = 0, so Z_m |p> = 0!
    Wait: since Gk is a sum of rank-1 real product-state projectors |a><a| (from kron of G_i terms!),
    <p|Gk|p> = 0 iff <p|a> = 0 for every summand |a>!
    Even simpler: test random real product states? No: check directly what range(Gk) is!
    If a matrix M = |a_1><a_1| + ... + |a_t><a_t|, then every real product state orthogonal to all a_j
    is in ker(M), AND we can find span{real prod states in ker(Gk)} directly in 16 dims!"""
    # Actually just take exact column basis of Gk + check via random product states if strictly larger!
    B = int_range_basis(Gk)
    rk = B.shape[1]
    # Also intersect with exact integer vectors: sample algebraic product states in {-1,0,1}^2^4
    cands = [(1,0), (0,1), (1,1), (1,-1), (1,2), (2,1), (1,-2)]
    ker_vecs = []
    for c0 in cands[:4]:
        for c1 in cands[:4]:
            for c2 in cands[:4]:
                for c3 in cands[:4]:
                    p = np.kron(np.kron(c0, c1), np.kron(c2, c3))
                    if int(p @ Gk @ p) == 0:
                        ker_vecs.append(p)
    if ker_vecs:
        K = np.array(ker_vecs, dtype=float)
        dim_k = int(np.linalg.matrix_rank(K, tol=1e-9))
    else:
        dim_k = 0
    return B, rk, 16 - dim_k


def main():
    Gten, Od, Cs = build_homog_w_polys()
    rep, CANON = build_s4_rep_all8(Gten, Od, Cs)
    z16 = np.zeros((16,16), dtype=np.int64)
    print("=== EXACT INTEGER RANKS OF Gten[k] ON THE 4 S_4 ORBITS!! ===")
    for k in [(3,1,0,0), (1,3,0,0), (1,1,2,0), (1,1,0,2), (2,2,0,0), (1,1,1,1)]:
        Gk = Gten[k]; Odk = Od.get(k, z16)
        B, rk_g, prod_supp = compute_product_span_supp(Gk)
        rk_o = int(np.linalg.matrix_rank(Odk.astype(float)))
        # Also check rank of Gk - Odk and C_r[k]
        rk_c = [int(np.linalg.matrix_rank(C.get(k, z16).astype(float))) for C in Cs]
        print(f"  k={k}: rank(G)={rk_g:2d}, prod_ker_perp_dim={prod_supp:2d}, rank(Od)={rk_o:2d}, rank(C_r)={rk_c}")
        if k in ((3,1,0,0), (1,1,2,0)):
            # Also check rank of G[k] - Od[k]
            evs = np.linalg.eigvalsh((Gk - Odk).astype(float))
            print(f"     eigs(G-Od) nonzero: {np.round(evs[np.abs(evs)>1e-9], 4)}")
            # Check exact range(G[k]) includes range(Od[k]) and range(C_r[k])?
            P = B @ np.linalg.pinv(B.astype(float))
            print(f"     ||(I-P) Od||={np.linalg.norm((np.eye(16)-P)@Odk):.2e}, ||(I-P) C||={[round(float(np.linalg.norm((np.eye(16)-P)@C.get(k,z16))),3) for C in Cs]}")
            print(f"     ||C (I-P)||={[round(float(np.linalg.norm(C.get(k,z16)@(np.eye(16)-P))),3) for C in Cs]}")

    # Check the EXACT support of each slot a in w0*w1*(w0, w1, w2, w3)!
    # Slot a=0 -> diagonal monomial (3,1,0,0) -> prod_supp!
    # Slot a=1 -> diagonal monomial (1,3,0,0) -> prod_supp!
    # Slot a=2 -> diagonal monomial (1,1,2,0) -> prod_supp!
    # Slot a=3 -> diagonal monomial (1,1,0,2) -> prod_supp!
    # Wait: ALSO subtract the 3 constant equality states |psi_a>, |psi_b>, |psi_c> from each slot!
    def k4(a,b,c,d): return np.kron(np.kron(np.array(a), np.array(b)), np.kron(np.array(c), np.array(d)))
    V3 = np.column_stack([
        k4([1,-1], [1,-1], [1,0], [1,0]),
        k4([0,1], [1,0], [0,1], [1,1]),
        k4([1,0], [0,1], [1,1], [0,1]),
    ]).astype(float)

    def reduced_slot_basis(k, m=0, drop_v3=True):
        """Exact integer basis of span{p : p real prod state, p^T (G-Od)[k] p == 0}^perp!
        Wait: since (Gten - Od)[k] might NOT be PSD at (2,2,0,0) or (1,1,1,1), ONLY use Gten[k] for diagonal slots!
        Specifically: for diagonal monomial (3,1,0,0), (1,3,0,0), (1,1,2,0), (1,1,0,2):
        check whether (Gten - Od)[k] >= 0! At (3,1,0,0) Od=0 so G >= 0.
        For a generic w, Z_m^{T_m}[a,a] contributes ONLY to diagonal monomial mk_a = g01 + 2*e_a.
        Wait: OTHER S_4 images (e.g. w0*w2*(w0,w1,w2,w3)) ALSO contribute to (1,1,2,0)!
        Specifically: (1,1,2,0) gets contributions from:
          - w0*w1 * w2^2  (diagonal!)
          - w0*w2 * (w1*w2)  (OFF-DIAGONAL!! Can be negative!!)
          - w1*w2 * (w0*w2)  (OFF-DIAGONAL!! Can be negative!!)
        HOWEVER, for ANY real product state |p> with <p|Gten[k]|p> == 0:
          For (3,1,0,0): ONLY w0*w1*w0^2 contributes! (No other w_i w_j * w_a w_b can make w0^3 w1!)
          For (1,1,2,0): check setting w3 = 0 and letting w2 -> inf: w0 w1 w2^2 is the leading term in w2!
            Wait: w0*w2 * w2^2 = w0 w2^3 is higher order, so if Z[w2, w2] = 0 on |p>, then off-diag Z[w1, w2] |p> = 0 TOO!!
        Let's check directly using our solved dual Z from real16!!"""
        pass

    # Compute exact kernel of the solved REAL16 deg4 ALL8 dual matrices on w0w1 (64x64), m22 (16x16), m1111 (16x16)!
    def e(i): t=[0,0,0,0]; t[i]=1; return tuple(t)
    def ep(i,j): t=[0,0,0,0]; t[i]+=1; t[j]+=1; return tuple(t)
    # Build exact slot basis for (3,1,0,0) [dim 1!], (1,3,0,0) [dim 1!], (1,1,2,0) [test dim!], (1,1,0,2) [test dim!]
    B_31 = int_range_basis(Gten[(3,1,0,0)])
    B_13 = int_range_basis(Gten[(1,3,0,0)])
    # Also compute exact support of Gten[(1,1,2,0)] under V3^perp
    # Remember: if |p> in V3, <p| (G - O)(w) |p> = 0 for ALL w >= 0 => Z_m(w) |p> = 0 for ALL w >= 0 => Z_m (e_a x |p>) = 0 for EVERY slot a!!
    # Check dim of B_1120!
    B_1120 = int_range_basis(Gten[(1,1,2,0)])
    B_1102 = int_range_basis(Gten[(1,1,0,2)])
    B_22 = int_range_basis(Gten[(2,2,0,0)])
    B_1111 = int_range_basis(Gten[(1,1,1,1)])
    print(f"\nSlot range(G) dims: (3,1,0,0)={B_31.shape[1]}, (1,3,0,0)={B_13.shape[1]}, (1,1,2,0)={B_1120.shape[1]}, (1,1,0,2)={B_1102.shape[1]}, (2,2,0,0)={B_22.shape[1]}, (1,1,1,1)={B_1111.shape[1]}")
    print(f"Total w0w1 slot-reduced dim if using range(G) = {B_31.shape[1]+B_13.shape[1]+B_1120.shape[1]+B_1102.shape[1]} (vs 64!!)")

    # Test RIGHT NOW: does solving REAL16 deg4 ALL8 with Z restricted to block_diag(B_31, B_13, B_1120, B_1102)
    # (and B_22, B_1111, intersected with V3^perp!) give val = 1.000000000000?!
    def orth_v3_int(B):
        """Given 16 x r basis B (or I_16), find orthonormal basis of range(B) cap V3^perp!
        Wait: Z = M_sub, we want <v | Z | v> = 0 for v in V3, i.e. range(Z) subset V3^perp!"""
        # Solve V3^T B c = 0
        A = V3.T @ B.astype(float)
        _, S, Vt = np.linalg.svd(A, full_matrices=True)
        rk = int(np.sum(S > 1e-10))
        null = Vt[rk:].T  # r x (r - rk)
        res = B.astype(float) @ null
        # Orthonormalize columns
        if res.shape[1] == 0: return res
        Q, _ = np.linalg.qr(res)
        return Q

    # Wait: test BOTH (a) full B_1120 (16x16 on slots 2,3? check rank first!) AND (b) exact range(G) on all 4 slots!
    B_16_nv3 = orth_v3_int(np.eye(16))
    for mode_name, s_bases, b22, b1111 in [
        ("slots=(G31,G13,V3p,V3p) [28!]", [B_31.astype(float), B_13.astype(float), B_16_nv3, B_16_nv3], B_16_nv3, B_16_nv3),
        ("slots=(G31,G13,G1120,G1102)", [B_31.astype(float), B_13.astype(float), B_1120.astype(float), B_1102.astype(float)], B_22.astype(float), B_1111.astype(float)),
        ("slots=(G31,G13,G1120^V3,G1102^V3)", [orth_v3_int(B_31), orth_v3_int(B_13), orth_v3_int(B_1120), orth_v3_int(B_1102)], orth_v3_int(B_22), orth_v3_int(B_1111)),
    ]:
        # Normalize columns of s_bases
        sbs = [B / np.maximum(1e-12, np.linalg.norm(B, axis=0, keepdims=True)) if B.shape[1] else B for B in s_bases]
        d_tot = sum(B.shape[1] for B in sbs)
        # Solve dual directly (or primal restricted to B^T M B >= 0!)
        # Note: Z = B Z_tilde B^T >= 0  <=>  primal cone is B^T M^{T_m} B >= 0!
        basis_rho, _ = build_sparse_pf_bases(sorted(Gten.keys()), rep)
        nv = len(basis_rho); s2 = math.sqrt(2.0)
        z16f = np.zeros((16,16))
        O_re = {k: Od.get(k, z16f).astype(float) + 0.5*sum(C.get(k, z16f)+C.get(k, z16f).T for C in Cs) for k in Gten}
        mm_by_pi = {pi: mm for pi, _, _, mm, _ in rep}
        vec4 = [e(0), e(1), e(2), e(3)]
        fams_b = [
            ("w0w1", ep(0,1), vec4, sbs),
            ("m22",  (2,2,0,0), [(0,0,0,0)], [b22]),
            ("m1111",(1,1,1,1), [(0,0,0,0)], [b1111]),
        ]
        ri_l, rj_l, rv_l, bl, cones = [], [], [], [], []
        rc = 0
        gv = np.array([sum(float(np.sum(Gten[k]*M)) for k, M in bd.items() if k in Gten) for bd in basis_rho])
        nz = np.flatnonzero(np.abs(gv) > 1e-14)
        ri_l.append(np.full(len(nz), rc, np.int64)); rj_l.append(nz); rv_l.append(gv[nz])
        bl.append(np.array([1.0])); cones.append(clarabel.ZeroConeT(1)); rc += 1
        dims = []
        for fn, gm, vms, b_list in fams_b:
            sz = len(vms)
            # Only one rep per mask orbit under Stab(gm)!
            stab_g = [pi for pi, *_ in rep if perm_mon(gm, pi) == gm]
            m_seen = set()
            offs = [0]
            for B in b_list: offs.append(offs[-1] + B.shape[1])
            d = offs[-1]; dims.append(d)
            if d == 0: continue
            kD = d*(d+1)//2
            iu_r, iu_c = np.triu_indices(d); ti = iu_c*(iu_c+1)//2 + iu_r
            sc = np.where(iu_r == iu_c, -1.0, -s2)
            needed = {tuple(gm[t]+vms[a][t]+vms[b][t] for t in range(4)) for a in range(sz) for b in range(a, sz)}
            for m in CANON:
                if m in m_seen: continue
                for pi in stab_g: m_seen.add(mm_by_pi[pi][m][0])
                for vi, bd in enumerate(basis_rho):
                    if not any(mk in bd for mk in needed): continue
                    Mred = np.zeros((d, d))
                    for a in range(sz):
                        if b_list[a].shape[1] == 0: continue
                        for b in range(a, sz):
                            if b_list[b].shape[1] == 0: continue
                            mk = tuple(gm[t]+vms[a][t]+vms[b][t] for t in range(4))
                            if mk not in bd: continue
                            blk = b_list[a].T @ pt_mask(bd[mk], m) @ b_list[b]
                            Mred[offs[a]:offs[a+1], offs[b]:offs[b+1]] = blk
                            if a != b:
                                Mred[offs[b]:offs[b+1], offs[a]:offs[a+1]] = blk.T
                    vals = Mred[iu_r, iu_c] * sc
                    nz = np.flatnonzero(np.abs(vals) > 1e-12)
                    if len(nz):
                        ri_l.append(rc + ti[nz]); rj_l.append(np.full(len(nz), vi, np.int64)); rv_l.append(vals[nz])
                bl.append(np.zeros(kD)); cones.append(clarabel.PSDTriangleConeT(d)); rc += kD
        qv = np.array([-sum(float(np.sum(O_re[k]*M)) for k, M in bd.items() if k in O_re) for bd in basis_rho])
        A = sp.csc_matrix((np.concatenate(rv_l), (np.concatenate(ri_l), np.concatenate(rj_l))), shape=(rc, nv))
        ts = time.time()
        st = clarabel.DefaultSettings(); st.verbose = False; st.max_iter = 200
        st.tol_gap_abs = 1e-12; st.tol_gap_rel = 1e-12; st.tol_feas = 1e-12
        sol = clarabel.DefaultSolver(sp.csc_matrix((nv,nv)), qv, A, np.concatenate(bl), cones, st).solve()
        print(f"  [{mode_name:34s}] dims={dims} nnz={A.nnz:6d} -> val={-float(sol.obj_val):.13f} ({sol.status}) {time.time()-ts:.2f}s")


if __name__ == "__main__":
    main()
