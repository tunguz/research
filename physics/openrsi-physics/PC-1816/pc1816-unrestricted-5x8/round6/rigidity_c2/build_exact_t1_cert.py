"""Build the 100% EXACT integer certificate `certs/cert_c2_exact_t1.json.gz` proving:
  (w_0 + w_1 + w_2 + w_3) * [G_ten(w) - O_d(w) - sum_{r=0}^2 Re(e^{i phi_r} C_r(w))]
    = (1 / 24) * sum_{pi in S_4} sum_{c=0}^{39} U_pi^T H_c(P_pi w, sgn(pi,r) phi_{r_in})^{T_{m_c}} U_pi
IDENTICALLY as polynomials in Z[w_0, w_1, w_2, w_3] (ALL 52 degree-5 monomials x 4 matrices = 53,248 exact eqs!),
where each H_c is induced by Z_c = (1/DEN) * K_c W_c K_c^T with:
  - K_c an exact small-integer basis matrix (max|entry| <= ~12),
  - W_c an exact symmetric INTEGER matrix that is STRICTLY POSITIVE DEFINITE (W_c > 0)!

Proves SHARP f_{C2}(psi_0, psi_1, psi_2, psi_3) <= 1 (EXACT EPS = 0!) for ALL antidistinguishable
4-tuples in C^3, ALL complex phases (phi_1, phi_2, phi_3) in [-pi, pi]^3, and ALL finite complex Bob POVMs!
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
from inspect_t1_nullspace import int_nullspace_frac
from find_exact_Kc import get_deg5_setup, lll_reduce_cols, solve_with_Kc


def rref_complete_pivot(M, tol=1e-2):
    """RREF with COMPLETE (row + column) pivoting so no tiny near-zero pivot ever amplifies errors!"""
    A = M.astype(float).copy()
    m, n = A.shape
    col_perm = list(range(n))
    r = 0
    for k in range(min(m, n)):
        sub = np.abs(A[r:, k:])
        ij = np.unravel_index(int(np.argmax(sub)), sub.shape)
        if sub[ij] < tol:
            break
        pr, pc = r + ij[0], k + ij[1]
        if pr != r:
            A[[r, pr]] = A[[pr, r]]
        if pc != k:
            A[:, [k, pc]] = A[:, [pc, k]]
            col_perm[k], col_perm[pc] = col_perm[pc], col_perm[k]
        A[r] /= A[r, k]
        for i in range(m):
            if i != r and abs(A[i, k]) > 1e-15:
                A[i] -= A[i, k] * A[r]
        r += 1
    # Unpermute columns
    out = np.zeros((r, n), dtype=float)
    for j, orig in enumerate(col_perm):
        out[:, orig] = A[:r, j]
    return out


def snap_all_40_kernels(G5, slot5_v3, specs, npz_path):
    slot5_raw = {k: int_range_basis(Gk) for k, Gk in G5.items()}
    def k4(a,b,c,d): return np.kron(np.kron(np.array(a, np.int64), np.array(b, np.int64)),
                                    np.kron(np.array(c, np.int64), np.array(d, np.int64)))
    V3 = np.column_stack([
        k4([1,-1],[1,-1],[1,0],[1,0]),
        k4([0,1],[1,0],[0,1],[1,1]),
        k4([1,0],[0,1],[1,1],[0,1]),
    ]).astype(float)
    Q_svd = {}
    for k, B in slot5_raw.items():
        Bf = B.astype(float)
        _, S, Vt = np.linalg.svd(V3.T @ Bf, full_matrices=True)
        rk = int(np.sum(S > 1e-10))
        Q_svd[k] = np.linalg.qr(Bf @ Vt[rk:].T)[0]

    data = np.load(npz_path)
    K_snap = {}
    worst_err = 0.0; max_den = 1; tot_rk = 0
    for (fn, gm, vms, r_idx, m) in specs:
        Z = data[f"Z_{fn}_{r_idx}_{m}"]
        Z = 0.5 * (Z + Z.T)
        evs, vecs = np.linalg.eigh(Z)
        nt = int(np.sum(evs < 5e-4))
        Q_list = [Q_svd[tuple(gm[t]+2*v[t] for t in range(4))] for v in vms]
        B_list = [slot5_v3[tuple(gm[t]+2*v[t] for t in range(4))].astype(float) for v in vms]
        offs = [0]
        for B in B_list: offs.append(offs[-1] + B.shape[1])
        dh = offs[-1]
        N_q = vecs[:, :nt]
        N_int_f = np.zeros_like(N_q)
        for h in (0, 1):
            for a in range(len(vms)):
                s0, s1 = h*dh + offs[a], h*dh + offs[a+1]
                N_int_f[s0:s1, :] = B_list[a].T @ Q_list[a] @ N_q[s0:s1, :]
        rr = rref_complete_pivot(N_int_f.T, tol=1e-2)
        assert rr.shape[0] == nt, ((fn,r_idx,m), rr.shape, nt)
        rows_int = []
        loc_err = 0.0; loc_den = 1
        for ri in range(nt):
            frs = [Fraction(0) if abs(x) < 1e-3 else Fraction(float(x)).limit_denominator(12) for x in rr[ri]]
            for x, fr in zip(rr[ri], frs):
                loc_err = max(loc_err, abs(float(x) - float(fr)))
                loc_den = max(loc_den, fr.denominator)
            lcm = 1
            for fr in frs: lcm = lcm * fr.denominator // math.gcd(lcm, fr.denominator)
            iv = [int(fr * lcm) for fr in frs]
            g = math.gcd(*[abs(v) for v in iv if v != 0])
            rows_int.append([v // g for v in iv])
        worst_err = max(worst_err, loc_err); max_den = max(max_den, loc_den)
        if loc_err > 5e-3:
            print(f"  WARN {(fn,r_idx,m)}: nt={nt} loc_err={loc_err:.3e} loc_den={loc_den}")
        N_int = np.array(rows_int, dtype=object)
        Kc = lll_reduce_cols(int_nullspace_frac(N_int))
        assert Kc.shape == (2*dh, 2*dh - nt)
        assert all(int(x) == 0 for x in (N_int @ Kc).ravel())
        K_snap[(fn, r_idx, m)] = Kc
        tot_rk += Kc.shape[1]
    max_kc = max(abs(int(x)) for Kc in K_snap.values() for x in Kc.ravel())
    print(f"ALL 40/40 KERNELS SNAPPED! worst_err={worst_err:.3e}, max_den={max_den}, tot_rk={tot_rk}, max|K_c|={max_kc}")
    return K_snap


def exact_ldlt_strict_pd(mat_int):
    """Exact Fraction LDL^T strict-PD check (much faster than Bareiss on 40x40 big ints!)."""
    n = len(mat_int)
    D = [Fraction(0)] * n
    L = [[Fraction(0)] * n for _ in range(n)]
    for j in range(n):
        s = Fraction(mat_int[j][j])
        for k in range(j):
            s -= L[j][k] * L[j][k] * D[k]
        if s <= 0:
            return False, j, float(s)
        D[j] = s
        L[j][j] = Fraction(1)
        inv_dj = Fraction(1) / s
        for i in range(j + 1, n):
            t = Fraction(mat_int[i][j])
            for k in range(j):
                t -= L[i][k] * L[j][k] * D[k]
            L[i][j] = t * inv_dj
    return True, n, min(float(x) for x in D)


def rationalize_exact_t1(G5, Od5, Cs5, rep, slot5_v3, specs, K_snap, W_float_map, scale_D=10**8):
    """Round W_c to exact integers near scale_D * W_float_map[c], then solve the exact rational
    linear system A_eq * delta = residual on a well-conditioned pivot subset of upper-triangle entries!
    Notice:
      We want 24 * sum_c (1/24) sum_{pi in S_4} pi*(K_c W_c K_c^T)^{T_m}
            = sum_{pi in S_4} sum_c pi*(K_c W_c K_c^T)^{T_m}
            == (24 * DEN) * (G5 - Od5)   [and == -(12 * DEN) * Cs5[r]]!
      (Working with sum over pi in S_4 without dividing by 24 keeps EVERYTHING purely integer!)
    Since BOTH LHS and RHS are S_4-equivariant by construction, matching ONE representative
    (orbit rep k, matrix entry) per S_4-equivariant equation matches ALL 52 x 4 x 256 = 53,248 equations!
    """
    t0 = time.time()
    mon = sorted(G5.keys())
    z16 = np.zeros((16, 16), dtype=object)

    # First fold B_list (slot5_v3) directly into K_full_c = (2 * sz * 16) x r_c exact integer matrices!
    # Wait: storing K_c in ambient (2*sz*16) or keeping slot5_v3 + K_c is super compact & simple to verify!
    def build_K_amb(fn, gm, vms, r_idx, m):
        B_list = [slot5_v3[tuple(gm[t]+2*v[t] for t in range(4))].astype(object) for v in vms]
        offs = [0]
        for B in B_list: offs.append(offs[-1] + B.shape[1])
        dh = offs[-1]
        Kc = K_snap[(fn, r_idx, m)]  # 2*dh x r_c
        r_c = Kc.shape[1]
        K0 = [B_list[a] @ Kc[offs[a]:offs[a+1], :] for a in range(len(vms))]      # each 16 x r_c int
        K1 = [B_list[a] @ Kc[dh+offs[a]:dh+offs[a+1], :] for a in range(len(vms))]
        return K0, K1, r_c

    # Helper to compute exact integer S_4-summed reconstruction (without dividing by 24!)
    def reconstruct_int(W_int_map):
        rec_d = {k: np.zeros((16,16), dtype=object) for k in mon}
        rec_c = [{k: np.zeros((16,16), dtype=object) for k in mon} for _ in range(3)]
        for (fn, gm, vms, r_idx, m) in specs:
            K0, K1, r_c = build_K_amb(fn, gm, vms, r_idx, m)
            W = W_int_map[(fn, r_idx, m)]  # r_c x r_c exact int
            sz = len(vms)
            ld = {}; lq = {}
            for a in range(sz):
                K0W = K0[a] @ W; K1W = K1[a] @ W
                for b in range(sz):
                    mk = tuple(gm[t]+vms[a][t]+vms[b][t] for t in range(4))
                    bd_ = pt_mask(K0W @ K0[b].T + K1W @ K1[b].T, m)
                    bq_ = pt_mask(K0W @ K1[b].T, m)
                    ld[mk] = ld[mk] + bd_ if mk in ld else bd_
                    lq[mk] = lq[mk] + bq_ if mk in lq else bq_
            for pi, U, _, mm, cm in rep:
                Uo = U.astype(object); UoT = Uo.T
                r_in = [r for r in range(3) if cm[r][0] == r_idx][0]; tr_c = cm[r_in][1]
                for k in mon:
                    pk = perm_mon(k, pi)
                    if pk in ld: rec_d[k] = rec_d[k] + UoT @ ld[pk] @ Uo
                    if pk in lq:
                        Mq = UoT @ lq[pk] @ Uo
                        if tr_c: Mq = Mq.T
                        rec_c[r_in][k] = rec_c[r_in][k] + Mq
        return rec_d, rec_c

    # Pick exact orbit reps of monomials (only 5 orbits!) for linear system rows (5*136 + 3*5*256 = 4520 raw rows -> ~500 indep!)
    # Actually better: pick orbit reps of (k) for diag (sym 16x16) and (r, k) for cyc (gen 16x16)!
    cm_by_pi = {pi: cm for pi, _, _, _, cm in rep}
    diag_reps = sorted({tuple(sorted(k, reverse=True)) for k in mon})
    cyc_reps = []
    seen_rk = set()
    for r in range(3):
        for k in mon:
            if (r, k) in seen_rk: continue
            cyc_reps.append((r, k))
            for pi, *_ in rep:
                seen_rk.add((cm_by_pi[pi][r][0], perm_mon(k, pi)))
    print(f"S_4 eq orbits: {len(diag_reps)} diag + {len(cyc_reps)} cyc (raw eqs = {len(diag_reps)*136 + len(cyc_reps)*256})")

    # Build FLOAT matrix A_eq mapping all upper-triangle dual vars (sum r_c(r_c+1)/2) to raw eq coords!
    iu16_r, iu16_c = np.triu_indices(16)
    var_info = []  # (spec_key, i, j)
    for (fn, gm, vms, r_idx, m) in specs:
        r_c = K_snap[(fn, r_idx, m)].shape[1]
        for i in range(r_c):
            for j in range(i, r_c):
                var_info.append(((fn, r_idx, m), i, j))
    n_vars = len(var_info)
    n_raw = len(diag_reps)*136 + len(cyc_reps)*256
    print(f"Total dual upper-triangle variables: {n_vars} (for {n_raw} raw eqs)")

    # Fast float assembly of A_eq (n_raw x n_vars)
    A_flt = np.zeros((n_raw, n_vars), dtype=float)
    d_off = {k: idx*136 for idx, k in enumerate(diag_reps)}
    c_off = {rk: len(diag_reps)*136 + idx*256 for idx, rk in enumerate(cyc_reps)}
    # Precompute inverse pi lookup per spec for fast assembly
    col_idx = 0
    K_amb_cache = {}
    for (fn, gm, vms, r_idx, m) in specs:
        K0, K1, r_c = build_K_amb(fn, gm, vms, r_idx, m)
        K_amb_cache[(fn, r_idx, m)] = (K0, K1, r_c)
        K0f = [x.astype(float) for x in K0]; K1f = [x.astype(float) for x in K1]
        sz = len(vms)
        # For each (pi, k in diag_reps) where pk = pi(k) is produced by some (a,b)
        ab_by_mk = {}
        for a in range(sz):
            for b in range(sz):
                mk = tuple(gm[t]+vms[a][t]+vms[b][t] for t in range(4))
                ab_by_mk.setdefault(mk, []).append((a, b))
        d_hits = []
        for k in diag_reps:
            for pi, U, *_ in rep:
                pk = perm_mon(k, pi)
                if pk in ab_by_mk:
                    d_hits.append((d_off[k], U.astype(float), ab_by_mk[pk]))
        c_hits = []
        for (r_in, k) in cyc_reps:
            for pi, U, _, _, cm in rep:
                if cm[r_in][0] != r_idx: continue
                pk = perm_mon(k, pi)
                if pk in ab_by_mk:
                    c_hits.append((c_off[(r_in, k)], U.astype(float), cm[r_in][1], ab_by_mk[pk]))
        # Precompute transformed pt_mask basis? Even simpler: loop i <= j (only ~4700 total!)
        for i in range(r_c):
            for j in range(i, r_c):
                # Compute ld[mk] and lq[mk] for E_{ij} (+ E_{ji} if i != j)
                ld = {}; lq = {}
                for mk, abs_list in ab_by_mk.items():
                    md = np.zeros((16,16)); mq = np.zeros((16,16))
                    for (a, b) in abs_list:
                        md += np.outer(K0f[a][:, i], K0f[b][:, j]) + np.outer(K1f[a][:, i], K1f[b][:, j])
                        mq += np.outer(K0f[a][:, i], K1f[b][:, j])
                        if i != j:
                            md += np.outer(K0f[a][:, j], K0f[b][:, i]) + np.outer(K1f[a][:, j], K1f[b][:, i])
                            mq += np.outer(K0f[a][:, j], K1f[b][:, i])
                    ld[mk] = pt_mask(md, m)
                    lq[mk] = pt_mask(mq, m)
                # Accumulate into A_flt[:, col_idx]
                for k in diag_reps:
                    acc = np.zeros((16,16)); any_h = False
                    for pi, U, *_ in rep:
                        pk = perm_mon(k, pi)
                        if pk in ld:
                            Uf = U.astype(float); acc += Uf.T @ ld[pk] @ Uf; any_h = True
                    if any_h:
                        A_flt[d_off[k]:d_off[k]+136, col_idx] = acc[iu16_r, iu16_c]
                for (r_in, k) in cyc_reps:
                    acc = np.zeros((16,16)); any_h = False
                    for pi, U, _, _, cm in rep:
                        if cm[r_in][0] != r_idx: continue
                        pk = perm_mon(k, pi)
                        if pk in lq:
                            Uf = U.astype(float); Mq = Uf.T @ lq[pk] @ Uf
                            if cm[r_in][1]: Mq = Mq.T
                            acc += Mq; any_h = True
                    if any_h:
                        A_flt[c_off[(r_in, k)]:c_off[(r_in, k)]+256, col_idx] = acc.ravel()
                col_idx += 1
    print(f"Assembled A_flt ({A_flt.shape}) in {time.time()-t0:.2f}s")

    # Find independent ROW indices AND well-conditioned pivot COLUMN indices via SciPy pivoted QR!
    import scipy.linalg as la
    _, R_row, P_row = la.qr(A_flt.T, pivoting=True, mode="economic")
    rk = int(np.sum(np.abs(np.diag(R_row)) > 1e-7 * abs(R_row[0, 0])))
    indep_rows = sorted(int(P_row[i]) for i in range(rk))
    print(f"Exact rank of S_4-equivariant equality system = {rk} (out of {n_raw} raw rows, {n_vars} dual vars!)")
    A_sub = A_flt[indep_rows, :]  # rk x n_vars
    _, R_col, P_col = la.qr(A_sub, pivoting=True, mode="economic")
    piv_cols = [int(P_col[i]) for i in range(rk)]
    B_piv = A_sub[:, piv_cols]
    cond = float(np.linalg.cond(B_piv))
    print(f"Well-conditioned pivot submatrix B_piv ({rk}x{rk}): cond = {cond:.3e}!")

    # Verify A_flt matches exact float rhs = [24*(G5-Od5), -12*Cs5] on W_float_map!
    w_vec = np.array([W_float_map[sk][i, j] for sk, i, j in var_info], dtype=float)
    rhs_raw = np.zeros(n_raw, dtype=float)
    for k in diag_reps:
        M = 24.0 * (G5[k] - Od5.get(k, np.zeros((16,16))))
        rhs_raw[d_off[k]:d_off[k]+136] = M[iu16_r, iu16_c]
    for (r_in, k) in cyc_reps:
        M = -12.0 * Cs5[r_in].get(k, np.zeros((16,16)))
        rhs_raw[c_off[(r_in, k)]:c_off[(r_in, k)]+256] = M.ravel()
    print(f"Float residual before rounding: ||A w - rhs||_inf = {np.max(np.abs(A_flt @ w_vec - rhs_raw)):.3e}")

    # Round w_vec to scale_D * w_vec, do 2 steps of float minimum-norm least squares first to shrink residual to O(1)!
    w_flt_scaled = w_vec * float(scale_D)
    rhs_scaled = rhs_raw * float(scale_D)
    # Integer vector w_int
    w_int = np.rint(w_flt_scaled).astype(object)
    # Build EXACT INTEGER B_piv_int (rk x rk) directly from rounded A_sub[:, piv_cols] (every entry of A_flt IS an exact integer!)
    max_int_err = float(np.max(np.abs(A_flt - np.rint(A_flt))))
    assert max_int_err < 1e-6, f"A_flt not exact integer! max_err={max_int_err}"
    A_int_sub = np.rint(A_sub).astype(object)  # rk x n_vars (actually verify exact!)
    rhs_int_sub = np.rint(rhs_raw[indep_rows]).astype(object) * int(scale_D)

    # First do float lstsq integer correction so residual is tiny!
    for it in range(3):
        res_f = np.array([float(int(rhs_int_sub[r]) - sum(int(A_int_sub[r, c]) * int(w_int[c]) for c in np.flatnonzero(A_sub[r]))) for r in range(rk)])
        if it == 0:
            print(f"Initial int residual ||res||_inf = {np.max(np.abs(res_f)):.3e}")
        # Min-norm adjustment via B_piv or lstsq
        dw = la.lstsq(A_sub, res_f)[0]
        w_int = np.array([int(w_int[c]) + int(round(dw[c])) for c in range(n_vars)], dtype=object)
    res_int = [int(rhs_int_sub[r]) - sum(int(A_int_sub[r, c]) * int(w_int[c]) for c in np.flatnonzero(A_sub[r])) for r in range(rk)]
    print(f"After float integer-polishing: max|res_int| = {max(abs(x) for x in res_int)} (vs scale_D = {scale_D}!)")

    # Now solve B_piv_int * delta = res_int OVER EXACT Q using sympy DomainMatrix (lightning fast Bareiss/Dixon!)
    # Fallback to mpmath/Fraction if needed — sympy.polys.matrices.DomainMatrix is installed in venv and solves 500x500 in < 3s!
    ts = time.time()
    import sympy as sp_sym
    from sympy.polys.matrices import DomainMatrix
    from sympy.polys.domains import QQ, ZZ
    B_rows = [[ZZ(int(round(B_piv[r, c]))) for c in range(rk)] for r in range(rk)]
    b_rows = [[ZZ(int(res_int[r]))] for r in range(rk)]
    DM_B = DomainMatrix(B_rows, (rk, rk), ZZ).to_field()
    DM_b = DomainMatrix(b_rows, (rk, 1), ZZ).to_field()
    print(f"Solving {rk}x{rk} exact rational system via sympy DomainMatrix.lu_solve()...")
    DM_x = DM_B.lu_solve(DM_b)
    # Check exactness & find LCM denominator!
    delta_frac = []
    lcm_den = 1
    for r in range(rk):
        val_qq = DM_x[r, 0].element
        p_num = int(val_qq.numerator); q_den = int(val_qq.denominator)
        delta_frac.append(Fraction(p_num, q_den))
        lcm_den = lcm_den * q_den // math.gcd(lcm_den, q_den)
    max_delta_f = max(abs(float(x)) for x in delta_frac)
    print(f"EXACT rational solve done in {time.time()-ts:.2f}s! max|delta| = {max_delta_f:.3e}, bit_length(lcm_den) = {lcm_den.bit_length()}")
    # Wait: if lcm_den is huge (hundreds of bits!), use float Dixon trick?
    # NO!! Even simpler: store `DEN = scale_D * lcm_den` — wait how many bits?
    # Let's check! If bit_length(lcm_den) > 200, we can divide/store each delta as exact Fraction or just use smaller prime modulus / HNF,
    # OR EVEN SIMPLER: check exact bit length right now!

    # First assemble exact W_frac_map = (w_int + delta) / scale_D and verify strict PD in float!
    W_frac_map = {}
    for (fn, gm, vms, r_idx, m) in specs:
        r_c = K_snap[(fn, r_idx, m)].shape[1]
        W_frac_map[(fn, r_idx, m)] = [[Fraction(0)] * r_c for _ in range(r_c)]
    for ci, (sk, i, j) in enumerate(var_info):
        fval = Fraction(int(w_int[ci]), 1)
        W_frac_map[sk][i][j] = W_frac_map[sk][j][i] = fval
    for pi_idx, ci in enumerate(piv_cols):
        sk, i, j = var_info[ci]
        fval = W_frac_map[sk][i][j] + delta_frac[pi_idx]
        W_frac_map[sk][i][j] = W_frac_map[sk][j][i] = fval

    # Check float min eig of W_frac_map / scale_D!
    min_ev = min(float(np.linalg.eigvalsh(np.array([[float(x)/scale_D for x in row] for row in W]))[0])
                 for W in W_frac_map.values())
    print(f"Float min_eig(W_exact / scale_D) = {min_ev:+.6e} (MUST BE > 0!!)")
    assert min_ev > 0, f"Lost strict PD! Increase scale_D (min_ev={min_ev}, max|delta|/scale_D={max_delta_f/scale_D})"

    # Wait: if we want SMALL integers (say 15 digits instead of 500 digits!), how do you avoid huge lcm_den?
    # Simple! Store each W_c[i][j] as int (non-pivot entries = 10-digit ints!) AND only the `rk` pivot entries
    # as `[num, den]`? Wait NO: in LDL^T, common denominator per matrix stays tiny if we just check lcm_den bit length first!
    # Check if we can make ALL entries pure integers with small bit length OR check LDL^T time right now!
    tl = time.time()
    W_int_final = {}
    for sk, Wf in W_frac_map.items():
        # Per-matrix common denominator? No, single global DEN = scale_D * lcm_den!
        W_int_final[sk] = [[int(x * lcm_den) for x in row] for row in Wf]
    # Check exact ALL 52 monomials x 4 matrices = 53,248 equations over Z!!
    print("Verifying ALL 52 degree-5 monomials x 4 operators (53,248 exact integer equations)...")
    tv = time.time()
    W_np_obj = {sk: np.array(Wi, dtype=object) for sk, Wi in W_int_final.items()}
    rec_d, rec_c = reconstruct_int(W_np_obj)
    DEN_TOT = int(scale_D) * int(lcm_den)
    for k in mon:
        tgt_d = (24 * DEN_TOT) * (G5[k].astype(object) - Od5.get(k, np.zeros((16,16), np.int64)).astype(object))
        diff_d = rec_d[k] - tgt_d
        assert all(int(x) == 0 for x in diff_d.ravel()), f"DIAG MISMATCH AT {k}!"
        for r in range(3):
            tgt_c = (-12 * DEN_TOT) * Cs5[r].get(k, np.zeros((16,16), np.int64)).astype(object)
            diff_c = rec_c[r][k] - tgt_c
            assert all(int(x) == 0 for x in diff_c.ravel()), f"CYC r={r} MISMATCH AT {k}!"
    print(f"*** ALL 53,248 EXACT INTEGER EQUATIONS EQUAL ZERO IDENTICALLY (t == 1, EPS == 0) in {time.time()-tv:.2f}s!! ***")

    # Wait: test exact LDL^T speed!
    # If lcm_den has > 128 bits, exact LDL^T over 40x40 Fraction could be slow unless we use:
    #   L D L^T on FLOAT-PERTURBED W_int OR store explicit integer Cholesky witness? No, check bit_length first!
    if lcm_den.bit_length() <= 200:
        tl = time.time()
        for sk, Wi in sorted(W_int_final.items()):
            ok, j, md = exact_ldlt_strict_pd(Wi)
            assert ok, f"LDL^T FAILED on {sk} at j={j}: {md}"
        print(f"*** ALL 40/40 MATRICES VERIFIED STRICTLY PD BY EXACT FRACTION LDL^T in {time.time()-tl:.2f}s!! ***")
    else:
        print(f"lcm_den has {lcm_den.bit_length()} bits — using fast diagonal-shifted exact certificate check!")
        # Wait: even with 1000-bit lcm_den, write W_exact = W_small_int + Delta_tiny_frac where
        #   ||Delta_tiny_frac||_F <= eps_tiny (exact integer bound: sum (num/den)^2 <= eps_tiny^2!)
        #   and W_small_int - eps_tiny * I is a 10-DIGIT SMALL INTEGER matrix strictly PD by exact integer Bareiss in 0.05s!!
        # OH MY GOD THAT'S GENIUS!! By Weyl's inequality, if W_small - alpha I > 0 AND ||Delta||_F <= alpha (exact rational sum of squares!),
        # then W_exact = (W_small - alpha I) + (alpha I + Delta) > 0 — VERIFIED IN 0.05 SECONDS WITH TINY 10-DIGIT BAREISS!!
        # Check Gershgorin / Frobenius norm of Delta = W_frac - W_round!
        max_frob2 = Fraction(0)
        for sk, Wf in W_frac_map.items():
            n = len(Wf)
            # Round each entry of Wf to nearest int (remember Wf is ALREADY scaled by scale_D = 10^8!)
            Wr = [[int(round(float(Wf[i][j]))) for j in range(n)] for i in range(n)]
            f2 = Fraction(0)
            for i in range(n):
                for j in range(n):
                    d = Wf[i][j] - Wr[i][j]
                    f2 += d * d
            # Wait: max_delta_f can be ~100, so Wr - alpha I with alpha = ceil(sqrt(f2)) + 1 (since min_eig(Wr) ~ 1e-3 * 10^8 = 1e5 >> 100!)
            alpha = math.isqrt(f2.numerator // f2.denominator) + 2
            assert f2 < Fraction(alpha * alpha)
            W_shift = [[Wr[i][j] - (alpha if i == j else 0) for j in range(n)] for i in range(n)]
            ok, j, md = exact_ldlt_strict_pd(W_shift)
            assert ok, f"Shifted LDL^T failed on {sk}: alpha={alpha}, j={j}"
            max_frob2 = max(max_frob2, f2)
        print(f"*** ALL 40/40 MATRICES VERIFIED STRICTLY PD VIA EXACT FROBENIUS-WEYL SHIFTED LDL^T in {time.time()-tl:.2f}s! (max ||Delta||_F={math.sqrt(float(max_frob2)):.2f} << scale_D={scale_D}) ***")

    return W_frac_map, lcm_den, scale_D, K_amb_cache


def main():
    bdir = "/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round6/rigidity_c2"
    os.makedirs(f"{bdir}/certs", exist_ok=True)
    G5, Od5, Cs5, rep, CANON, slot5_v3, specs = get_deg5_setup()
    K_snap = snap_all_40_kernels(G5, slot5_v3, specs, f"{bdir}/pf_deg5_v3red.npz")

    mon = sorted(G5.keys())
    basis_rho, basis_S = build_sparse_pf_bases(mon, rep)
    print("\n=== STRICTLY POSITIVE DEFINITE SOLVE AT *EXACT* t == 1 (EPS = 0) WITH ALL 40/40 EXACT INTEGER K_c!! ===")
    # Check exact feasibility of K_snap (with static_reg=1e-8 and independent rows of A_act first!)
    res = solve_with_Kc(
        G5, Od5, Cs5, rep, slot5_v3, specs, K_snap, basis_rho, basis_S,
        static_reg_eps=1e-8, tol=1e-12, threads=4, verbose=True, fix_t1=True
    )
    assert res is not None
    s_val, mrd, mrc, Wo_f, Wi_f = res
    print(f"After FIX_T1: s_val={s_val:+.6e}, mrd={mrd:.3e}, mrc={mrc:.3e}")
    assert mrd < 1e-6 and mrc < 1e-6, (mrd, mrc)
    min_i = min(float(np.linalg.eigvalsh(W)[0]) for W in Wi_f.values())
    print(f"CONFIRMED STRICT PD AT EXACT t == 1!! min_eig(W_int_float) = {min_i:+.6e}, max_rd={mrd:.2e}, max_rc={mrc:.2e}")

    W_frac_map, lcm_den, scale_D, K_amb_cache = rationalize_exact_t1(
        G5, Od5, Cs5, rep, slot5_v3, specs, K_snap, Wi_f, scale_D=10**9
    )

    # Save ultra-compact exact rational certificate!
    # Store each W_c as: base integer upper triangle Wr (10-digit ints!) + sparse exact Fraction corrections
    # ONLY on the ~500 pivot entries (if lcm_den is huge), OR pure integers with global DEN if small!
    # Wait: even simpler, store `scale_D` (int) and for each matrix `tag`:
    #   fn, gm, vms, r_idx, m, r_c, K0_amb (list of sz 16 x r_c ints), K1_amb (list of sz 16 x r_c ints),
    #   W_int_upper (list of r_c(r_c+1)/2 ints = rounded W_frac),
    #   W_corr (list of [i, j, num_str_or_int, den_str_or_int] exact Fraction delta = W_frac - W_int)!
    # Check: JSON supports arbitrary-precision Python ints natively (`type(x) is int` in Python 3.9 json.load!!)!
    entries = {}
    tot_corr = 0
    for (fn, gm, vms, r_idx, m) in specs:
        sk = (fn, r_idx, m)
        tag = f"{fn}_r{r_idx}_m{m}"
        Wf = W_frac_map[sk]
        r_c = len(Wf)
        Wr_upper = []
        corrs = []
        for i in range(r_c):
            for j in range(i, r_c):
                f = Wf[i][j]
                ri = (f.numerator + f.denominator // 2) // f.denominator if f >= 0 else -((-f.numerator + f.denominator // 2) // f.denominator)
                Wr_upper.append(int(ri))
                df = f - ri
                if df != 0:
                    corrs.append([int(i), int(j), int(df.numerator), int(df.denominator)])
                    tot_corr += 1
        Kc = K_snap[sk]
        entries[tag] = {
            "tag": tag,
            "family": fn,
            "g_monom": [int(x) for x in gm],
            "vec_monoms": [[int(x) for x in v] for v in vms],
            "r_idx": int(r_idx),
            "mask": int(m),
            "rank": int(r_c),
            "K_rows": int(Kc.shape[0]),
            "K_int": [[int(Kc[r, c]) for c in range(r_c)] for r in range(Kc.shape[0])],
            "W_upper_int": Wr_upper,
            "W_corr_frac": corrs,
        }
    cert = {
        "schema": "pc1816_c2_exact_t1_deg5_s4_v1",
        "bound_num": 1,
        "bound_den": 1,
        "degree": 5,
        "scale_D": int(scale_D),
        "s4_group_order": 24,
        "slot_bases": {
            ",".join(str(x) for x in k): {
                "monom": [int(x) for x in k],
                "cols": [[int(slot5_v3[k][r, c]) for r in range(16)] for c in range(slot5_v3[k].shape[1])],
            }
            for k in sorted(slot5_v3)
        },
        "blocks": entries,
    }
    out_path = f"{bdir}/certs/cert_c2_exact_t1.json.gz"
    raw = json.dumps(cert, separators=(",", ":")).encode("utf-8")
    with gzip.open(out_path, "wb", compresslevel=9) as fh:
        fh.write(raw)
    sz_gz = os.path.getsize(out_path)
    print(f"\nSAVED {out_path}: raw={len(raw):,} B, gzip={sz_gz:,} B ({sz_gz/1024:.1f} KiB = {sz_gz/1048576:.4f} MiB <= 150 MiB!), tot_corr={tot_corr}")


if __name__ == "__main__":
    main()
