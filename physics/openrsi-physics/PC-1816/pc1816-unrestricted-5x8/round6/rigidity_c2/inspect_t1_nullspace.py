"""Phase 1 of exact t == 1 (EPS = 0) integer certificate builder for Theorem C2 (f_{C2} <= 1 in C^3)!
1. Check exact integer nullspaces of the 40 dual matrices in pf_deg5_v3red.npz (which gave td = 1.000000000000!).
   Wait: check whether the equality states are:
     - V3 = {|psi_a>, |psi_b>, |psi_c>} (already removed in slot5_v3!)
     - The Sym^2 edge states on w = (w_i, w_j, 0, 0) (where a = 1 for ALL a_0 = a_1 in span{e_2, e_3}!)
     - The 3-outcome a = b = c = 1/sqrt(6) states on w_k = 0 (complex! Re and Im parts!)
2. Re-solve deg5 V3-reduced in DUAL/PRIMAL form with exact analytic center (max s s.t. W_c >= s I, t == 1)
   in exact INTEGER column bases slot5_v3_int (no QR floats!).
"""
import math, time
from fractions import Fraction
import numpy as np
import scipy.sparse as sp
import clarabel

from explore_c2_dual import pt_mask
from test_polya_homog import build_homog_w_polys, elevate_deg
from solve_s4_pf_all8 import build_s4_rep_all8, perm_mon
from solve_s4_pf_sparse import build_sparse_pf_bases
from facial_reduce_deg4 import int_range_basis


def rref_float(M, tol=1e-4):
    """Row-reduced echelon form of float matrix M (m x n) with partial pivoting."""
    A = M.astype(float).copy()
    m, n = A.shape
    pivs = []
    r = 0
    for c in range(n):
        if r >= m: break
        p = r + int(np.argmax(np.abs(A[r:, c])))
        if abs(A[p, c]) < tol: continue
        A[[r, p]] = A[[p, r]]
        A[r] /= A[r, c]
        for i in range(m):
            if i != r and abs(A[i, c]) > 1e-15:
                A[i] -= A[i, c] * A[r]
        pivs.append(c)
        r += 1
    return A[:r], pivs


def int_nullspace_frac(A_int):
    """Exact integer matrix K (n x d_null) whose columns form a primitive integer basis of ker(A_int)."""
    m, n = A_int.shape
    M = [[Fraction(int(A_int[i, j])) for j in range(n)] for i in range(m)]
    pivs = []
    r = 0
    for c in range(n):
        if r >= m: break
        p = None
        for i in range(r, m):
            if M[i][c] != 0: p = i; break
        if p is None: continue
        M[r], M[p] = M[p], M[r]
        pv = M[r][c]
        M[r] = [x / pv for x in M[r]]
        for i in range(m):
            if i != r and M[i][c] != 0:
                fac = M[i][c]
                M[i] = [M[i][j] - fac * M[r][j] for j in range(n)]
        pivs.append(c)
        r += 1
    piv_set = set(pivs)
    free = [c for c in range(n) if c not in piv_set]
    cols = []
    for fc in free:
        vec = [Fraction(0)] * n
        vec[fc] = Fraction(1)
        for ri, pc in enumerate(pivs):
            vec[pc] = -M[ri][fc]
        lcm = 1
        for x in vec:
            lcm = lcm * x.denominator // math.gcd(lcm, x.denominator)
        ivec = [int(x * lcm) for x in vec]
        g = math.gcd(*[abs(x) for x in ivec if x != 0])
        cols.append([x // g for x in ivec])
    if not cols:
        return np.zeros((n, 0), dtype=np.int64)
    return np.array(cols, dtype=object).T  # n x d_null exact Python ints!


def main():
    bdir = "/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round6/rigidity_c2"
    Gten, Od, Cs = build_homog_w_polys()
    rep, CANON = build_s4_rep_all8(Gten, Od, Cs)
    G5 = {k: m.astype(np.int64) for k, m in elevate_deg(Gten, 4, 5).items()}
    Od5 = {k: m.astype(np.int64) for k, m in elevate_deg(Od, 4, 5).items()}
    Cs5 = [{k: m.astype(np.int64) for k, m in elevate_deg(C, 4, 5).items()} for C in Cs]
    slot5 = {k: int_range_basis(Gk) for k, Gk in G5.items()}

    def k4(a,b,c,d): return np.kron(np.kron(np.array(a, np.int64), np.array(b, np.int64)),
                                    np.kron(np.array(c, np.int64), np.array(d, np.int64)))
    V3 = np.column_stack([
        k4([1,-1],[1,-1],[1,0],[1,0]),
        k4([0,1],[1,0],[0,1],[1,1]),
        k4([1,0],[0,1],[1,1],[0,1]),
    ])
    # Exact integer basis of range(G5[k]) cap V3^perp!
    slot5_v3_int = {}
    for k, B in slot5.items():
        null = int_nullspace_frac(V3.T @ B)  # r x r_red
        if null.shape[1] == 0:
            slot5_v3_int[k] = np.zeros((16, 0), dtype=np.int64)
        else:
            C = B.astype(object) @ null
            # Reduce each col by gcd
            for j in range(C.shape[1]):
                g = math.gcd(*[abs(int(C[i, j])) for i in range(16) if C[i, j] != 0])
                C[:, j] //= g
            slot5_v3_int[k] = C.astype(np.int64)
            assert np.array_equal(V3.T @ slot5_v3_int[k], np.zeros((3, C.shape[1]), dtype=np.int64))
    print("Exact integer slot5_v3_int verified! max|entry| =", max(int(np.max(np.abs(B))) for B in slot5_v3_int.values() if B.size))

    # Inspect pf_deg5_v3red.npz eigenvalue spectra!
    data = np.load(f"{bdir}/pf_deg5_v3red.npz")
    keys = sorted([k for k in data.files if k != "t_dual"])
    print(f"\nLoaded pf_deg5_v3red.npz: t_dual = {float(data['t_dual']):.15f}, n_mats = {len(keys)}")
    n_tot_dim = 0; n_tot_null = 0
    for k in keys:
        Z = data[k]
        evs = np.linalg.eigvalsh(Z)
        # Look for gap around 1e-4 / 1e-3
        nt = int(np.sum(evs < 5e-4))
        mx_t = float(evs[nt-1]) if nt > 0 else 0.0
        mn_b = float(evs[nt]) if nt < len(evs) else 0.0
        n_tot_dim += len(evs); n_tot_null += nt
        if nt > 0 or k in ("Z_g001_0_0", "Z_g012_0_0", "Z_m2111_0_0", "Z_m3200_0_0"):
            print(f"  {k:16s} dim={len(evs):2d}: <5e-4:{nt:2d} (max={mx_t:.2e}) | min_pos={mn_b:.3e}  ratio={mn_b/max(mx_t,1e-16):.1f}x")
    print(f"Total dim={n_tot_dim}, total <5e-4={n_tot_null}")

    # Now check RREF of nullspace of pf_deg5_v3red mapped back into exact ambient slot5_v3_int coordinates!
    # Remember in inspect_deg5_kernel, b_list used np.linalg.qr(slot5_v3_svd[k]).
    # Even simpler: map nullvectors u to ambient 16*sz vectors v_a = Q_a u_a, where Q_a is same orthonormal basis!
    def e(i): t=[0,0,0,0]; t[i]=1; return tuple(t)
    vec4 = [e(0), e(1), e(2), e(3)]
    fams5 = {
        "g001": ((2,1,0,0), vec4),
        "g012": ((1,1,1,0), vec4),
        "m3200": ((3,2,0,0), [(0,0,0,0)]),
        "m2111": ((2,1,1,1), [(0,0,0,0)]),
    }
    # Reconstruct exact same b_list as inspect_deg5_kernel.py!
    slot5_v3_svd = {}
    for k, B in slot5.items():
        Bf = B.astype(float)
        _, S, Vt = np.linalg.svd(V3.T.astype(float) @ Bf, full_matrices=True)
        rk = int(np.sum(S > 1e-10))
        slot5_v3_svd[k] = np.linalg.qr(Bf @ Vt[rk:].T)[0]

    print("\n--- Testing if ALL remaining nullvectors of pf_deg5_v3red have SMALL EXACT RATIONAL RREF in ambient Z^{16}!! ---")
    # Transform nullvectors u_c (Z u_c = 0) into Z_int coordinates:
    #   Z_full = Q Z_sub Q^T; Z_full = B_int Z_int B_int^T where B_int = Q R (R = Q^T B_int, invertible!)
    #   Z_sub = R Z_int R^T => Z_int (R^T u_c) = 0!!
    # So n_int = R^T u_c = B_int^T (Q u_c) lies in ker(Z_int)!!
    for key in ["Z_m3200_0_0", "Z_m2111_0_0", "Z_m2111_0_1", "Z_m2111_0_2", "Z_m2111_0_3", "Z_g001_0_0", "Z_g012_0_0"]:
        _, fn, rs, ms = key.split("_")
        gm, vms = fams5[fn]
        Q_list = [slot5_v3_svd[tuple(gm[t]+2*v[t] for t in range(4))] for v in vms]
        B_list = [slot5_v3_int[tuple(gm[t]+2*v[t] for t in range(4))].astype(float) for v in vms]
        offs = [0]
        for B in B_list: offs.append(offs[-1] + B.shape[1])
        dh = offs[-1]
        Z = data[key]
        evs, vecs = np.linalg.eigh(Z)
        # Find sharp gap
        nt = int(np.sum(evs < 5e-4))
        if nt == 0:
            print(f"  {key}: FULL RANK! min_eig={evs[0]:.4e}")
            continue
        Nmat = vecs[:, :nt]  # (2*dh) x nt
        # Map via R^T = block_diag(B_a^T Q_a) on both halves
        Nint = np.zeros_like(Nmat)
        for h in (0, 1):
            for a in range(len(vms)):
                s0, s1 = h*dh + offs[a], h*dh + offs[a+1]
                Nint[s0:s1, :] = B_list[a].T @ Q_list[a] @ Nmat[s0:s1, :]
        rr, pivs = rref_float(Nint.T, tol=1e-3)
        # Check max distance of entries of rr to rationals with denominator <= 12!
        max_err = 0.0; max_den = 1
        for x in rr.ravel():
            if abs(x) < 1e-4: continue
            fr = Fraction(float(x)).limit_denominator(24)
            max_err = max(max_err, abs(float(x) - float(fr)))
            max_den = max(max_den, fr.denominator)
        print(f"  {key:15s}: n_null={nt:2d}, RREF max_err_to_Q(den<=24) = {max_err:.3e}, max_den={max_den}")
        if max_err > 1e-2:
            print(f"    sample row 0 (den<=120): {[str(Fraction(float(x)).limit_denominator(120)) if abs(x)>1e-3 else '0' for x in rr[0][:12]]}")
            print(f"    evs around cut: {np.round(evs[max(0,nt-3):min(len(evs),nt+4)], 6)}")


if __name__ == "__main__":
    main()
