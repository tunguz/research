"""Exploratory analysis of 4-qubit PPT duals for f_C2, simple, pure28, exact31,
plus boundary strata (rank<=2, u_3=0) and (2,1,1,1) 3-qubit PPT.
"""
import math
import time
import numpy as np
import scipy.sparse as sp
import clarabel

np.set_printoptions(precision=5, suppress=True, linewidth=140)


def pt_mask(M, mask, nq=4):
    d = 1 << nq
    T = M.reshape([2] * (2 * nq))
    perm = list(range(2 * nq))
    for q in range(nq):
        if (mask >> q) & 1:
            perm[q], perm[nq + q] = perm[nq + q], perm[q]
    return T.transpose(perm).reshape(d, d)


def basis_Hi(v):
    """Real orthonormal 4x2 bases E_i for H_i = {z in C^4 : z_i = 0, z . v = 0}.
    Requires v_i < ||v|| (i.e. at least one other component of v is nonzero)."""
    v = np.asarray(v, dtype=float)
    v = v / np.linalg.norm(v)
    Es = []
    for i in range(4):
        idx = [j for j in range(4) if j != i]
        uv = v[idx]
        nuv = np.linalg.norm(uv)
        assert nuv > 1e-14, f"Degenerate v={v} at i={i}"
        e0 = np.array([-uv[1], uv[0], 0.0])
        if np.linalg.norm(e0) < 1e-10:
            e0 = np.array([0.0, -uv[2], uv[1]])
        e0 /= np.linalg.norm(e0)
        e1 = np.cross(uv, e0)
        e1 /= np.linalg.norm(e1)
        E = np.zeros((4, 2), dtype=float)
        E[idx, 0] = e0
        E[idx, 1] = e1
        Es.append(E)
    return Es


def pair_op_2q(Ei, Ej):
    """4D tensor K[p0,p1,q0,q1] such that <x_i x_j | K | x_i x_j> = |<Ei x_i | Ej x_j>|^2."""
    M = Ei.conj().T @ Ej  # 2x2
    # (x_i^* M x_j)(x_j^* M^* x_i) = sum M_{p0,q1} (M^*)_{p1,q0} = M_{p0,q1} conj(M_{q0,p1})
    return np.einsum("ab,cd->adcb", M, M.conj())


def place_2q(K, i, j):
    T = np.zeros([2] * 8, dtype=complex)
    for p in np.ndindex(2, 2, 2, 2):
        for q in np.ndindex(2, 2, 2, 2):
            ok = True
            for r in range(4):
                if r != i and r != j and p[r] != q[r]:
                    ok = False
                    break
            if ok:
                T[p + q] = K[p[i], p[j], q[i], q[j]]
    return T.reshape(16, 16)


def place_pair_prod(K1, i, j, K2, k, l):
    T = np.zeros([2] * 8, dtype=complex)
    for p in np.ndindex(2, 2, 2, 2):
        for q in np.ndindex(2, 2, 2, 2):
            T[p + q] = K1[p[i], p[j], q[i], q[j]] * K2[p[k], p[l], q[k], q[l]]
    return T.reshape(16, 16)


def place_adj_prod(Es, i, j, k):
    """|<ai|aj>|^2 |<ai|ak>|^2 is degree 2 in xi,xi^*! Wait: NOT multilinear in |xi><xi|!"""
    raise NotImplementedError("sadj is degree 2 in rho_i (needs 2 copies or Sym^2(C^2)!)")


def cyc_op(Es, i, j, k, l, phi=0.0):
    M1 = Es[i].conj().T @ Es[j]
    M2 = Es[j].conj().T @ Es[k]
    M3 = Es[k].conj().T @ Es[l]
    M4 = Es[l].conj().T @ Es[i]
    fac = np.exp(1j * phi)
    T = np.zeros([2] * 8, dtype=complex)
    for p in np.ndindex(2, 2, 2, 2):
        for q in np.ndindex(2, 2, 2, 2):
            T[p + q] = fac * M1[p[i], q[j]] * M2[p[j], q[k]] * M3[p[k], q[l]] * M4[p[l], q[i]]
    M = T.reshape(16, 16)
    return 0.5 * (M + M.conj().T)


def build_O_fc2(v, phis=(0.0, 0.0, 0.0)):
    Es = basis_Hi(v)
    Ks = {}
    for i in range(4):
        for j in range(i + 1, 4):
            Ks[(i, j)] = pair_op_2q(Es[i], Es[j])
    O = (
        place_pair_prod(Ks[(0, 1)], 0, 1, Ks[(2, 3)], 2, 3)
        + place_pair_prod(Ks[(0, 2)], 0, 2, Ks[(1, 3)], 1, 3)
        + place_pair_prod(Ks[(0, 3)], 0, 3, Ks[(1, 2)], 1, 2)
        + cyc_op(Es, 0, 1, 3, 2, phis[0])
        + cyc_op(Es, 0, 1, 2, 3, phis[1])
        + cyc_op(Es, 0, 2, 1, 3, phis[2])
    )
    return O, Es


def build_O_fc2_pieces(v):
    """Return O_diag, C1, C2, C3 (where O(v, phi) = O_diag + sum Re(e^{i phi_r} C_r))."""
    Es = basis_Hi(v)
    Ks = {(i, j): pair_op_2q(Es[i], Es[j]) for i in range(4) for j in range(i + 1, 4)}
    O_diag = (
        place_pair_prod(Ks[(0, 1)], 0, 1, Ks[(2, 3)], 2, 3)
        + place_pair_prod(Ks[(0, 2)], 0, 2, Ks[(1, 3)], 1, 3)
        + place_pair_prod(Ks[(0, 3)], 0, 3, Ks[(1, 2)], 1, 2)
    ).real
    def raw_cyc(i, j, k, l):
        M1 = Es[i].T @ Es[j]
        M2 = Es[j].T @ Es[k]
        M3 = Es[k].T @ Es[l]
        M4 = Es[l].T @ Es[i]
        T = np.zeros([2] * 8, dtype=float)
        for p in np.ndindex(2, 2, 2, 2):
            for q in np.ndindex(2, 2, 2, 2):
                T[p + q] = M1[p[i], q[j]] * M2[p[j], q[k]] * M3[p[k], q[l]] * M4[p[l], q[i]]
        return T.reshape(16, 16)
    C1 = raw_cyc(0, 1, 3, 2)
    C2 = raw_cyc(0, 1, 2, 3)
    C3 = raw_cyc(0, 2, 1, 3)
    return O_diag, C1, C2, C3, Es


def solve_ppt_real16_dual(O_real, masks=(0, 3, 5, 6), return_duals=False, tol=1e-10):
    """Solve primal max Tr(O rho) s.t. Tr rho=1, rho^{T_m} >= 0, and extract dual Y_m >= 0
    satisfying t I - O = sum_m Y_m^{T_m}."""
    s2 = math.sqrt(2.0)
    n = 16
    k = n * (n + 1) // 2
    pos = {}
    kk = 0
    for j in range(n):
        for i in range(j + 1):
            pos[(i, j)] = kk
            kk += 1
    ri, rj, rv, bl, cones = [], [], [], [], []
    rc = 0
    for i in range(n):
        ri.append(rc); rj.append(pos[(i, i)]); rv.append(1.0)
    bl.append(np.array([1.0])); cones.append(clarabel.ZeroConeT(1)); rc += 1
    for m in masks:
        for r in range(n):
            for c in range(r, n):
                rb = [(r >> (3 - q)) & 1 for q in range(4)]
                cb = [(c >> (3 - q)) & 1 for q in range(4)]
                for q in range(4):
                    if (m >> q) & 1:
                        rb[q], cb[q] = cb[q], rb[q]
                r2 = sum(rb[q] << (3 - q) for q in range(4))
                c2 = sum(cb[q] << (3 - q) for q in range(4))
                ri.append(rc + pos[(r, c)])
                rj.append(pos[(min(r2, c2), max(r2, c2))])
                rv.append(-(1.0 if r == c else s2))
        bl.append(np.zeros(k)); cones.append(clarabel.PSDTriangleConeT(n)); rc += k
    qv = np.zeros(k)
    for j in range(n):
        for i in range(j + 1):
            qv[pos[(i, j)]] = -O_real[i, j] * (1.0 if i == j else 2.0)
    st = clarabel.DefaultSettings()
    st.verbose = False
    st.tol_gap_abs = tol
    st.tol_gap_rel = tol
    st.tol_feas = tol
    sol = clarabel.DefaultSolver(
        sp.csc_matrix((k, k)), qv, sp.csc_matrix((rv, (ri, rj)), shape=(rc, k)),
        np.concatenate(bl), cones, st
    ).solve()
    val = -float(sol.obj_val)
    if not return_duals:
        return val
    z = np.asarray(sol.z)
    t_dual = -float(z[0])
    Ys = {}
    off = 1
    for m in masks:
        zm = z[off:off + k]
        off += k
        Y = np.zeros((n, n))
        for j in range(n):
            for i in range(j + 1):
                v_ij = zm[pos[(i, j)]] / (1.0 if i == j else s2)
                Y[i, j] = Y[j, i] = v_ij
        Ys[m] = Y
    # Check residual t_dual * I - O_real - sum_m Y_m^{T_m}
    recon = sum(pt_mask(Ys[m], m) for m in masks)
    res = np.linalg.norm(t_dual * np.eye(n) - O_real - recon)
    if res > 1e-5:
        t_dual = float(z[0])
        res = np.linalg.norm(t_dual * np.eye(n) - O_real - recon)
    return val, t_dual, Ys, res


def solve_ppt_herm16_dual(O_herm, masks=(0, 3, 5, 6), return_duals=False, tol=1e-9):
    """Exact Hermitian 4-qubit PPT via 32x32 real embedding (rho = X + i Y)."""
    s2 = math.sqrt(2.0)
    n = 16
    pX = {}; kx = 0
    for j in range(n):
        for i in range(j + 1):
            pX[(i, j)] = kx; kx += 1
    pY = {}; ky = 0
    for j in range(n):
        for i in range(j):
            pY[(i, j)] = kx + ky; ky += 1
    nv = kx + ky
    p32 = {}; k32 = 0
    for j in range(32):
        for i in range(j + 1):
            p32[(i, j)] = k32; k32 += 1
    ri, rj, rv, bl, cones = [], [], [], [], []
    rc = 0
    for i in range(n):
        ri.append(rc); rj.append(pX[(i, i)]); rv.append(1.0)
    bl.append(np.array([1.0])); cones.append(clarabel.ZeroConeT(1)); rc += 1
    for m in masks:
        for r in range(n):
            for c in range(n):
                rb = [(r >> (3 - q)) & 1 for q in range(4)]
                cb = [(c >> (3 - q)) & 1 for q in range(4)]
                for q in range(4):
                    if (m >> q) & 1:
                        rb[q], cb[q] = cb[q], rb[q]
                r2 = sum(rb[q] << (3 - q) for q in range(4))
                c2 = sum(cb[q] << (3 - q) for q in range(4))
                vx = pX[(min(r2, c2), max(r2, c2))]
                if r <= c:
                    w_e = -(1.0 if r == c else s2)
                    ri.append(rc + p32[(r, c)]); rj.append(vx); rv.append(w_e)
                    ri.append(rc + p32[(16 + r, 16 + c)]); rj.append(vx); rv.append(w_e)
                if r2 != c2:
                    vy = pY[(min(r2, c2), max(r2, c2))]
                    sgn = 1.0 if r2 < c2 else -1.0
                    ri.append(rc + p32[(r, 16 + c)]); rj.append(vy); rv.append(sgn * s2)
        bl.append(np.zeros(k32)); cones.append(clarabel.PSDTriangleConeT(32)); rc += k32
    qv = np.zeros(nv)
    Or, Oi = O_herm.real, O_herm.imag
    for j in range(n):
        for i in range(j + 1):
            qv[pX[(i, j)]] = -Or[i, j] * (1.0 if i == j else 2.0)
        for i in range(j):
            # Tr(Or X - Oi Y); Oi skew, Y skew -> -sum_{i!=j} Oi[i,j] Y[j,i] = +2 sum_{i<j} Oi[i,j] Y[i,j]
            qv[pY[(i, j)]] = -2.0 * Oi[i, j]
    st = clarabel.DefaultSettings()
    st.verbose = False
    st.tol_gap_abs = tol
    st.tol_gap_rel = tol
    st.tol_feas = tol
    sol = clarabel.DefaultSolver(
        sp.csc_matrix((nv, nv)), qv, sp.csc_matrix((rv, (ri, rj)), shape=(rc, nv)),
        np.concatenate(bl), cones, st
    ).solve()
    val = -float(sol.obj_val)
    if not return_duals:
        return val
    # Verify primal trace & PPT
    x = np.asarray(sol.x)
    X = np.zeros((n, n)); Yp = np.zeros((n, n))
    for j in range(n):
        for i in range(j + 1):
            X[i, j] = X[j, i] = x[pX[(i, j)]]
        for i in range(j):
            Yp[i, j] = x[pY[(i, j)]]; Yp[j, i] = -Yp[i, j]
    rho = X + 1j * Yp
    tr_check = float(np.trace(O_herm @ rho).real)
    assert abs(tr_check - val) < 1e-6, (tr_check, val)
    z = np.asarray(sol.z)
    t_dual = -float(z[0])
    Ys = {}
    off = 1
    for m in masks:
        zm = z[off:off + k32]
        off += k32
        Z32 = np.zeros((32, 32))
        for j in range(32):
            for i in range(j + 1):
                Z32[i, j] = Z32[j, i] = zm[p32[(i, j)]] / (1.0 if i == j else s2)
        # Herm dual from Z32 = [[A, -B],[B, A]] -> H = (A1+A2) + i (B21 - B12)
        A = Z32[:16, :16] + Z32[16:, 16:]
        B = Z32[16:, :16] - Z32[:16, 16:]
        H = A + 1j * B
        Ys[m] = H
    recon = sum(pt_mask(Ys[m], m) for m in masks)
    res = np.linalg.norm(t_dual * np.eye(n) - O_herm - recon)
    if res > 1e-5:
        t_dual = float(z[0])
        res = np.linalg.norm(t_dual * np.eye(n) - O_herm - recon)
    if res > 1e-5:
        # try conjugate sign on B
        Ys = {m: Ys[m].conj() for m in masks}
        recon = sum(pt_mask(Ys[m], m) for m in masks)
        res = np.linalg.norm(t_dual * np.eye(n) - O_herm - recon)
    return val, t_dual, Ys, res


def test_real_duals():
    print("=== 1. Real 16x16 PPT dual structure at symmetric/rational v ===")
    vs = [
        ("1,1,1,1", [1, 1, 1, 1]),
        ("2,1,1,1", [2, 1, 1, 1]),
        ("3,2,1,1", [3, 2, 1, 1]),
        ("1,1,0,0", [1, 1, 0, 0]),
        ("2,1,1,0", [2, 1, 1, 0]),
        ("1,1,1,0", [1, 1, 1, 0]),
        ("10,1,1,1", [10, 1, 1, 1]),
        ("100,1,1,1", [100, 1, 1, 1]),
        ("5,1,0,0", [5, 1, 0, 0]),
    ]
    for name, vv in vs:
        O, _ = build_O_fc2(vv, (0.0, 0.0, 0.0))
        O = O.real
        val, td, Ys, res = solve_ppt_real16_dual(O, return_duals=True)
        ranks = {m: int(np.sum(np.linalg.eigvalsh(Ys[m]) > 1e-6)) for m in (0, 3, 5, 6)}
        trs = {m: round(float(np.trace(Ys[m])), 5) for m in (0, 3, 5, 6)}
        print(f"v=({name:9s}): val={val:.10f}  res={res:.2e}  ranks={ranks}  traces={trs}")
        if name == "1,1,1,1":
            for m in (0, 3, 5, 6):
                evs = np.linalg.eigvalsh(Ys[m])
                print(f"   m={m} eigs: {evs[evs > 1e-6]}")
    print("\n--- Testing min-trace dual vs mask subsets ---")
    for name, vv in [("1,1,1,1", [1,1,1,1]), ("2,1,1,1", [2,1,1,1]), ("10,1,1,1", [10,1,1,1]), ("1,1,0,0", [1,1,0,0])]:
        O = build_O_fc2(vv, (0,0,0))[0].real
        for mset in [(0,), (0,1,2,4,8), (3,5,6), (0,3,5,6), (0,1,2,3,4,5,6,7)]:
            v_m = solve_ppt_real16_dual(O, masks=mset)
            print(f"   v=({name:8s}) masks={str(mset):24s} -> {v_m:.9f}")


def test_phase_sweep():
    print("\n=== 2. Complex Hermitian 32x32 PPT phase sweep (adversarial + random) ===")
    rng = np.random.default_rng(202606)
    worst = (-1e9, None, None)
    # Test fixed interesting (v, phi)
    special_phis = [
        (0, 0, 0),
        (math.pi, 0, 0),
        (math.pi, math.pi, 0),
        (math.pi, math.pi, math.pi),
        (math.pi/2, math.pi/2, math.pi/2),
        (math.pi/2, -math.pi/2, math.pi),
        (2*math.pi/3, 2*math.pi/3, 2*math.pi/3),
        (2*math.pi/3, -2*math.pi/3, 0),
        (0.41, -0.87, 1.23),
    ]
    for name, vv in [("1,1,1,1", [1,1,1,1]), ("2,1,1,1", [2,1,1,1]), ("10,1,1,1", [10,1,1,1]), ("1,1,1,0", [1,1,1,0]), ("1,1,0,0", [1,1,0,0]), ("50,2,1,0.5", [50,2,1,0.5])]:
        for ph in special_phis:
            O, _ = build_O_fc2(vv, ph)
            val, td, Ys, res = solve_ppt_herm16_dual(O, return_duals=True)
            if val > worst[0]:
                worst = (val, name, ph)
            if val > 1.0 + 1e-6:
                print(f"  EXCEEDS 1! v=({name}) ph={np.round(ph,3)} val={val:.9f} res={res:.2e}")
    print(f"Special sweep worst: val={worst[0]:.10f} at v={worst[1]}, ph={np.round(worst[2],3)}")
    # Print dual eigenvalues at (1,1,1,1) with ph=(0.41,-0.87,1.23) and (pi,0,0)
    for ph in [(0,0,0), (math.pi,0,0), (math.pi/2, 0, 0), (0.41, -0.87, 1.23)]:
        O, _ = build_O_fc2([1,1,1,1], ph)
        val, td, Ys, res = solve_ppt_herm16_dual(O, return_duals=True)
        ranks = {m: int(np.sum(np.linalg.eigvalsh(Ys[m]) > 1e-5)) for m in (0, 3, 5, 6)}
        trs = {m: round(float(np.trace(Ys[m]).real), 5) for m in (0, 3, 5, 6)}
        print(f"  v=(1,1,1,1) ph={np.round(ph,3)}: val={val:.9f} res={res:.2e} ranks={ranks} trs={trs}")
    # Random sweep: 60 points (incl. extreme log-uniform v!)
    worst_r = (-1e9, None, None)
    for k in range(60):
        if k < 25:
            vv = np.abs(rng.normal(size=4))
        elif k < 45:
            vv = 10.0 ** rng.uniform(-3.0, 0.0, size=4)
        else:
            vv = np.array([1.0, rng.uniform(0, 1), rng.uniform(0, 1), 0.0])
        vv = np.sort(vv)[::-1]
        if np.linalg.norm(vv[1:]) < 1e-4:
            vv[1] = 1e-3
        ph = tuple(rng.uniform(-math.pi, math.pi, size=3))
        O, _ = build_O_fc2(vv, ph)
        val = solve_ppt_herm16_dual(O, return_duals=False)
        if val > worst_r[0]:
            worst_r = (val, vv / np.linalg.norm(vv), ph)
    print(f"Random 60 sweep worst: val={worst_r[0]:.10f} at v={np.round(worst_r[1],4)} ph={np.round(worst_r[2],3)}")


def test_single_phase_elimination():
    """Check whether we can drop the complex phase dependence by testing if
    max_rho Tr(O_diag rho) + |Tr(C1 rho)| + |Tr(C2 rho)| + |Tr(C3 rho)| <= 1 over PPT!
    Wait: that's the EXACT same as max_{phi in T^3} max_{rho in PPT} Tr(O(phi) rho) by Sion minimax!!"""
    print("\n=== 3. Check sum_r ||C_r|| and phase-independent / decoupled PPT! ===")
    # Even simpler: check max Tr(O_diag rho) + max|Tr C1 rho|? No, check
    # max_{rho in PPT} Tr( (O_diag + c1 C1_sym + c2 C2_sym + c3 C3_sym) rho )
    # Wait: what is max_{rho in PPT} Tr(O_diag rho) alone? (Should be 1!)
    for name, vv in [("1,1,1,1", [1,1,1,1]), ("2,1,1,1", [2,1,1,1]), ("10,1,1,1", [10,1,1,1])]:
        Od, C1, C2, C3, _ = build_O_fc2_pieces(vv)
        print(f"v=({name}): max PPT O_diag={solve_ppt_real16_dual(Od):.8f}")
        # Check if C1, C2, C3 are symmetric or NOT!
        print(f"   ||C1-C1.T||={np.linalg.norm(C1-C1.T):.5f}, ||C1^{{T_3}}||, hermitian ranks:")
        for r, C in enumerate([C1, C2, C3], 1):
            print(f"   C{r}: norm={np.linalg.norm(C):.4f}, sym_norm={np.linalg.norm(0.5*(C+C.T)):.4f}, skew_norm={np.linalg.norm(0.5*(C-C.T)):.4f}")
        # Check if a SINGLE Y_m(v) with m in [0,3,5,6] works with simple phase scaling:
        # e.g. does (O_diag + e^{i phi1} C1 + ... ) relate to C_1^{T_3} being PSD?!
        for m in (0, 3, 5, 6):
            Od_pt = pt_mask(Od, m)
            evs = np.linalg.eigvalsh(Od_pt)
            print(f"   m={m}: eigs(O_diag^Tm) in [{evs[0]:.4f}, {evs[-1]:.4f}]")


def test_234_swap_symmetry():
    """Check eigenvalue/matrix structure of I - O(v, 0) in the AMBIENT C^4^{x4} space
    and check the minimal-rank / trace-weighted dual at v=(1,1,1,1)."""
    print("\n=== 4. Inspect eigenvalues of O(v, phi) directly & ambient duals ===")
    for name, vv in [("1,1,1,1", [1,1,1,1]), ("2,1,1,1", [2,1,1,1]), ("10,1,1,1", [10,1,1,1]), ("1,1,0,0", [1,1,0,0])]:
        O0, Es = build_O_fc2(vv, (0, 0, 0))
        evs = np.linalg.eigvalsh(O0.real)
        print(f"v=({name:8s}): eig(O(0)) min={evs[0]:.5f} max={evs[-1]:.5f}  top5={np.round(evs[-5:],5)}")
        Opi, _ = build_O_fc2(vv, (math.pi, math.pi, math.pi))
        evsp = np.linalg.eigvalsh(Opi.real)
        print(f"   O(pi,pi,pi)  max={evsp[-1]:.5f}  top5={np.round(evsp[-5:],5)}")
        # Check partial transposes of O(0)!
        for m in (3, 5, 6):
            em = np.linalg.eigvalsh(pt_mask(O0.real, m))
            print(f"   O(0)^T_{m}     min={em[0]:.5f} max={em[-1]:.5f}")


def test_simple_pure28_sym2():
    """WAIT: simple & pure28 are degree-2 in each |a_i><a_i|, so they are linear on Sym^2(H_i) (qutrits! 3^4 = 81 dim)!
    Check also linear functional f_C2 vs real (a,b,c) upper bound!"""
    print("\n=== 5. Check ambient operator norm of I - O(1,1,1,1) ===")
    vv = np.array([0.5, 0.5, 0.5, 0.5])
    # Check if O(v, phi) has simple dual using ONLY Y_3, Y_5, Y_6 at v=(1,1,1,1)!
    for ph in [(0,0,0), (math.pi, 0, 0), (math.pi, math.pi, math.pi), (0.41, -0.87, 1.23), (math.pi/2, math.pi/2, math.pi/2)]:
        O, _ = build_O_fc2(vv, ph)
        v356 = solve_ppt_herm16_dual(O, masks=(3, 5, 6))
        v0356 = solve_ppt_herm16_dual(O, masks=(0, 3, 5, 6))
        print(f"v=(1,1,1,1) ph={np.round(ph,3)}: masks(3,5,6)={v356:.9f}  masks(0,3,5,6)={v0356:.9f}")


if __name__ == "__main__":
    t0 = time.time()
    test_real_duals()
    test_phase_sweep()
    test_single_phase_elimination()
    test_234_swap_symmetry()
    test_simple_pure28_sym2()
    print(f"\nDone in {time.time() - t0:.2f}s")
