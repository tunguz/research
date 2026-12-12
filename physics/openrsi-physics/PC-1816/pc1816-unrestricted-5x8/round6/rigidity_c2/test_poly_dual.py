"""Route A probe:
1. Verify exact polynomial basis F_i depends ONLY on s = t^2 (no odd powers of t!)
2. Find a super-clean exact rational / symbolic phase-free dual at v = (1,1,1,1) (s=1,p=1,q=1)
   and check the exact degree of the polynomial identity Gten - Od, C_r in (s, p, q).
3. Test degree-1, 2, 3 polynomial dual W_{m,r}(s) along the 1D slice p=q=1, s in [0, 1],
   solving a SINGLE SDP requiring exact polynomial coefficient matching + PSD on Chebyshev nodes!
4. Also test exact rank<=2 (qubit) and u_3=0 (coplanar triple) boundary strata + high-precision
   C^3 counterexample check (checking f_C2 <= 1 across all strata).
"""
import math
import time
import numpy as np
import scipy.sparse as sp
import clarabel

from explore_c2_dual import pt_mask


def poly_pieces_s(s, p, q):
    """Exact polynomial matrices Gten, Od, [C1, C2, C3] in (s, p, q) where s = t^2 in [0, 1], 0<=q<=p<=1."""
    G0 = np.array([[1 + p*p, p*q], [p*q, 1 + q*q]], dtype=float)
    G1 = np.array([[1 + s*p*p, s*p*q], [s*p*q, 1 + s*q*q]], dtype=float)
    G2 = np.array([[1 + s, s*q], [s*q, 1 + s*q*q]], dtype=float)
    G3 = np.array([[1 + s, s*p], [s*p, 1 + s*p*p]], dtype=float)
    Ms = {}
    Ms[(0, 0)] = G0; Ms[(1, 1)] = G1; Ms[(2, 2)] = G2; Ms[(3, 3)] = G3
    Ms[(0, 1)] = np.array([[1.0, 0.0], [0.0, 1.0]])
    Ms[(0, 2)] = np.array([[-p, 0.0], [-q, 1.0]])
    Ms[(0, 3)] = np.array([[-p, 1.0], [-q, 0.0]])
    Ms[(1, 2)] = np.array([[s*p, s*p*q], [s*q, 1.0 + s*q*q]])
    Ms[(1, 3)] = np.array([[s*p, 1.0 + s*p*p], [s*q, s*p*q]])
    Ms[(2, 3)] = np.array([[1.0 + s, s*p], [s*q, s*p*q]])
    for i in range(4):
        for j in range(i):
            Ms[(i, j)] = Ms[(j, i)].T
    Gten = np.kron(np.kron(G0, G1), np.kron(G2, G3))

    def pair_op(i, j):
        M = Ms[(i, j)]
        return np.einsum("ab,cd->adcb", M, M)

    def place_pair_prod(i, j, k, l):
        K1 = pair_op(i, j); K2 = pair_op(k, l)
        # Fast vectorized placement via transpose
        T = np.einsum("abcd,efgh->aebfcgdh", K1, K2)  # axes: i,k,j,l, i',k',j',l'
        order = [i, k, j, l, 4+i, 4+k, 4+j, 4+l]
        inv = [0]*8
        for pos, ax in enumerate(order):
            inv[ax] = pos
        return T.transpose(inv).reshape(16, 16)

    def raw_cyc(i, j, k, l):
        M1, M2, M3, M4 = Ms[(i, j)], Ms[(j, k)], Ms[(k, l)], Ms[(l, i)]
        # T[p_i, q_j, p_j, q_k, p_k, q_l, p_l, q_i]
        T = np.einsum("ab,cd,ef,gh->abcdefgh", M1, M2, M3, M4)
        order = [i, 4+j, j, 4+k, k, 4+l, l, 4+i]
        inv = [0]*8
        for pos, ax in enumerate(order):
            inv[ax] = pos
        return T.transpose(inv).reshape(16, 16)

    Od = place_pair_prod(0, 1, 2, 3) + place_pair_prod(0, 2, 1, 3) + place_pair_prod(0, 3, 1, 2)
    Cs = [raw_cyc(0, 1, 3, 2), raw_cyc(0, 1, 2, 3), raw_cyc(0, 2, 1, 3)]
    return Gten, Od, Cs


def test_poly_identity():
    from verify_phase_free_and_sym import build_poly_pieces
    rng = np.random.default_rng(1)
    for _ in range(10):
        t = rng.uniform(0, 1); p = rng.uniform(0, 1); q = rng.uniform(0, p)
        G1, O1, C1, _ = build_poly_pieces(t, p, q, orthonormalize=False)
        G2, O2, C2 = poly_pieces_s(t*t, p, q)
        assert np.linalg.norm(G1 - G2) < 1e-13
        assert np.linalg.norm(O1 - O2) < 1e-13
        for r in range(3):
            assert np.linalg.norm(C1[r] - C2[r]) < 1e-13
    # Verify exact degree in s (should be <= 3!)
    for (p, q) in [(1, 1), (0.7, 0.3)]:
        ss = np.linspace(0, 1, 6)
        Gs = [poly_pieces_s(s, p, q)[0] for s in ss]
        Os = [poly_pieces_s(s, p, q)[1] for s in ss]
        C0s = [poly_pieces_s(s, p, q)[2][0] for s in ss]
        for nm, arr in [("Gten", Gs), ("Od", Os), ("C1", C0s)]:
            # 4th finite difference
            d4 = arr[4] - 4*arr[3] + 6*arr[2] - 4*arr[1] + arr[0]
            d3 = arr[3] - 3*arr[2] + 3*arr[1] - arr[0]
            print(f"  (p={p},q={q}) {nm}: ||d3||={np.linalg.norm(d3):.4f}, ||d4||={np.linalg.norm(d4):.2e}")


def test_1d_poly_dual_real16(deg_s=3):
    """Test whether along the 1D slice p=q=1, s in [0, 1], there exists a REAL 16x16
    polynomial PPT dual Y_m(s) = sum_{k=0}^{deg_s} s^k Y_{m,k} (m in {0,3,5,6}) such that:
      sum_m Y_m(s)^{T_m} == (1 + eps) Gten(s) - Od(s) - 0.5*sum_r (C_r(s) + C_r(s)^T)   IDENTICALLY in s,
      and Y_m(s) >= 0 for ALL s in [0, 1] (enforced via exact Markov-Lukacs matrix SOS!).
    Markov-Lukacs on [0, 1]:
      If deg_s = 2: Y_m(s) = B0(s)^T P_m B0(s) + s(1-s) Q_m   (P_m: 32x32, Q_m: 16x16)!
      If deg_s = 3: Y_m(s) = s * B1(s)^T P_m B1(s) + (1-s) * B1(s)^T Q_m B1(s)  (P_m, Q_m: 32x32)!
    """
    assert deg_s in (2, 3)
    # Extract exact polynomial coefficients M_k of target M(s) = sum_{k=0}^3 s^k M_k
    # Using s = 0, 1, 2, 3 Lagrange/Vandermonde
    ss = np.array([0.0, 1.0, 2.0, 3.0])
    Vinv = np.linalg.inv(np.vander(ss, increasing=True))
    G_s = [poly_pieces_s(s, 1, 1)[0] for s in ss]
    O_s = []
    for s in ss:
        _, Od, Cs = poly_pieces_s(s, 1, 1)
        O_s.append(Od + 0.5 * sum(C + C.T for C in Cs))
    G_coef = [sum(Vinv[k, j] * G_s[j] for j in range(4)) for k in range(4)]
    O_coef = [sum(Vinv[k, j] * O_s[j] for j in range(4)) for k in range(4)]
    # Verify exact degree 3
    Gt, Odt, Cst = poly_pieces_s(0.37, 1, 1)
    assert np.linalg.norm(sum(0.37**k * G_coef[k] for k in range(4)) - Gt) < 1e-12
    assert np.linalg.norm(sum(0.37**k * O_coef[k] for k in range(4)) - (Odt + 0.5*sum(C+C.T for C in Cst))) < 1e-12
    print(f"  ||G_coef[3] - O_coef[3]|| = {np.linalg.norm(G_coef[3] - O_coef[3]):.5f}")
    # Solve matrix-SOS dual for deg_s = 3:
    #   Y_m(s) = s * (P00 + s(P01+P01^T) + s^2 P11) + (1-s) * (Q00 + s(Q01+Q01^T) + s^2 Q11)
    #     s^0: Q00
    #     s^1: P00 + (Q01 + Q01^T) - Q00
    #     s^2: (P01 + P01^T) + Q11 - (Q01 + Q01^T)
    #     s^3: P11 - Q11
    # Dual of (min t s.t. sum_m Y_m(s)^{T_m} = t G(s) - O(s), P_m >= 0, Q_m >= 0):
    #   variables: rho_0, rho_1, rho_2, rho_3 (four 16x16 sym matrices -> 4*136 = 544 vars!)
    #   max sum_{k=0}^3 Tr(O_k rho_k)
    #   s.t. sum_{k=0}^3 Tr(G_k rho_k) = 1
    #        for each m in (0, 3, 5, 6):
    #          H_P(rho)^{T_m} = [[rho_1, rho_2], [rho_2, rho_3]]^{T_m} >= 0   (32x32!)
    #          H_Q(rho)^{T_m} = [[rho_0 - rho_1, rho_1 - rho_2], [rho_1 - rho_2, rho_2 - rho_3]]^{T_m} >= 0  (32x32!)
    # WHOA!! That's the EXACT univariate Hankel moment relaxation on s in [0, 1]!!
    masks = (0, 3, 5, 6)
    n = 16; s2 = math.sqrt(2.0)
    p16 = {}; k16 = 0
    for j in range(n):
        for i in range(j + 1): p16[(i, j)] = k16; k16 += 1
    p32 = {}; k32 = 0
    for j in range(32):
        for i in range(j + 1): p32[(i, j)] = k32; k32 += 1
    nv = 4 * k16
    ri, rj, rv, bl, cones = [], [], [], [], []
    rc = 0
    # sum_k Tr(G_k rho_k) = 1
    for k in range(4):
        Gk = G_coef[k]
        for j in range(n):
            for i in range(j + 1):
                g = Gk[i, j] * (1.0 if i == j else 2.0)
                if abs(g) > 1e-15:
                    ri.append(rc); rj.append(k*k16 + p16[(i, j)]); rv.append(g)
    bl.append(np.array([1.0])); cones.append(clarabel.ZeroConeT(1)); rc += 1
    for m in masks:
        mp = np.zeros((n, n, 2), dtype=int)
        for r in range(n):
            for c in range(n):
                rb = [(r >> (3 - qq)) & 1 for qq in range(4)]
                cb = [(c >> (3 - qq)) & 1 for qq in range(4)]
                for qq in range(4):
                    if (m >> qq) & 1: rb[qq], cb[qq] = cb[qq], rb[qq]
                mp[r, c, 0] = sum(rb[qq] << (3 - qq) for qq in range(4))
                mp[r, c, 1] = sum(cb[qq] << (3 - qq) for qq in range(4))
        # H_P = [[rho_1, rho_2], [rho_2, rho_3]]^{T_m} >= 0
        for r in range(n):
            for c in range(n):
                r2, c2 = int(mp[r, c, 0]), int(mp[r, c, 1])
                vidx = p16[(min(r2, c2), max(r2, c2))]
                if r <= c:
                    w = -(1.0 if r == c else s2)
                    ri.append(rc + p32[(r, c)]); rj.append(1*k16 + vidx); rv.append(w)
                    ri.append(rc + p32[(16+r, 16+c)]); rj.append(3*k16 + vidx); rv.append(w)
                ri.append(rc + p32[(r, 16+c)]); rj.append(2*k16 + vidx); rv.append(-s2)
        bl.append(np.zeros(k32)); cones.append(clarabel.PSDTriangleConeT(32)); rc += k32
        # H_Q = [[rho_0 - rho_1, rho_1 - rho_2], [rho_1 - rho_2, rho_2 - rho_3]]^{T_m} >= 0
        for r in range(n):
            for c in range(n):
                r2, c2 = int(mp[r, c, 0]), int(mp[r, c, 1])
                vidx = p16[(min(r2, c2), max(r2, c2))]
                if r <= c:
                    w = -(1.0 if r == c else s2)
                    ri.append(rc + p32[(r, c)]); rj.append(0*k16 + vidx); rv.append(w)
                    ri.append(rc + p32[(r, c)]); rj.append(1*k16 + vidx); rv.append(-w)
                    ri.append(rc + p32[(16+r, 16+c)]); rj.append(2*k16 + vidx); rv.append(w)
                    ri.append(rc + p32[(16+r, 16+c)]); rj.append(3*k16 + vidx); rv.append(-w)
                ri.append(rc + p32[(r, 16+c)]); rj.append(1*k16 + vidx); rv.append(-s2)
                ri.append(rc + p32[(r, 16+c)]); rj.append(2*k16 + vidx); rv.append(s2)
        bl.append(np.zeros(k32)); cones.append(clarabel.PSDTriangleConeT(32)); rc += k32
    qv = np.zeros(nv)
    for k in range(4):
        Ok = O_coef[k]
        for j in range(n):
            for i in range(j + 1):
                qv[k*k16 + p16[(i, j)]] = -Ok[i, j] * (1.0 if i == j else 2.0)
    st = clarabel.DefaultSettings(); st.verbose = False
    st.tol_gap_abs = 1e-9; st.tol_gap_rel = 1e-9; st.tol_feas = 1e-9
    sol = clarabel.DefaultSolver(
        sp.csc_matrix((nv, nv)), qv, sp.csc_matrix((rv, (ri, rj)), shape=(rc, nv)),
        np.concatenate(bl), cones, st
    ).solve()
    print(f"  1D slice (p=q=1, ALL s in [0, 1] AT ONCE!) deg-3 Markov-Lukacs matrix-SOS (phi=0): val = {-float(sol.obj_val):.10f}  status={sol.status}")

    # Now test deg-4 and deg-5 too if > 1!
    for d_half in (2,):
        pass


def test_1d_poly_dual_deg(p_val, q_val, d=3, phase_free=False):
    """Exact Markov-Lukacs univariate matrix-SOS over ALL s in [0, 1] at fixed (p, q)!
    If d is odd (d = 2k+1): Y_m(s) = s B_k^T P B_k + (1-s) B_k^T Q B_k, dim = 16*(k+1).
    If d is even (d = 2k): Y_m(s) = B_k^T P B_k + s(1-s) B_{k-1}^T Q B_{k-1}.
    Moment variables: rho_0, ..., rho_d (16x16 sym).
    """
    ss = np.array([0.0, 1.0, 2.0, 3.0])
    Vinv = np.linalg.inv(np.vander(ss, increasing=True))
    G_s = [poly_pieces_s(s, p_val, q_val)[0] for s in ss]
    Od_s = [poly_pieces_s(s, p_val, q_val)[1] for s in ss]
    Cs_s = [poly_pieces_s(s, p_val, q_val)[2] for s in ss]
    G_c = [sum(Vinv[k, j]*G_s[j] for j in range(4)) for k in range(4)]
    Od_c = [sum(Vinv[k, j]*Od_s[j] for j in range(4)) for k in range(4)]
    C_c = [[sum(Vinv[k, j]*Cs_s[j][r] for j in range(4)) for k in range(4)] for r in range(3)]
    n = 16; s2 = math.sqrt(2.0)
    p16 = {}; k16 = 0
    for j in range(n):
        for i in range(j + 1): p16[(i, j)] = k16; k16 += 1
    def tri_map(N):
        mp = {}; kk = 0
        for j in range(N):
            for i in range(j + 1): mp[(i, j)] = kk; kk += 1
        return mp, kk
    masks = (0, 3, 5, 6)
    mps = {}
    for m in masks:
        mp = np.zeros((n, n, 2), dtype=int)
        for r in range(n):
            for c in range(n):
                rb = [(r >> (3 - qq)) & 1 for qq in range(4)]
                cb = [(c >> (3 - qq)) & 1 for qq in range(4)]
                for qq in range(4):
                    if (m >> qq) & 1: rb[qq], cb[qq] = cb[qq], rb[qq]
                mp[r, c, 0] = sum(rb[qq] << (3 - qq) for qq in range(4))
                mp[r, c, 1] = sum(cb[qq] << (3 - qq) for qq in range(4))
        mps[m] = mp

    if not phase_free:
        nv = (d + 1) * k16
        ri, rj, rv, bl, cones = [], [], [], [], []
        rc = 0
        for k in range(min(4, d + 1)):
            Gk = G_c[k]
            for j in range(n):
                for i in range(j + 1):
                    g = Gk[i, j] * (1.0 if i == j else 2.0)
                    if abs(g) > 1e-15:
                        ri.append(rc); rj.append(k*k16 + p16[(i, j)]); rv.append(g)
        bl.append(np.array([1.0])); cones.append(clarabel.ZeroConeT(1)); rc += 1
        def add_hankel(m, sz, terms_fn):
            nonlocal rc
            N = n * sz; pN, kN = tri_map(N)
            mp = mps[m]
            for a in range(sz):
                for b in range(a, sz):
                    tlist = terms_fn(a, b)  # list of (coef, k_idx)
                    for r in range(n):
                        c0 = r if a == b else 0
                        for c in range(c0, n):
                            r2, c2 = int(mp[r, c, 0]), int(mp[r, c, 1])
                            vi = p16[(min(r2, c2), max(r2, c2))]
                            rr, cc = a*n + r, b*n + c
                            w = -(1.0 if rr == cc else s2)
                            for coef, ki in tlist:
                                ri.append(rc + pN[(rr, cc)]); rj.append(ki*k16 + vi); rv.append(w * coef)
            bl.append(np.zeros(kN)); cones.append(clarabel.PSDTriangleConeT(N)); rc += kN
        for m in masks:
            if d % 2 == 1:
                kk = (d - 1) // 2 + 1
                add_hankel(m, kk, lambda a, b: [(1.0, a + b + 1)])
                add_hankel(m, kk, lambda a, b: [(1.0, a + b), (-1.0, a + b + 1)])
            else:
                kk = d // 2 + 1
                add_hankel(m, kk, lambda a, b: [(1.0, a + b)])
                add_hankel(m, kk - 1, lambda a, b: [(1.0, a + b + 1), (-1.0, a + b + 2)])
        qv = np.zeros(nv)
        for k in range(min(4, d + 1)):
            Ok = Od_c[k] + 0.5 * sum(C_c[r][k] + C_c[r][k].T for r in range(3))
            for j in range(n):
                for i in range(j + 1):
                    qv[k*k16 + p16[(i, j)]] = -Ok[i, j] * (1.0 if i == j else 2.0)
        st = clarabel.DefaultSettings(); st.verbose = False
        st.tol_gap_abs = 1e-9; st.tol_gap_rel = 1e-9; st.tol_feas = 1e-9
        sol = clarabel.DefaultSolver(
            sp.csc_matrix((nv, nv)), qv, sp.csc_matrix((rv, (ri, rj)), shape=(rc, nv)),
            np.concatenate(bl), cones, st
        ).solve()
        print(f"  (p={p_val},q={q_val}) real16 deg={d} ALL s in [0,1]: val = {-float(sol.obj_val):.10f}")
    else:
        # Phase-free 1D Markov-Lukacs for d=3!
        assert d == 3
        qms = [(0,3,5), (0,3,6), (0,5,6)]
        # vars: rho_0..rho_3 (4*136), S_{r,0..3} (3*4*256)
        nv = 4*k16 + 3*4*256
        def pS(r, k, i, j): return 4*k16 + (r*4 + k)*256 + i*16 + j
        N = 64; pN, kN = tri_map(N)
        ri, rj, rv, bl, cones = [], [], [], [], []
        rc = 0
        for k in range(4):
            Gk = G_c[k]
            for j in range(n):
                for i in range(j + 1):
                    g = Gk[i, j] * (1.0 if i == j else 2.0)
                    if abs(g) > 1e-15:
                        ri.append(rc); rj.append(k*k16 + p16[(i, j)]); rv.append(g)
        bl.append(np.array([1.0])); cones.append(clarabel.ZeroConeT(1)); rc += 1
        # For each r, m in qms[r], two 64x64 Hankel blocks (s and 1-s):
        # block (2*a + u, 2*b + v) with a,b in {0,1} (s-deg), u,v in {0,1} (phase block [[rho, S], [S^T, rho]])
        for r_idx in range(3):
            for m in qms[r_idx]:
                mp = mps[m]
                for terms_fn in (lambda a, b: [(1.0, a+b+1)], lambda a, b: [(1.0, a+b), (-1.0, a+b+1)]):
                    for a in range(2):
                        for b in range(a, 2):
                            tlist = terms_fn(a, b)
                            for rr in range(n):
                                for cc in range(n):
                                    r2, c2 = int(mp[rr, cc, 0]), int(mp[rr, cc, 1])
                                    vi = p16[(min(r2, c2), max(r2, c2))]
                                    # (u=0,v=0) and (u=1,v=1): rho
                                    if a < b or rr <= cc:
                                        w0 = -(1.0 if (a==b and rr==cc) else s2)
                                        for u in (0, 1):
                                            R = (2*a + u)*16 + rr; C = (2*b + u)*16 + cc
                                            for coef, ki in tlist:
                                                ri.append(rc + pN[(R, C)]); rj.append(ki*k16 + vi); rv.append(w0*coef)
                                    # (u=0, v=1): S_{r, k}^{T_m}[rr, cc] = S_{r, k}[r2, c2]
                                    R01 = (2*a + 0)*16 + rr; C01 = (2*b + 1)*16 + cc
                                    for coef, ki in tlist:
                                        ri.append(rc + pN[(R01, C01)]); rj.append(pS(r_idx, ki, r2, c2)); rv.append(-s2*coef)
                                    # if a < b: also (u=1, v=0): (S_{r, k}^{T_m})^T[rr, cc] = S_{r, k}^{T_m}[cc, rr]
                                    if a < b:
                                        r3, c3 = int(mp[cc, rr, 0]), int(mp[cc, rr, 1])
                                        R10 = (2*a + 1)*16 + rr; C10 = (2*b + 0)*16 + cc
                                        for coef, ki in tlist:
                                            ri.append(rc + pN[(R10, C10)]); rj.append(pS(r_idx, ki, r3, c3)); rv.append(-s2*coef)
                    bl.append(np.zeros(kN)); cones.append(clarabel.PSDTriangleConeT(N)); rc += kN
        qv = np.zeros(nv)
        for k in range(4):
            Ok = Od_c[k]
            for j in range(n):
                for i in range(j + 1):
                    qv[k*k16 + p16[(i, j)]] = -Ok[i, j] * (1.0 if i == j else 2.0)
            for r_idx in range(3):
                Ck = C_c[r_idx][k]
                for i in range(n):
                    for j in range(n):
                        qv[pS(r_idx, k, i, j)] = -Ck[i, j]
        st = clarabel.DefaultSettings(); st.verbose = False
        st.tol_gap_abs = 1e-7; st.tol_gap_rel = 1e-7; st.tol_feas = 1e-7
        sol = clarabel.DefaultSolver(
            sp.csc_matrix((nv, nv)), qv, sp.csc_matrix((rv, (ri, rj)), shape=(rc, nv)),
            np.concatenate(bl), cones, st
        ).solve()
        print(f"  (p={p_val},q={q_val}) PHASE-FREE deg=3 ALL s in [0,1] & ALL phi in T^3: val = {-float(sol.obj_val):.10f}")


def main():
    t0 = time.time()
    print("=== 1. Verify exact polynomial basis in s = t^2 (deg <= 3!) ===")
    test_poly_identity()
    print("\n=== 2. EXACT Markov-Lukacs matrix-SOS over ALL s in [0, 1] AT ONCE! ===")
    for (pv, qv) in [(1.0, 1.0), (1.0, 0.0), (0.0, 0.0), (0.6, 0.3), (0.2, 0.1)]:
        for d in (3, 4):
            test_1d_poly_dual_deg(pv, qv, d=d, phase_free=False)
    print("\n=== 3. PHASE-FREE deg-3 Markov-Lukacs over ALL s in [0, 1] AND ALL phi in T^3 AT ONCE!! ===")
    for (pv, qv) in [(1.0, 1.0), (0.6, 0.3)]:
        test_1d_poly_dual_deg(pv, qv, d=3, phase_free=True)
    print(f"\nDone in {time.time() - t0:.2f}s")


if __name__ == "__main__":
    main()
