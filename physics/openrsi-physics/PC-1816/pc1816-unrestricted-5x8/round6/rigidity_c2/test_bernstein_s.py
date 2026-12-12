"""Test whether the POWER-BASIS coefficients (s^0, s^1, s^2, s^3) AND BERNSTEIN coefficients
of (Gten(s,p,q) - Od(s,p,q), -C_r(s,p,q)/2) are SEPARATELY phase-free PPT-PSD!!
AND test in ALL 3 variables (s, p, q) (and Bernstein in (s, p, q) on the prism)!
"""
import math
import time
import numpy as np
import scipy.sparse as sp
import clarabel

from explore_c2_dual import pt_mask
from test_poly_dual import poly_pieces_s


def solve_pf_matrices(Gmat, Od, Cs, qms=((0,3,5),(0,3,6),(0,5,6)), tol=1e-9, return_duals=False):
    """Solve min t s.t. sum_{r,m} (P_{m,r}+R_{m,r})^{T_m} = t Gmat - Od,
                       sum_m Q_{m,r}^{T_m} = -0.5 C_r,  W_{m,r} >= 0."""
    n = 16; s2 = math.sqrt(2.0)
    pR = {}; kr = 0
    for j in range(n):
        for i in range(j + 1): pR[(i, j)] = kr; kr += 1
    def pS(r_idx, i, j): return kr + r_idx * 256 + i * 16 + j
    nv = kr + 3 * 256
    p32 = {}; k32 = 0
    for j in range(32):
        for i in range(j + 1): p32[(i, j)] = k32; k32 += 1
    all_m = {m for ms in qms for m in ms}
    mps = {}
    for m in all_m:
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
    ri, rj, rv, bl, cones = [], [], [], [], []
    rc = 0
    for j in range(n):
        for i in range(j + 1):
            g = Gmat[i, j] * (1.0 if i == j else 2.0)
            if abs(g) > 1e-15:
                ri.append(rc); rj.append(pR[(i, j)]); rv.append(g)
    bl.append(np.array([1.0])); cones.append(clarabel.ZeroConeT(1)); rc += 1
    for r_idx in range(3):
        for m in qms[r_idx]:
            mp = mps[m]
            for r in range(n):
                for c in range(n):
                    r2, c2 = int(mp[r, c, 0]), int(mp[r, c, 1])
                    if r <= c:
                        vr = pR[(min(r2,c2), max(r2,c2))]
                        w = -(1.0 if r==c else s2)
                        ri.append(rc + p32[(r, c)]); rj.append(vr); rv.append(w)
                        ri.append(rc + p32[(16+r, 16+c)]); rj.append(vr); rv.append(w)
                    ri.append(rc + p32[(r, 16+c)]); rj.append(pS(r_idx, r2, c2)); rv.append(-s2)
            bl.append(np.zeros(k32)); cones.append(clarabel.PSDTriangleConeT(32)); rc += k32
    qv = np.zeros(nv)
    for j in range(n):
        for i in range(j + 1): qv[pR[(i, j)]] = -Od[i, j] * (1.0 if i == j else 2.0)
    for r_idx, C in enumerate(Cs):
        for i in range(n):
            for j in range(n): qv[pS(r_idx, i, j)] = -C[i, j]
    st = clarabel.DefaultSettings(); st.verbose = False
    st.tol_gap_abs = tol; st.tol_gap_rel = tol; st.tol_feas = tol
    sol = clarabel.DefaultSolver(
        sp.csc_matrix((nv, nv)), qv, sp.csc_matrix((rv, (ri, rj)), shape=(rc, nv)),
        np.concatenate(bl), cones, st
    ).solve()
    return -float(sol.obj_val), str(sol.status)


def solve_real16_matrices(Gmat, Omat, masks=(0,3,5,6), tol=1e-9):
    n = 16; s2 = math.sqrt(2.0)
    pR = {}; kr = 0
    for j in range(n):
        for i in range(j + 1): pR[(i, j)] = kr; kr += 1
    ri, rj, rv, bl, cones = [], [], [], [], []
    rc = 0
    for j in range(n):
        for i in range(j + 1):
            g = Gmat[i, j] * (1.0 if i == j else 2.0)
            if abs(g) > 1e-15:
                ri.append(rc); rj.append(pR[(i, j)]); rv.append(g)
    bl.append(np.array([1.0])); cones.append(clarabel.ZeroConeT(1)); rc += 1
    for m in masks:
        for r in range(n):
            for c in range(r, n):
                rb = [(r >> (3 - qq)) & 1 for qq in range(4)]
                cb = [(c >> (3 - qq)) & 1 for qq in range(4)]
                for qq in range(4):
                    if (m >> qq) & 1: rb[qq], cb[qq] = cb[qq], rb[qq]
                r2 = sum(rb[qq] << (3 - qq) for qq in range(4))
                c2 = sum(cb[qq] << (3 - qq) for qq in range(4))
                ri.append(rc + pR[(r, c)]); rj.append(pR[(min(r2,c2), max(r2,c2))]); rv.append(-(1.0 if r==c else s2))
        bl.append(np.zeros(kr)); cones.append(clarabel.PSDTriangleConeT(n)); rc += kr
    qv = np.zeros(kr)
    for j in range(n):
        for i in range(j + 1): qv[pR[(i, j)]] = -Omat[i, j] * (1.0 if i == j else 2.0)
    st = clarabel.DefaultSettings(); st.verbose = False
    st.tol_gap_abs = tol; st.tol_gap_rel = tol; st.tol_feas = tol
    sol = clarabel.DefaultSolver(
        sp.csc_matrix((kr, kr)), qv, sp.csc_matrix((rv, (ri, rj)), shape=(rc, kr)),
        np.concatenate(bl), cones, st
    ).solve()
    return -float(sol.obj_val), str(sol.status)


def s_coeffs(p, q):
    ss = np.array([0.0, 1.0, 2.0, 3.0])
    Vinv = np.linalg.inv(np.vander(ss, increasing=True))
    Gs, Ods, Css = [], [], []
    for s in ss:
        G, Od, Cs = poly_pieces_s(s, p, q)
        Gs.append(G); Ods.append(Od); Css.append(Cs)
    Gc = [sum(Vinv[k, j]*Gs[j] for j in range(4)) for k in range(4)]
    Oc = [sum(Vinv[k, j]*Ods[j] for j in range(4)) for k in range(4)]
    Cc = [[sum(Vinv[k, j]*Css[j][r] for j in range(4)) for r in range(3)] for k in range(4)]
    return Gc, Oc, Cc


def main():
    t0 = time.time()
    print("=== 1. POWER-BASIS s^0, s^1, s^2, s^3 (implies ALL s in [0, +infty)!!) ===")
    for (p, q) in [(1,1), (0.6,0.3), (1,0), (0.2,0.1), (0,0)]:
        Gc, Oc, Cc = s_coeffs(p, q)
        vals_r = []
        for k in range(4):
            Ok = Oc[k] + 0.5*sum(C + C.T for C in Cc[k])
            v, st = solve_real16_matrices(Gc[k], Ok)
            vals_r.append(round(v, 7))
        print(f"  (p={p},q={q}) real16 s^0..s^3: {vals_r}")

    print("\n=== 2. BERNSTEIN deg-3 on s in [0, 1] (real16 first, then PHASE-FREE!) ===")
    # Convert power basis c_0 + c_1 s + c_2 s^2 + c_3 s^3 to Bernstein b_k:
    #   b_0 = c_0
    #   b_1 = c_0 + c_1/3
    #   b_2 = c_0 + 2 c_1/3 + c_2/3
    #   b_3 = c_0 + c_1 + c_2 + c_3
    def to_bern3(cs):
        return [cs[0], cs[0] + cs[1]/3, cs[0] + 2*cs[1]/3 + cs[2]/3, cs[0] + cs[1] + cs[2] + cs[3]]
    def to_bern_deg(cs, D):
        # Elevate power poly of deg<=3 to Bernstein of deg D: b_k = sum_{j=0}^{min(k,3)} C(k,j)/C(D,j) * c_j
        out = []
        for k in range(D + 1):
            acc = np.zeros_like(cs[0])
            for j in range(min(k, len(cs)-1) + 1):
                acc = acc + (math.comb(k, j) / math.comb(D, j)) * cs[j]
            out.append(acc)
        return out

    for (p, q) in [(1,1), (0.6,0.3), (1,0), (0.2,0.1), (0,0)]:
        Gc, Oc, Cc = s_coeffs(p, q)
        Gb = to_bern3(Gc); Ob = to_bern3(Oc)
        Cb = [[to_bern3([Cc[k][r] for k in range(4)])[b] for r in range(3)] for b in range(4)]
        vr = [round(solve_real16_matrices(Gb[b], Ob[b] + 0.5*sum(C+C.T for C in Cb[b]))[0], 7) for b in range(4)]
        print(f"  (p={p},q={q}) Bern-3 real16 b_0..b_3: {vr}")

    print("\n=== 3. POWER-BASIS s^0, s^1, s^2, s^3 PHASE-FREE (ALL phi in T^3!) ===")
    for (p, q) in [(1,1), (0.6,0.3), (1,0), (0.2,0.1), (0,0)]:
        Gc, Oc, Cc = s_coeffs(p, q)
        vpf = [round(solve_pf_matrices(Gc[k], Oc[k], Cc[k], qms=((0,3,5,6),)*3)[0], 7) for k in range(3)]
        print(f"  (p={p},q={q}) PHASE-FREE s^0..s^2: {vpf}  (s^3 has O=C=0, min_eig(G3)={np.linalg.eigvalsh(Gc[3])[0]:.2e})")

    print("\n=== 4. BERNSTEIN deg-3 PHASE-FREE (ALL s in [0,1] AND ALL phi in T^3!) ===")
    for (p, q) in [(1,1), (0.6,0.3), (1,0), (0.2,0.1)]:
        Gc, Oc, Cc = s_coeffs(p, q)
        Gb = to_bern3(Gc); Ob = to_bern3(Oc)
        Cb = [[to_bern3([Cc[k][r] for k in range(4)])[b] for r in range(3)] for b in range(4)]
        vpf = [round(solve_pf_matrices(Gb[b], Ob[b], Cb[b], qms=((0,3,5),(0,3,6),(0,5,6)))[0], 7) for b in range(4)]
        print(f"  (p={p},q={q}) Bern-3 PHASE-FREE b_0..b_3: {vpf}")

    print(f"\nDone in {time.time() - t0:.2f}s")


if __name__ == "__main__":
    main()
