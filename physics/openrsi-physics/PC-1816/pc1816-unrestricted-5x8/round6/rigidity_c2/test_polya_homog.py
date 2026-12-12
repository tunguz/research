"""THE PROJECTIVE-FRAME HOMOGENEOUS DEGREE-4 MIRACLE!!
With w_k = 1 / v_k^2 >= 0 (k = 0, 1, 2, 3), EVERY matrix M_{ij} = F_i^T F_j is LINEAR in w!
So Gten(w), Od(w), C_r(w) are HOMOGENEOUS DEGREE-4 POLYNOMIALS in (w_0, w_1, w_2, w_3) >= 0!
Only 4 S_4-orbits of monomials: (3,1,0,0), (2,2,0,0), (2,1,1,0), (1,1,1,1) (31 total monomials)!
All 3 equality product states |psi_a>, |psi_b>, |psi_c> are CONSTANT integer vectors!

Test RIGHT NOW:
1. Exact monomial identity on random positive w (matching f_C2 on complex states!)
2. For each of the 4 monomial orbits (and Bernstein deg 4, 5, 6 on the simplex Delta_3!),
   check BOTH real16 AND PHASE-FREE 32x32 PPT values!
"""
import math
import time
import numpy as np
import scipy.sparse as sp
import clarabel

from explore_c2_dual import pt_mask
from test_bernstein_s import solve_real16_matrices, solve_pf_matrices


def build_homog_w_polys():
    """Return exact integer dicts {(a,b,c,d): 16x16 int64} for Gten, Od, [C1, C2, C3], a+b+c+d=4."""
    def e(k):
        t = [0, 0, 0, 0]; t[k] = 1; return tuple(t)
    def mk(items):
        return {k: np.array(m, dtype=np.int64) for k, m in items}
    Ms = {}
    Ms[(0,0)] = mk([(e(1), [[1,1],[1,1]]), (e(2), [[1,0],[0,0]]), (e(3), [[0,0],[0,1]])])
    Ms[(1,1)] = mk([(e(0), [[1,1],[1,1]]), (e(2), [[1,0],[0,0]]), (e(3), [[0,0],[0,1]])])
    Ms[(2,2)] = mk([(e(0), [[1,0],[0,0]]), (e(1), [[1,-1],[-1,1]]), (e(3), [[0,0],[0,1]])])
    Ms[(3,3)] = mk([(e(0), [[1,0],[0,0]]), (e(1), [[1,-1],[-1,1]]), (e(2), [[0,0],[0,1]])])
    Ms[(0,1)] = mk([(e(2), [[1,0],[0,0]]), (e(3), [[0,0],[0,1]])])
    Ms[(0,2)] = mk([(e(1), [[-1,1],[-1,1]]), (e(3), [[0,0],[0,1]])])
    Ms[(0,3)] = mk([(e(1), [[-1,1],[-1,1]]), (e(2), [[0,1],[0,0]])])
    Ms[(1,2)] = mk([(e(0), [[1,0],[1,0]]), (e(3), [[0,0],[0,1]])])
    Ms[(1,3)] = mk([(e(0), [[1,0],[1,0]]), (e(2), [[0,1],[0,0]])])
    Ms[(2,3)] = mk([(e(0), [[1,0],[0,0]]), (e(1), [[1,-1],[-1,1]])])
    for i in range(4):
        for j in range(i):
            Ms[(i,j)] = {k: m.T.copy() for k, m in Ms[(j,i)].items()}

    # Verify Ms[(i,j)] == F_i^T F_j on random x > 0!
    rng = np.random.default_rng(99)
    x = rng.uniform(0.3, 2.0, size=4)
    w = x * x
    Fs = [
        np.array([[0, 0], [-x[1], -x[1]], [x[2], 0], [0, x[3]]]),
        np.array([[-x[0], -x[0]], [0, 0], [x[2], 0], [0, x[3]]]),
        np.array([[-x[0], 0], [x[1], -x[1]], [0, 0], [0, x[3]]]),
        np.array([[-x[0], 0], [x[1], -x[1]], [0, x[2]], [0, 0]]),
    ]
    v = 1.0 / x
    for i in range(4):
        assert np.linalg.norm(Fs[i][i, :]) == 0
        assert np.linalg.norm(v @ Fs[i]) < 1e-14
        for j in range(4):
            ev = sum(w[k.index(1)] * m for k, m in Ms[(i,j)].items())
            assert np.linalg.norm(ev - Fs[i].T @ Fs[j]) < 1e-13, (i, j)

    def addk(k1, k2): return (k1[0]+k2[0], k1[1]+k2[1], k1[2]+k2[2], k1[3]+k2[3])
    def kron_d(d1, d2):
        o = {}
        for k1, m1 in d1.items():
            for k2, m2 in d2.items():
                k = addk(k1, k2); km = np.kron(m1, m2)
                o[k] = o[k] + km if k in o else km
        return {k: m for k, m in o.items() if np.any(m)}

    Gten = kron_d(kron_d(Ms[(0,0)], Ms[(1,1)]), kron_d(Ms[(2,2)], Ms[(3,3)]))

    def pair_d(i, j):
        d = Ms[(i,j)]; o = {}
        for k1, m1 in d.items():
            for k2, m2 in d.items():
                k = addk(k1, k2); t = np.einsum("ab,cd->adcb", m1, m2)
                o[k] = o[k] + t if k in o else t
        return {k: m for k, m in o.items() if np.any(m)}

    def place_pair(i, j, kk, l):
        d1 = pair_d(i, j); d2 = pair_d(kk, l)
        order = [i, kk, j, l, 4+i, 4+kk, 4+j, 4+l]
        inv = [0]*8
        for pos, ax in enumerate(order): inv[ax] = pos
        o = {}
        for k1, m1 in d1.items():
            for k2, m2 in d2.items():
                k = addk(k1, k2)
                t = np.einsum("abcd,efgh->aebfcgdh", m1, m2).transpose(inv).reshape(16, 16)
                o[k] = o[k] + t if k in o else t
        return {k: m for k, m in o.items() if np.any(m)}

    def add_ds(ds):
        o = {}
        for d in ds:
            for k, m in d.items():
                o[k] = o[k] + m if k in o else m.copy()
        return {k: m for k, m in o.items() if np.any(m)}

    Od = add_ds([place_pair(0,1,2,3), place_pair(0,2,1,3), place_pair(0,3,1,2)])

    def cyc_d(i, j, kk, l):
        def mul2(da, db):
            o = {}
            for k1, m1 in da.items():
                for k2, m2 in db.items():
                    k = addk(k1, k2); t = np.multiply.outer(m1, m2)
                    o[k] = o[k] + t if k in o else t
            return {k: m for k, m in o.items() if np.any(m)}
        d12 = mul2(Ms[(i,j)], Ms[(j,kk)])
        d34 = mul2(Ms[(kk,l)], Ms[(l,i)])
        order = [i, 4+j, j, 4+kk, kk, 4+l, l, 4+i]
        inv = [0]*8
        for pos, ax in enumerate(order): inv[ax] = pos
        o = {}
        for k1, m1 in d12.items():
            for k2, m2 in d34.items():
                k = addk(k1, k2)
                t = np.multiply.outer(m1, m2).transpose(inv).reshape(16, 16)
                o[k] = o[k] + t if k in o else t
        return {k: m for k, m in o.items() if np.any(m)}

    Cs = [cyc_d(0,1,3,2), cyc_d(0,1,2,3), cyc_d(0,2,1,3)]

    # Verify against random complex product states!
    def ev4(d, w):
        return sum((w[0]**k[0])*(w[1]**k[1])*(w[2]**k[2])*(w[3]**k[3])*m for k, m in d.items())
    Gw = ev4(Gten, w); Ow = ev4(Od, w); Cws = [ev4(C, w) for C in Cs]
    for _ in range(20):
        zs = [rng.normal(size=2) + 1j*rng.normal(size=2) for _ in range(4)]
        aa = [Fs[k] @ zs[k] for k in range(4)]
        for k in range(4):
            nm = np.linalg.norm(aa[k]); zs[k] /= nm; aa[k] /= nm
        psi = np.kron(np.kron(zs[0], zs[1]), np.kron(zs[2], zs[3]))
        assert abs(np.vdot(psi, Gw @ psi) - 1.0) < 1e-13
        g = lambda i, j: np.vdot(aa[i], aa[j])
        a, b, c = abs(g(0,1)*g(2,3)), abs(g(0,2)*g(1,3)), abs(g(0,3)*g(1,2))
        val_ex = a*a + b*b + c*c + a*b + b*c + c*a
        val_op = np.vdot(psi, Ow @ psi).real + sum(abs(np.vdot(psi, Cws[r] @ psi)) for r in range(3))
        assert abs(val_ex - val_op) < 1e-12, (val_ex, val_op)
    # Also check ALL 3 constant equality vectors vanish on Gten - Od!
    def k4(a,b,c,d): return np.kron(np.kron(np.array(a), np.array(b)), np.kron(np.array(c), np.array(d)))
    psi_a = k4([1,-1], [1,-1], [1,0], [1,0])
    psi_b = k4([0,1], [1,0], [0,1], [1,1])
    psi_c = k4([1,0], [0,1], [1,1], [0,1])
    for nm, pv in [("psi_a", psi_a), ("psi_b", psi_b), ("psi_c", psi_c)]:
        for k in set(Gten) | set(Od):
            gk = Gten.get(k, np.zeros((16,16)))
            ok = Od.get(k, np.zeros((16,16)))
            assert int(pv @ (gk - ok) @ pv) == 0, (nm, k, pv @ (gk - ok) @ pv)
        for r in range(3):
            for k, ck in Cs[r].items():
                assert int(pv @ ck @ pv) == 0
    print("ALL 3 CONSTANT EQUALITY STATES ANNIHILATE EVERY SINGLE MONOMIAL OF (Gten - Od) AND C_r EXACTLY OVER Z!!")
    return Gten, Od, Cs


def elevate_deg(poly_d, deg_from, deg_to):
    """Multiply homogeneous poly_d by (w_0 + w_1 + w_2 + w_3)^{deg_to - deg_from}."""
    cur = {k: m.astype(float) for k, m in poly_d.items()}
    for _ in range(deg_to - deg_from):
        nxt = {}
        for (a,b,c,d), m in cur.items():
            for kk in ((a+1,b,c,d), (a,b+1,c,d), (a,b,c+1,d), (a,b,c,d+1)):
                nxt[kk] = nxt[kk] + m if kk in nxt else m.copy()
        cur = nxt
    return cur


def check_monomial_psd_real(Gk, Ok, masks=(0,3,5,6)):
    """Check if Gk - Ok = sum_m Y_m^{T_m}, Y_m >= 0! (Using dual: min s s.t. Gk - Ok + s I = sum_m Y_m^{T_m}!)"""
    M = Gk - Ok
    n = 16; s2 = math.sqrt(2.0)
    pR = {}; kr = 0
    for j in range(n):
        for i in range(j+1): pR[(i,j)] = kr; kr += 1
    ri, rj, rv, bl, cones = [], [], [], [], []
    rc = 0
    for i in range(n):
        ri.append(rc); rj.append(pR[(i,i)]); rv.append(1.0)
    bl.append(np.array([1.0])); cones.append(clarabel.ZeroConeT(1)); rc += 1
    for m in masks:
        for r in range(n):
            for c in range(r, n):
                rb = [(r >> (3-qq)) & 1 for qq in range(4)]
                cb = [(c >> (3-qq)) & 1 for qq in range(4)]
                for qq in range(4):
                    if (m >> qq) & 1: rb[qq], cb[qq] = cb[qq], rb[qq]
                r2 = sum(rb[qq] << (3-qq) for qq in range(4))
                c2 = sum(cb[qq] << (3-qq) for qq in range(4))
                ri.append(rc + pR[(r,c)]); rj.append(pR[(min(r2,c2), max(r2,c2))]); rv.append(-(1.0 if r==c else s2))
        bl.append(np.zeros(kr)); cones.append(clarabel.PSDTriangleConeT(n)); rc += kr
    qv = np.zeros(kr)
    # minimize Tr(M rho) s.t. Tr rho = 1, rho^{T_m} >= 0 -> if >= 0, M is PPT-dual!!
    for j in range(n):
        for i in range(j+1): qv[pR[(i,j)]] = M[i,j] * (1.0 if i==j else 2.0)
    st = clarabel.DefaultSettings(); st.verbose = False
    st.tol_gap_abs = 1e-10; st.tol_gap_rel = 1e-10; st.tol_feas = 1e-10
    sol = clarabel.DefaultSolver(
        sp.csc_matrix((kr,kr)), qv, sp.csc_matrix((rv,(ri,rj)), shape=(rc,kr)),
        np.concatenate(bl), cones, st
    ).solve()
    return float(sol.obj_val)


def check_monomial_psd_pf(Gk, Odk, Cks, qms=((0,3,5,6),)*3):
    """min Tr((Gk - Odk) rho) - sum_r Tr(Cks[r]^T S_r) s.t. Tr rho = 1, [[rho^{T_m}, S_r^{T_m}],[*, rho^{T_m}]] >= 0!
    If >= 0, then (Gk - Odk, -0.5 Cks[r]) is PHASE-FREE PPT-PSD (EXACT t = 1 FOR ALL phi in T^3)!!"""
    M = Gk - Odk
    n = 16; s2 = math.sqrt(2.0)
    pR = {}; kr = 0
    for j in range(n):
        for i in range(j+1): pR[(i,j)] = kr; kr += 1
    def pS(r_idx, i, j): return kr + r_idx*256 + i*16 + j
    nv = kr + 3*256
    p32 = {}; k32 = 0
    for j in range(32):
        for i in range(j+1): p32[(i,j)] = k32; k32 += 1
    all_m = {m for ms in qms for m in ms}
    mps = {}
    for m in all_m:
        mp = np.zeros((n, n, 2), dtype=int)
        for r in range(n):
            for c in range(n):
                rb = [(r >> (3-qq)) & 1 for qq in range(4)]
                cb = [(c >> (3-qq)) & 1 for qq in range(4)]
                for qq in range(4):
                    if (m >> qq) & 1: rb[qq], cb[qq] = cb[qq], rb[qq]
                mp[r, c, 0] = sum(rb[qq] << (3-qq) for qq in range(4))
                mp[r, c, 1] = sum(cb[qq] << (3-qq) for qq in range(4))
        mps[m] = mp
    ri, rj, rv, bl, cones = [], [], [], [], []
    rc = 0
    for i in range(n):
        ri.append(rc); rj.append(pR[(i,i)]); rv.append(1.0)
    bl.append(np.array([1.0])); cones.append(clarabel.ZeroConeT(1)); rc += 1
    for r_idx in range(3):
        for m in qms[r_idx]:
            mp = mps[m]
            for r in range(n):
                for c in range(n):
                    r2, c2 = int(mp[r,c,0]), int(mp[r,c,1])
                    if r <= c:
                        vr = pR[(min(r2,c2), max(r2,c2))]
                        w = -(1.0 if r==c else s2)
                        ri.append(rc + p32[(r,c)]); rj.append(vr); rv.append(w)
                        ri.append(rc + p32[(16+r,16+c)]); rj.append(vr); rv.append(w)
                    ri.append(rc + p32[(r,16+c)]); rj.append(pS(r_idx, r2, c2)); rv.append(-s2)
            bl.append(np.zeros(k32)); cones.append(clarabel.PSDTriangleConeT(32)); rc += k32
    qv = np.zeros(nv)
    for j in range(n):
        for i in range(j+1): qv[pR[(i,j)]] = M[i,j] * (1.0 if i==j else 2.0)
    for r_idx in range(3):
        Ck = Cks[r_idx]
        for i in range(n):
            for j in range(n): qv[pS(r_idx, i, j)] = -Ck[i,j]
    st = clarabel.DefaultSettings(); st.verbose = False
    st.tol_gap_abs = 1e-10; st.tol_gap_rel = 1e-10; st.tol_feas = 1e-10
    sol = clarabel.DefaultSolver(
        sp.csc_matrix((nv,nv)), qv, sp.csc_matrix((rv,(ri,rj)), shape=(rc,nv)),
        np.concatenate(bl), cones, st
    ).solve()
    return float(sol.obj_val)


def main():
    t0 = time.time()
    Gten, Od, Cs = build_homog_w_polys()
    print(f"Nonzero monomials: Gten={len(Gten)}, Od={len(Od)}, C1={len(Cs[0])}, C2={len(Cs[1])}, C3={len(Cs[2])}")
    z16 = np.zeros((16, 16))

    print("\n=== DEGREE 4 (Polya r=0): THE 4 S_4-ORBITS OF MONOMIALS!! ===")
    reps4 = [(3,1,0,0), (2,2,0,0), (2,1,1,0), (1,1,1,1)]
    for k in reps4:
        Gk = Gten.get(k, z16); Odk = Od.get(k, z16); Cks = [C.get(k, z16) for C in Cs]
        Ok_re = Odk + 0.5*sum(C + C.T for C in Cks)
        mn_re = check_monomial_psd_real(Gk, Ok_re)
        mn_re8 = check_monomial_psd_real(Gk, Ok_re, masks=(0,1,2,3,4,5,6,7))
        mn_pf = check_monomial_psd_pf(Gk, Odk, Cks, qms=((0,3,5,6),)*3)
        print(f"  monomial {k}: min_Tr real(0356)={mn_re:+.9f}  real(all8)={mn_re8:+.9f}  PHASE-FREE(0356)={mn_pf:+.9f}")

    # Test Polya elevation (multiply by (w0+w1+w2+w3)^r) for r = 1, 2, 3, 4!!
    for deg in (5, 6, 7, 8):
        Ge = elevate_deg(Gten, 4, deg)
        Oe = elevate_deg(Od, 4, deg)
        Ce = [elevate_deg(C, 4, deg) for C in Cs]
        # Only need sorted representatives (a >= b >= c >= d, a+b+c+d = deg)!
        reps = sorted({tuple(sorted(k, reverse=True)) for k in Ge})
        worst_re = 1e9; wrep = None
        for k in reps:
            Gk = Ge.get(k, z16); Odk = Oe.get(k, z16); Cks = [C.get(k, z16) for C in Ce]
            Ok_re = Odk + 0.5*sum(C + C.T for C in Cks)
            mn = check_monomial_psd_real(Gk, Ok_re)
            if mn < worst_re: worst_re = mn; wrep = k
        print(f"  POLYA deg={deg} ({len(reps)} sorted orbits): worst min_Tr real(0356) = {worst_re:+.9f} at {wrep}")
        if worst_re >= -1e-7:
            print(f"    *** OMG!! ALL {len(reps)} ORBITS >= 0 AT DEG {deg}!! TESTING PHASE-FREE!! ***")
            worst_pf = 1e9
            for k in reps:
                Gk = Ge.get(k, z16); Odk = Oe.get(k, z16); Cks = [C.get(k, z16) for C in Ce]
                mn = check_monomial_psd_pf(Gk, Odk, Cks, qms=((0,3,5,6),)*3)
                print(f"      orbit {k}: PHASE-FREE min_Tr = {mn:+.9f}")
                worst_pf = min(worst_pf, mn)
            print(f"    *** PHASE-FREE WORST AT DEG {deg} = {worst_pf:+.9f} ***")
            if worst_pf >= -1e-7:
                break

    print(f"\nDone in {time.time() - t0:.2f}s")


if __name__ == "__main__":
    main()
