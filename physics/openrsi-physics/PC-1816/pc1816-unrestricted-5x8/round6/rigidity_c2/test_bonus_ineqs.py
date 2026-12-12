"""1. Fix H3 typo in u_3=0 BFGS check (H3 = 4*(x0*x1+x1*x2+x2*x0), assert G>=0 & diag(G)==1!).
2. Test whether 2*sp2 + sr2 <= 4 and 6*sp2 + sr2 + 2*t3_re <= 8 (and 3*sp2 + 2*sr2 <= 15/2,
   4*sp2 + 2*sab + 2*sr2 <= ...) truly hold across ALL C^3 (1,1,1,1), (2,1,1,1), AND C^4!
3. If 2*sp2 + sr2 <= 4 holds, solve its EXACT S_4 homogeneous degree-4/5 16x16 REAL matrix-SOS (ZERO complex phases!!)!
4. Also check exact universal (lam1, lam3, Tr(G^2)) bounds combining Theorem C2 with any valid bonus inequality,
   plus test real 4-basis 4th moment (11/9) & Thm S2 (lam3 < 0.261204) intersections!
"""
import json, math, time
import numpy as np
from scipy.optimize import minimize

from test_stretch_and_search import invs_from_S, states_r1111, states_r2111, assert_orth
from explore_c2_dual import pt_mask
from test_polya_homog import build_homog_w_polys, elevate_deg
from solve_s4_pf_all8 import build_s4_rep_all8, perm_mon
from facial_reduce_deg4 import int_range_basis
from solve_tiny_pf_20x20 import check_dual_direct_real


def states_u3_zero_fixed(raw):
    x = np.exp(np.clip(raw[:3], -6, 6))
    beta = np.array([x[1]+x[2], x[0]+x[2], x[0]+x[1]])
    al = np.exp(np.clip(raw[3:6], -6, 6)) * (np.tanh(raw[6:9])**2)
    u2 = np.array([beta[0]+al[1]+al[2], beta[1]+al[0]+al[2], beta[2]+al[0]+al[1]])
    u = np.sqrt(u2)
    ds = np.exp(np.clip(raw[9:12], -6, 6)); ds /= ds.sum()
    # EXACT Heron discriminant for squared triangle Laplacian diagonals beta_0=x1+x2, beta_1=x0+x2, beta_2=x0+x1:
    # 2(b0*b1+b1*b2+b2*b0) - (b0^2+b1^2+b2^2) == 4*(x0*x1 + x1*x2 + x2*x0)!
    H3 = 4.0 * (x[0]*x[1] + x[1]*x[2] + x[2]*x[0])
    b3 = 0.5 * math.sqrt(H3) * math.tanh(raw[12])
    zs = [math.sqrt(al[k]*ds[k]) * math.tanh(raw[13+k]) * np.exp(1j*raw[16+k]) for k in range(3)]
    W = np.zeros((4, 4), complex)
    W[0,0]=beta[0]; W[1,1]=beta[1]; W[2,2]=beta[2]
    W[0,1]=0.5*(beta[2]-beta[0]-beta[1])+1j*b3; W[1,0]=W[0,1].conj()
    W[1,2]=0.5*(beta[0]-beta[1]-beta[2])+1j*b3; W[2,1]=W[1,2].conj()
    W[2,0]=0.5*(beta[1]-beta[2]-beta[0])+1j*b3; W[0,2]=W[2,0].conj()
    W[1,1]+=al[0]; W[2,2]+=al[0]; W[1,2]-=al[0]; W[2,1]-=al[0]
    W[1,3]+=zs[0]; W[2,3]-=zs[0]; W[3,1]+=zs[0].conj(); W[3,2]-=zs[0].conj(); W[3,3]+=ds[0]
    W[0,0]+=al[1]; W[2,2]+=al[1]; W[0,2]-=al[1]; W[2,0]-=al[1]
    W[0,3]+=zs[1]; W[2,3]-=zs[1]; W[3,0]+=zs[1].conj(); W[3,2]-=zs[1].conj(); W[3,3]+=ds[1]
    W[0,0]+=al[2]; W[1,1]+=al[2]; W[0,1]-=al[2]; W[1,0]-=al[2]
    W[0,3]+=zs[2]; W[1,3]-=zs[2]; W[3,0]+=zs[2].conj(); W[3,1]-=zs[2].conj(); W[3,3]+=ds[2]
    Dinv = np.diag([1.0/u[0], 1.0/u[1], 1.0/u[2], 1.0])
    G = Dinv @ W @ Dinv
    R = np.abs(G)
    a, b, c = R[0,1]*R[2,3], R[0,2]*R[1,3], R[0,3]*R[1,2]
    return G, float(a*a+b*b+c*c+a*b+b*c+c*a - 1.0)


def build_sr2_and_t3_homog():
    """Exact homogeneous deg-4 integer dicts for sr2 = sum_{i<j} r_{ij}^2 and t3_re = sum_{i<j<k} Re(t_{ijk})."""
    def e(k): t=[0,0,0,0]; t[k]=1; return tuple(t)
    def mk(items): return {k: np.array(m, dtype=np.int64) for k, m in items}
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
        for j in range(i): Ms[(i,j)] = {k: m.T.copy() for k, m in Ms[(j,i)].items()}
    def addk(a, b): return (a[0]+b[0], a[1]+b[1], a[2]+b[2], a[3]+b[3])
    def add_ds(ds):
        o = {}
        for d in ds:
            for k, m in d.items(): o[k] = o[k]+m if k in o else m.copy()
        return {k: m for k, m in o.items() if np.any(m)}

    def r2_term(i, j):
        rem = [q for q in range(4) if q != i and q != j]
        k, l = rem[0], rem[1]
        # K_ij[p_i, p_j, q_i, q_j] * G_k[p_k, q_k] * G_l[p_l, q_l]
        dij = {}
        for k1, m1 in Ms[(i,j)].items():
            for k2, m2 in Ms[(i,j)].items():
                kk = addk(k1, k2); t = np.einsum("ab,cd->adcb", m1, m2)
                dij[kk] = dij[kk]+t if kk in dij else t
        dkl = {}
        for k1, m1 in Ms[(k,k)].items():
            for k2, m2 in Ms[(l,l)].items():
                kk = addk(k1, k2); t = np.multiply.outer(m1, m2)  # p_k, q_k, p_l, q_l
                dkl[kk] = dkl[kk]+t if kk in dkl else t
        order = [i, j, 4+i, 4+j, k, 4+k, l, 4+l]
        inv = [0]*8
        for pos, ax in enumerate(order): inv[ax] = pos
        o = {}
        for k1, m1 in dij.items():
            for k2, m2 in dkl.items():
                kk = addk(k1, k2)
                t = np.multiply.outer(m1, m2).transpose(inv).reshape(16, 16)
                o[kk] = o[kk]+t if kk in o else t
        return {kk: m for kk, m in o.items() if np.any(m)}

    Sr2 = add_ds([r2_term(i, j) for i in range(4) for j in range(i+1, 4)])

    def t3_term(i, j, k):
        l = [q for q in range(4) if q not in (i, j, k)][0]
        # M_ij[p_i, q_j] M_jk[p_j, q_k] M_ki[p_k, q_i] G_l[p_l, q_l]
        def mul2(da, db):
            o = {}
            for k1, m1 in da.items():
                for k2, m2 in db.items():
                    kk = addk(k1, k2); t = np.multiply.outer(m1, m2)
                    o[kk] = o[kk]+t if kk in o else t
            return o
        d1 = mul2(Ms[(i,j)], Ms[(j,k)])
        d2 = mul2(Ms[(k,i)], Ms[(l,l)])
        order = [i, 4+j, j, 4+k, k, 4+i, l, 4+l]
        inv = [0]*8
        for pos, ax in enumerate(order): inv[ax] = pos
        o = {}
        for k1, m1 in d1.items():
            for k2, m2 in d2.items():
                kk = addk(k1, k2)
                t = np.multiply.outer(m1, m2).transpose(inv).reshape(16, 16)
                t = t + t.T  # 2 * Re(t_ijk)! (integer!)
                o[kk] = o[kk]+t if kk in o else t
        return {kk: m for kk, m in o.items() if np.any(m)}

    TwoT3 = add_ds([t3_term(i, j, k) for i in range(4) for j in range(i+1,4) for k in range(j+1,4)])
    return Sr2, TwoT3


def main():
    bdir = "/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round6/rigidity_c2"
    with open(f"{bdir}/results/stretch_and_search_r6.json") as fh:
        prev = json.load(fh)
    print("Previous m_32=+0.5 witness invs:", {k: round(prev["bfgs_audit"]["m_32"]["c3_r1111_invs"][k], 5) for k in ("sp2","sab","sr2","t3_re","f_c2")})

    rng = np.random.default_rng(2026061)
    bu3, bx = -1e9, None
    for _ in range(250):
        res = minimize(lambda x: -states_u3_zero_fixed(x)[1], rng.normal(size=19), method="BFGS", options={"maxiter": 120})
        v = -float(res.fun)
        if v > bu3: bu3 = v; bx = res.x.copy()
    Gu, vu = states_u3_zero_fixed(bx)
    assert np.linalg.eigvalsh(Gu)[0] > -1e-9 and np.allclose(np.diag(Gu), 1.0, atol=1e-11)
    print(f"FIXED u_3=0 stratum (250r, G>=0 asserted!): max(f_c2 - 1) = {bu3:+.12f}")

    # Test 2*sp2 + sr2 <= 4 AND 6*sp2 + sr2 + 2*t3_re <= 8 AND 6*sp2 + 4*sr2 <= 15!
    cands = {
        "2sp2+sr2-4":        lambda d: 2*d["sp2"] + d["sr2"] - 4.0,
        "6sp2+sr2+2t3-8":    lambda d: 6*d["sp2"] + d["sr2"] + 2*d["t3_re"] - 8.0,
        "6sp2+4sr2-15":      lambda d: 6*d["sp2"] + 4*d["sr2"] - 15.0,
        "3sp2+2sab+sr2-5":   lambda d: 3*d["sp2"] + 2*d["sab"] + d["sr2"] - 5.0,
        "sp2+sr2-3.5":       lambda d: d["sp2"] + d["sr2"] - 3.5,
        "4sp2+sr2+2t3-6":    lambda d: 4*d["sp2"] + d["sr2"] + 2*d["t3_re"] - 6.0,
        "2sp2+sr2+t3-4":     lambda d: 2*d["sp2"] + d["sr2"] + d["t3_re"] - 4.0,
    }
    print("\n=== BFGS check on bonus multilinear 16x16 inequalities ===")
    bonus_res = {}
    for nm, fn in cands.items():
        b1, s1 = -1e9, None
        for _ in range(150):
            res = minimize(lambda x: -fn(invs_from_S(states_r1111(x, 3)[0])), rng.normal(size=40), method="BFGS", options={"maxiter": 100})
            if -res.fun > b1: b1 = -float(res.fun); s1 = res.x.copy()
        S1, V1 = states_r1111(s1, 3); assert_orth(S1, V1, False)
        b2, s2_ = -1e9, None
        for _ in range(100):
            res = minimize(lambda x: -fn(invs_from_S(states_r2111(x)[0])), rng.normal(size=42), method="BFGS", options={"maxiter": 100})
            if -res.fun > b2: b2 = -float(res.fun); s2_ = res.x.copy()
        S2, V2 = states_r2111(s2_); assert_orth(S2, V2, True)
        bc4 = -1e9
        for _ in range(40):
            res = minimize(lambda x: -fn(invs_from_S(states_r1111(x, 4)[0])), rng.normal(size=56), method="BFGS", options={"maxiter": 80})
            bc4 = max(bc4, -float(res.fun))
        print(f"  {nm:18s}: C3_(1111)={b1:+.9f}  C3_(2111)={b2:+.9f}  C4_(1111)={bc4:+.6f}")
        bonus_res[nm] = {"c3_1111": b1, "c3_2111": b2, "c4_1111": bc4,
                         "w_invs": invs_from_S(S1)}

    # Update stretch_and_search_r6.json with fixed u_3=0 AND bonus_res!
    prev["u3_zero_audit"] = {
        "restarts": 250, "seed": 2026061, "max_fc2_minus_1": bu3,
        "min_eig_G": float(np.linalg.eigvalsh(Gu)[0]),
        "max_diag_err": float(np.max(np.abs(np.diag(Gu) - 1.0))),
        "best_r2": np.round(np.abs(Gu)**2, 8).tolist(),
    }
    prev["bonus_multilinear_audit"] = bonus_res
    with open(f"{bdir}/results/stretch_and_search_r6.json", "w") as fh:
        json.dump(prev, fh, indent=2)

    # Now test exact S_4 deg-4 & deg-5 REAL 16x16 matrix-SOS on 2*sp2 + sr2 <= 4 AND 6*sp2 + sr2 + 2*t3_re <= 8!
    print("\n=== Testing EXACT S_4 homogeneous matrix-SOS on 2*sp2 + sr2 <= 4 (ZERO PHASES!!) ===")
    Gten, Od, Cs = build_homog_w_polys()
    Sr2, TwoT3 = build_sr2_and_t3_homog()
    rep, CANON = build_s4_rep_all8(Gten, Od, Cs)
    # Verify Sr2 and TwoT3 against random complex product states!
    x = np.array([0.7, 1.1, 1.3, 1.7]); w = x*x
    Fs = [
        np.array([[0,0],[-x[1],-x[1]],[x[2],0],[0,x[3]]]),
        np.array([[-x[0],-x[0]],[0,0],[x[2],0],[0,x[3]]]),
        np.array([[-x[0],0],[x[1],-x[1]],[0,0],[0,x[3]]]),
        np.array([[-x[0],0],[x[1],-x[1]],[0,x[2]],[0,0]]),
    ]
    ev4 = lambda d: sum((w[0]**k[0])*(w[1]**k[1])*(w[2]**k[2])*(w[3]**k[3])*m for k, m in d.items())
    Gw, Srw, T3w = ev4(Gten), ev4(Sr2), ev4(TwoT3)
    for _ in range(10):
        zs = [rng.normal(size=2) + 1j*rng.normal(size=2) for _ in range(4)]
        aa = [Fs[k] @ zs[k] for k in range(4)]
        for k in range(4): nm = np.linalg.norm(aa[k]); zs[k] /= nm; aa[k] /= nm
        psi = np.kron(np.kron(zs[0], zs[1]), np.kron(zs[2], zs[3]))
        g = lambda i, j: np.vdot(aa[i], aa[j])
        sr_ex = sum(abs(g(i,j))**2 for i in range(4) for j in range(i+1,4))
        t3_ex = 2*sum((g(i,j)*g(j,k)*g(k,i)).real for i in range(4) for j in range(i+1,4) for k in range(j+1,4))
        assert abs(np.vdot(psi, Srw @ psi).real - sr_ex) < 1e-12
        assert abs(np.vdot(psi, T3w @ psi).real - t3_ex) < 1e-12
    print("  Exact integer Sr2 and 2*T3_re verified on 10 random complex product states!")
    # Zero Cs dict for pure real SOS!
    z_cs = [{}, {}, {}]
    def e(i): t=[0,0,0,0]; t[i]=1; return tuple(t)
    def ep(i,j): t=[0,0,0,0]; t[i]+=1; t[j]+=1; return tuple(t)
    vec4 = [e(0), e(1), e(2), e(3)]
    pairs6 = [ep(i,j) for i in range(4) for j in range(i+1,4)]
    slot4 = {k: int_range_basis(Gk) for k, Gk in Gten.items()}
    fams4 = [("w0w1", ep(0,1), vec4), ("b6", (0,0,0,0), pairs6), ("m1111", (1,1,1,1), [(0,0,0,0)])]
    G5 = {k: m.astype(np.int64) for k, m in elevate_deg(Gten, 4, 5).items()}
    slot5 = {k: int_range_basis(Gk) for k, Gk in G5.items()}
    fams5 = [("g001", (2,1,0,0), vec4), ("g012", (1,1,1,0), vec4), ("m3200", (3,2,0,0), [(0,0,0,0)]), ("m2111", (2,1,1,1), [(0,0,0,0)])]

    for lbl, c_sp, c_sr, c_2t3, rhs in [
        ("2*sp2 + sr2 <= 4", 2, 1, 0, 4),
        ("6*sp2 + sr2 + 2*t3 <= 8", 6, 1, 1, 8),
        ("6*sp2 + 4*sr2 <= 15", 6, 4, 0, 15),
    ]:
        O_comb = {}
        for k in set(Od) | set(Sr2) | set(TwoT3):
            z = np.zeros((16,16), np.int64)
            M = c_sp*Od.get(k, z) + c_sr*Sr2.get(k, z) + c_2t3*TwoT3.get(k, z)
            if np.any(M): O_comb[k] = M
        # Verify S_4 invariance
        for pi, U, *_ in rep[:5]:
            for k in O_comb:
                assert np.array_equal(U.T @ O_comb[perm_mon(k, pi)] @ U, O_comb[k])
        check_dual_direct_real(Gten, O_comb, z_cs, rep, CANON, slot4, fams4, f"d4 {lbl} (/{rhs})")
        O5 = {k: m.astype(np.int64) for k, m in elevate_deg(O_comb, 4, 5).items()}
        check_dual_direct_real(G5, O5, z_cs, rep, CANON, slot5, fams5, f"d5 {lbl} (/{rhs})")


if __name__ == "__main__":
    main()
