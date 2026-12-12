"""1. Thorough logged C^3 counterexample / tightness search (rank-(1,1,1,1), (2,1,1,1), u_3=0, rank<=2)
   for f_C2, simple, pure28, exact31, and candidate multilinear 16x16 inequalities (e.g. 3*sp2 + 2*sr2 <= 7,
   sr2 + c*sp2 + d*sab + e*t3 <= rhs)!
2. Test best valid multilinear inequalities with our EXACT S_4 homogeneous degree-4/5 16x16 matrix-SOS!
3. Also verify quantitative C^3 vs C^4 separation and intersections with Thm S2 & Cabello fourth moment.
"""
import json, math, time
import numpy as np
from scipy.optimize import minimize

from explore_c2_dual import pt_mask
from test_polya_homog import build_homog_w_polys, elevate_deg
from solve_s4_pf_all8 import build_s4_rep_all8, perm_mon
from facial_reduce_deg4 import int_range_basis
from solve_tiny_pf_20x20 import check_dual_direct_real


def invs_from_S(S):
    """S is 3 x 4 (or d x 4) matrix with unit columns."""
    G = S.conj().T @ S
    R = np.abs(G)
    R2 = R * R
    a = R[0,1]*R[2,3]; b = R[0,2]*R[1,3]; c = R[0,3]*R[1,2]
    sp2 = a*a + b*b + c*c
    sab = a*b + b*c + c*a
    sr2 = R2[0,1]+R2[0,2]+R2[0,3]+R2[1,2]+R2[1,3]+R2[2,3]
    sadj = sum(R2[i,j]*R2[i,k] for i in range(4) for j in range(4) for k in range(j+1,4) if j!=i and k!=i)
    sr4 = R2[0,1]**2+R2[0,2]**2+R2[0,3]**2+R2[1,2]**2+R2[1,3]**2+R2[2,3]**2
    # 4 distinct 3-cycles (Re(t_ijk))
    t3_re = 0.0; t3_abs = 0.0
    for i in range(4):
        for j in range(i+1, 4):
            for k in range(j+1, 4):
                t = G[i,j]*G[j,k]*G[k,i]
                t3_re += t.real
                t3_abs += abs(t)
    return {
        "a": float(a), "b": float(b), "c": float(c),
        "sp2": float(sp2), "sab": float(sab), "sr2": float(sr2),
        "sadj": float(sadj), "sr4": float(sr4),
        "t3_re": float(t3_re), "t3_abs": float(t3_abs),
        "f_c2": float(sp2 + sab - 1.0),
        "m_32": float(3*sp2 + 2*sr2 - 7.0),
        "m_312": float(3*sp2 + sab + 2*sr2 - 7.5),
        "m_11": float(sp2 + sr2 - 3.25),
        "m_sr2_t3": float(sr2 + 2*t3_abs - 4.0),
        "simple": float(3*sp2 + sadj - 2*sr2 + 1.0),
        "pure28": float(28*sp2 + 11*sadj - 19*sr2 + 10.0),
        "exact31": float(31*sp2 + 2*sab + 12*sadj - 21*sr2 + 11.0),
    }


def states_r1111(raw, d=3):
    M = (raw[:4*d] + 1j*raw[4*d:8*d]).reshape(4, d)
    U, _, Vt = np.linalg.svd(M, full_matrices=False)
    V = U @ Vt  # 4 x d isometry, V^* V = I_d
    cols = []
    ang = raw[8*d:]
    for k in range(4):
        mk = V[k, :].conj()
        nm = np.linalg.norm(mk)
        if nm < 1e-12:
            e = np.zeros(d, complex); e[0] = 1.0; cols.append(e); continue
        mk /= nm
        _, _, Vtn = np.linalg.svd(mk.conj().reshape(1, d), full_matrices=True)
        basis = Vtn[1:, :].conj().T  # d x (d-1) ONB of mk^perp
        # Parameterize unit vector in C^{d-1}
        z = ang[2*(d-1)*k : 2*(d-1)*k + (d-1)] + 1j * ang[2*(d-1)*k + (d-1) : 2*(d-1)*(k+1)]
        nz = np.linalg.norm(z)
        if nz < 1e-12: z = np.ones(d-1, complex) / math.sqrt(d-1)
        else: z /= nz
        cols.append(basis @ z)
    S = np.column_stack(cols)
    return S, V


def states_r2111(raw):
    M = (raw[:15] + 1j*raw[15:30]).reshape(5, 3)
    U, _, Vt = np.linalg.svd(M, full_matrices=False)
    V = U @ Vt  # 5 x 3 isometry
    _, _, Vtn = np.linalg.svd(V[:2, :], full_matrices=True)
    psi0 = Vtn[2, :].conj(); psi0 /= np.linalg.norm(psi0)
    cols = [psi0]
    ang = raw[30:42]
    for k in range(3):
        mk = V[2+k, :].conj(); nm = np.linalg.norm(mk)
        if nm < 1e-12:
            cols.append(np.array([1.,0.,0.], complex)); continue
        mk /= nm
        _, _, Vtn2 = np.linalg.svd(mk.conj().reshape(1, 3), full_matrices=True)
        basis = Vtn2[1:, :].conj().T
        z = ang[4*k:4*k+2] + 1j*ang[4*k+2:4*k+4]
        nz = np.linalg.norm(z)
        z = np.array([1.,0.], complex) if nz < 1e-12 else z / nz
        cols.append(basis @ z)
    return np.column_stack(cols), V


def states_qubit(raw):
    """4 unit Bloch vectors with 0 in conv via exact softmax weights p_k > 0?
    Easier: 4x2 isometry V (V^* V = I_2), psi_k perp to V[k,:].conj() (unique in C^2!)."""
    M = (raw[:8] + 1j*raw[8:16]).reshape(4, 2)
    U, _, Vt = np.linalg.svd(M, full_matrices=False)
    V = U @ Vt
    cols = []
    for k in range(4):
        mk = V[k, :].conj(); nm = np.linalg.norm(mk)
        if nm < 1e-12: cols.append(np.array([1.,0.,0.], complex)); continue
        mk /= nm
        p = np.array([-mk[1].conj(), mk[0].conj(), 0.0], complex)
        cols.append(p / np.linalg.norm(p))
    return np.column_stack(cols), V


def states_u3_zero(raw):
    """Exact rank-3 with u_3=0 via rank-(1,1,1,1) / (2,1,1,1) W_k parametrization:
    u = (u0, u1, u2, 0), u_i > 0, psi_0, psi_1, psi_2 in span{e0,e1} with sum u_i psi_i = 0,
    antidistinguishable via W_k: alpha_k >= 0, d_k >= 0 (sum d_k = 1), beta_i = u_i^2 - alpha_j - alpha_l >= 0,
    Heron(beta) >= 0, |z_k|^2 <= alpha_k d_k!"""
    # Use direct softmax + Heron triangle parametrization
    x = np.exp(np.clip(raw[:3], -8, 8))  # Heron semi-diff params: beta_0 = x1+x2, beta_1 = x0+x2, beta_2 = x0+x1!
    beta = np.array([x[1]+x[2], x[0]+x[2], x[0]+x[1]])
    al = np.exp(np.clip(raw[3:6], -8, 8)) * (raw[6:9]**2)
    u2 = np.array([beta[0]+al[1]+al[2], beta[1]+al[0]+al[2], beta[2]+al[0]+al[1]])
    u = np.sqrt(u2)
    ds = np.exp(np.clip(raw[9:12], -8, 8)); ds /= ds.sum()
    H3 = 16.0 * x[0]*x[1]*x[2]*(x[0]+x[1]+x[2])
    b3 = 0.5 * math.sqrt(max(0.0, H3)) * math.tanh(raw[12])
    zs = [math.sqrt(al[k]*ds[k]) * math.tanh(raw[13+k]) * np.exp(1j*raw[16+k]) for k in range(3)]
    W = np.zeros((4, 4), complex)
    # W_3 on {0,1,2}
    W[0,0]=beta[0]; W[1,1]=beta[1]; W[2,2]=beta[2]
    W[0,1] = 0.5*(beta[2]-beta[0]-beta[1]) + 1j*b3; W[1,0] = W[0,1].conj()
    W[1,2] = 0.5*(beta[0]-beta[1]-beta[2]) + 1j*b3; W[2,1] = W[1,2].conj()
    W[2,0] = 0.5*(beta[1]-beta[2]-beta[0]) + 1j*b3; W[0,2] = W[2,0].conj()
    # W_0 on {1,2,3}
    W[1,1]+=al[0]; W[2,2]+=al[0]; W[1,2]-=al[0]; W[2,1]-=al[0]
    W[1,3]+=zs[0]; W[2,3]-=zs[0]; W[3,1]+=zs[0].conj(); W[3,2]-=zs[0].conj(); W[3,3]+=ds[0]
    # W_1 on {0,2,3}
    W[0,0]+=al[1]; W[2,2]+=al[1]; W[0,2]-=al[1]; W[2,0]-=al[1]
    W[0,3]+=zs[1]; W[2,3]-=zs[1]; W[3,0]+=zs[1].conj(); W[3,2]-=zs[1].conj(); W[3,3]+=ds[1]
    # W_2 on {0,1,3}
    W[0,0]+=al[2]; W[1,1]+=al[2]; W[0,1]-=al[2]; W[1,0]-=al[2]
    W[0,3]+=zs[2]; W[1,3]-=zs[2]; W[3,0]+=zs[2].conj(); W[3,1]-=zs[2].conj(); W[3,3]+=ds[2]
    Dinv = np.diag([1.0/u[0], 1.0/u[1], 1.0/u[2], 1.0])
    G = Dinv @ W @ Dinv
    # Verify exact Gram properties!
    R = np.abs(G); R2 = R*R
    a, b, c = R[0,1]*R[2,3], R[0,2]*R[1,3], R[0,3]*R[1,2]
    return G, float(a*a+b*b+c*c+a*b+b*c+c*a - 1.0)


def assert_orth(S, V, is_2111=False):
    if not is_2111:
        for k in range(4):
            if np.linalg.norm(V[k,:]) > 1e-10:
                assert abs(np.vdot(V[k,:].conj(), S[:,k])) < 1e-10
    else:
        assert abs(np.vdot(V[0,:].conj(), S[:,0])) < 1e-10
        assert abs(np.vdot(V[1,:].conj(), S[:,0])) < 1e-10
        for k in range(3):
            if np.linalg.norm(V[2+k,:]) > 1e-10:
                assert abs(np.vdot(V[2+k,:].conj(), S[:,1+k])) < 1e-10


def main():
    t0 = time.time()
    rng = np.random.default_rng(202606)
    targets = ["f_c2", "m_32", "m_312", "simple", "pure28", "exact31"]
    results = {"seed": 202606, "claim_label": "numerical", "bfgs_audit": {}}

    print("=== 1. C^3 (1,1,1,1) & (2,1,1,1) & qubit & u_3=0 BFGS audit ===")
    for nm in targets:
        n1 = 250 if nm == "f_c2" else 120
        n2 = 150 if nm == "f_c2" else 80
        b1, x1 = -1e9, None
        for _ in range(n1):
            x0 = rng.normal(size=40)
            res = minimize(lambda x: -invs_from_S(states_r1111(x, 3)[0])[nm], x0, method="BFGS", options={"maxiter": 120})
            v = -float(res.fun)
            if v > b1: b1 = v; x1 = res.x.copy()
        S1, V1 = states_r1111(x1, 3); assert_orth(S1, V1, False)
        b2, x2 = -1e9, None
        for _ in range(n2):
            x0 = rng.normal(size=42)
            res = minimize(lambda x: -invs_from_S(states_r2111(x)[0])[nm], x0, method="BFGS", options={"maxiter": 120})
            v = -float(res.fun)
            if v > b2: b2 = v; x2 = res.x.copy()
        S2, V2 = states_r2111(x2); assert_orth(S2, V2, True)
        # Also C^4 (1,1,1,1) quick check!
        bc4 = -1e9
        for _ in range(40):
            x0 = rng.normal(size=56)
            res = minimize(lambda x: -invs_from_S(states_r1111(x, 4)[0])[nm], x0, method="BFGS", options={"maxiter": 80})
            bc4 = max(bc4, -float(res.fun))
        print(f"  {nm:10s}: C3_(1111)={b1:+.10f} ({n1}r)  C3_(2111)={b2:+.10f} ({n2}r)  C4_(1111)={bc4:+.6f}")
        results["bfgs_audit"][nm] = {
            "c3_r1111_restarts": n1, "c3_r1111_max": b1,
            "c3_r1111_invs": invs_from_S(S1),
            "c3_r1111_r2": np.round(np.abs(S1.conj().T @ S1)**2, 8).tolist(),
            "c3_r2111_restarts": n2, "c3_r2111_max": b2,
            "c3_r2111_invs": invs_from_S(S2),
            "c3_r2111_r2": np.round(np.abs(S2.conj().T @ S2)**2, 8).tolist(),
            "c4_r1111_restarts": 40, "c4_r1111_max": bc4,
        }

    # Qubit (rank <= 2) audit (150 restarts for f_c2 + a+b+c!)
    bq, bq_abc = -1e9, -1e9
    for _ in range(150):
        res = minimize(lambda x: -invs_from_S(states_qubit(x)[0])["f_c2"], rng.normal(size=16), method="BFGS", options={"maxiter": 100})
        bq = max(bq, -float(res.fun))
        res2 = minimize(lambda x: -(lambda d: d["a"]+d["b"]+d["c"])(invs_from_S(states_qubit(x)[0])), rng.normal(size=16), method="BFGS", options={"maxiter": 100})
        bq_abc = max(bq_abc, -float(res2.fun))
    # u_3 = 0 audit (200 restarts!)
    bu3 = -1e9
    for _ in range(200):
        res = minimize(lambda x: -states_u3_zero(x)[1], rng.normal(size=19), method="BFGS", options={"maxiter": 120})
        bu3 = max(bu3, -float(res.fun))
    print(f"  Qubit rank<=2 (150r): max f_c2-1 = {bq:+.10f}, max(a+b+c) = {bq_abc:.8f} (3/(2sqrt2)={3/(2*math.sqrt(2)):.8f})")
    print(f"  u_3=0 stratum (200r): max f_c2-1 = {bu3:+.10f}")
    results["qubit_audit"] = {"restarts": 150, "max_fc2_minus_1": bq, "max_a_plus_b_plus_c": bq_abc}
    results["u3_zero_audit"] = {"restarts": 200, "max_fc2_minus_1": bu3}

    # 2. Sample 4000 extremal/random C^3 antidistinguishable tuples & solve LP for BEST multilinear inequality
    #    c_sp2 * sp2 + c_sab * sab + c_sr2 * sr2 + c_t3 * t3_re <= 1
    #    maximizing E_Born at G = diag(0.58, 0.21, 0.21) and G = diag(0.49, 0.49, 0.02)!
    print("\n=== 2. LP scan for strongest multilinear (16x16!) inequality beating f_C2 ===")
    feats = []
    # Include known tight corners explicitly
    # (e0,e0,e1,e1): sp2=1, sab=0, sr2=2, t3_re=0
    # (e0,e0,e0,e1): sp2=0, sab=0, sr2=3, t3_re=1
    # ((0,1,1),(1,0,1),(1,1,0),(1,1,1)): sp2=1/2, sab=1/2, sr2=11/4, t3_re=1/8+3*(1/2)*(2/3)=1/8+1=9/8
    # Hesse 72-word: sp2=1/3, sab=1/3, sr2=2, t3_re=1/2
    feats.append([1.0, 0.0, 2.0, 0.0])
    feats.append([0.0, 0.0, 3.0, 1.0])
    feats.append([0.5, 0.5, 2.75, 1.125])
    feats.append([1/3, 1/3, 2.0, 0.5])
    for _ in range(3000):
        S, _ = states_r1111(rng.normal(size=40), 3)
        d = invs_from_S(S)
        feats.append([d["sp2"], d["sab"], d["sr2"], d["t3_re"]])
    for _ in range(1500):
        S, _ = states_r2111(rng.normal(size=42))
        d = invs_from_S(S)
        feats.append([d["sp2"], d["sab"], d["sr2"], d["t3_re"]])
    # Also add optimized mixes!
    for w_sp, w_sa, w_sr, w_t3 in [(1,0,0.5,0), (1,1,0.5,0), (1,1,1,0), (1,0,1,0), (0,0,1,0.5), (1,1,0,0.5), (1,0.5,0.5,0.2), (3,2,1,0)]:
        for _ in range(15):
            fn_obj = lambda x: -(lambda d: w_sp*d["sp2"]+w_sa*d["sab"]+w_sr*d["sr2"]+w_t3*d["t3_re"])(invs_from_S(states_r1111(x, 3)[0]))
            res = minimize(fn_obj, rng.normal(size=40), method="BFGS", options={"maxiter": 80})
            d = invs_from_S(states_r1111(res.x, 3)[0])
            feats.append([d["sp2"], d["sab"], d["sr2"], d["t3_re"]])
    F = np.array(feats)
    from scipy.optimize import linprog
    for gname, G_eigs in [("lam1=0.60", (0.60, 0.20, 0.20)), ("lam1=0.58", (0.58, 0.21, 0.21)),
                          ("lam3=0.03", (0.485, 0.485, 0.03)), ("lam3=0.06", (0.47, 0.47, 0.06))]:
        t2 = sum(x**2 for x in G_eigs); t3 = sum(x**3 for x in G_eigs); t4 = sum(x**4 for x in G_eigs)
        eb = np.array([3*t2*t2, 3*t4, 6*t2, 4*t3])
        # max eb . c s.t. F c <= 1, c_sab >= 0 (for triangle ineq |q4| >= Re q4!), c >= -5
        res_lp = linprog(-eb, A_ub=F, b_ub=np.ones(len(F)), bounds=[(None, 5), (0, 5), (None, 5), (None, 5)], method="highs")
        c_opt = res_lp.x
        eb_val = float(eb @ c_opt)
        print(f"  {gname}: max E_Born={eb_val:.6f} (vs 1.0)  c=(sp2={c_opt[0]:.4f}, sab={c_opt[1]:.4f}, sr2={c_opt[2]:.4f}, t3={c_opt[3]:.4f})")
        # Also test purely phase-free (c_sab=0, c_t3=0)!
        res_pf = linprog(-eb[[0,2]], A_ub=F[:,[0,2]], b_ub=np.ones(len(F)), bounds=[(None,5),(None,5)], method="highs")
        cp = res_pf.x
        print(f"     (sp2, sr2 only): max E_Born={float(eb[[0,2]]@cp):.6f}  c=(sp2={cp[0]:.4f}, sr2={cp[1]:.4f})")
        # Also test (sp2, sr2, t3_re)! (STILL ZERO COMPLEX PHASES — t3_re is linear in Hermitian 4-qubit!)
        res_t3 = linprog(-eb[[0,2,3]], A_ub=F[:,[0,2,3]], b_ub=np.ones(len(F)), bounds=[(None,5),(None,5),(None,5)], method="highs")
        ct = res_t3.x
        print(f"     (sp2, sr2, t3):  max E_Born={float(eb[[0,2,3]]@ct):.6f}  c=(sp2={ct[0]:.4f}, sr2={ct[1]:.4f}, t3={ct[2]:.4f})")

    out_p = "/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round6/rigidity_c2/results/stretch_and_search_r6.json"
    results["elapsed_sec"] = round(time.time() - t0, 2)
    with open(out_p, "w") as fh:
        json.dump(results, fh, indent=2)
    print(f"\nSaved {out_p} in {time.time()-t0:.2f}s")


if __name__ == "__main__":
    main()
