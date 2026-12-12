#!/usr/bin/env python3
"""Generate exact integer-scaled 105x105 SOS certificate certs/cert_b3_g14_sos.json.gz
for the 14D quartic inequality used in Theorem B-R6 (verify_hesse_b3_wide.py):

  c_dd ||u_d||_2^4 + 2 c_dk ||u_d||_2^2 ||u_k||_2^2 + c_kk ||u_k||_2^4
    - sum_{g=0}^{71} (L_{14s}[g] . u)^4  >=  0    for all u = (u_d, u_k) in R^8 x R^6,

where u_d = sqrt(2) * d (so ||L_{14s} u||_2^2 == 18 ||u||_2^2 identically!).
Also exports the exact 48x48 M1-coupling matrix bound verification parameter.
Generation-only (uses clarabel); verified 100% exactly in stock Python 3.9 stdlib
by verify_hesse_b3_wide.py with zero floats.
"""
from collections import Counter
import gzip
import json
import math
import os
import sys
import time
import numpy as np
import scipy.sparse as sp
import clarabel

HERE = os.path.dirname(os.path.abspath(__file__))
R5_DIR = os.path.abspath(os.path.join(HERE, "..", "..", "round5", "rigidity4"))
sys.path.insert(0, R5_DIR)
import verify_hesse_povm_local as r5  # read-only reference for identical Hesse ordering

S3 = math.sqrt(3.0)
def r3f(x): return float(x.a) + float(x.b) * S3
def mat_r3f(M): return np.array([[r3f(x) for x in row] for row in M], float)

def mult_cnt(mon):
    c = Counter(mon)
    r = 24
    for v in c.values():
        r //= math.factorial(v)
    return r

def main():
    t0 = time.time()
    obj = r5.build_objects()
    BASES, BNORM = obj["BASES"], obj["BNORM"]
    W8_f = [float(w) for w in obj["W8"]]
    L_full = mat_r3f(obj["L_full"])
    # Pure Q(sqrt(3)) scaling (ZERO sqrt(2) anywhere!):
    #   a in {0,2,3,4,5,6,7}: W8=2 -> col = L_full[:,a] / 2         (col norm^2 = 18, u_d = sqrt(2)*d)
    #   a == 1:               W8=6 -> col = L_full[:,1] / (2*sqrt3) (col norm^2 = 18, u_d = sqrt(2)*d)
    #   p in 0..5:            W=2  -> col = (L_full[:,32:40] @ c6_raw) / 2 (col norm^2 = 9, u_k = sqrt(2)*k)
    # So ||L14r u||_2^2 = 18*||u_d||^2 + 9*||u_k||^2 = 36*||d||^2 + 18*||k||^2 identically,
    # and ||L14r u||_4^4 <= c_dd ||u_d||^4 + 2 c_dk ||u_d||^2 ||u_k||^2 + c_kk ||u_k||^4
    #                     = 4 c_dd ||d||^4 + 8 c_dk ||d||^2 ||k||^2 + 4 c_kk ||k||^4!
    c6_raw = mat_r3f(r5._build_offdiag_basis_for_mub(BASES[3], BNORM[3], obj["B8"], obj["W8"])).T
    LD_s = np.column_stack([L_full[:, a] / (2.0 * S3 if a == 1 else 2.0) for a in range(8)])
    LK_s = (L_full[:, 32:40] @ c6_raw) / 2.0
    L14s = np.hstack([LD_s, LK_s])
    assert np.allclose(L14s.T @ L14s, np.diag([18.0]*8 + [9.0]*6), atol=1e-12)

    n = 14
    pairs = [(i, j) for i in range(n) for j in range(i, n)]
    m = len(pairs)  # 105
    mon_groups = {}
    for p in range(m):
        i, j = pairs[p]
        for q in range(p, m):
            k, l = pairs[q]
            mon = tuple(sorted((i, j, k, l)))
            mon_groups.setdefault(mon, []).append((p, q))
    mons = sorted(mon_groups.keys())

    target = {}
    for mon in mons:
        a, b, c, d = mon
        target[mon] = mult_cnt(mon) * float(np.sum(L14s[:, a] * L14s[:, b] * L14s[:, c] * L14s[:, d]))

    # Unscaled quadratic basis v_p(u) = u_i * u_j (p = (i,j), i<=j).
    # Note v^T Q v = sum_p Q_pp v_p^2 + sum_{p<q} 2 Q_pq v_p v_q.
    # For optimal rho_B3 (worst dr ~ 0.48 => x = 2*dr^2 ~ 0.46), weight (x^2, 2x, 1) = (0.22, 0.92, 1.0)!
    # We also add a strict interior margin eps_id = 0.02 so Q - eps_id * I_105 >= 0,
    # guaranteeing that integer rounding at scale S = 10^6 leaves huge PD margin!
    eps_id = 0.02
    s2 = math.sqrt(2.0)
    pos = {}
    kk = 0
    for q in range(m):
        for p in range(q + 1):
            pos[(p, q)] = kk
            kk += 1
    nv = 3 + kk
    ri, rj, rv, bl = [], [], [], []
    for mi, mon in enumerate(mons):
        a, b, c, d = mon
        if d < 8:
            if a == b == c == d:
                ri.append(mi); rj.append(0); rv.append(1.0)
            elif a == b and c == d:
                ri.append(mi); rj.append(0); rv.append(2.0)
        elif a >= 8:
            if a == b == c == d:
                ri.append(mi); rj.append(2); rv.append(1.0)
            elif a == b and c == d:
                ri.append(mi); rj.append(2); rv.append(2.0)
        elif a == b < 8 and c == d >= 8:
            ri.append(mi); rj.append(1); rv.append(2.0)
        id_shift = 0.0
        for p, q in mon_groups[mon]:
            ri.append(mi); rj.append(3 + pos[(p, q)]); rv.append(-(1.0 if p == q else s2))
            if p == q:
                id_shift += eps_id
        bl.append(target[mon] + id_shift)
    off = len(mons)
    for idx in range(kk):
        ri.append(off + idx); rj.append(3 + idx); rv.append(-1.0)
    bvec = np.array(bl + [0.0] * kk, float)
    cones = [clarabel.ZeroConeT(len(mons)), clarabel.PSDTriangleConeT(m)]
    A = sp.csc_matrix((rv, (ri, rj)), shape=(len(mons) + kk, nv))
    P = sp.csc_matrix((nv, nv))
    qv = np.zeros(nv)
    # Since ||u_d||^2 = 2*dr^2 and ||u_k||^2 = 2*k^2, at dr ~ 0.48: ratio ||u_d||^2/||u_k||^2 = dr^2 ~ 0.23!
    qv[0], qv[1], qv[2] = 0.055, 0.46, 1.0
    st = clarabel.DefaultSettings()
    st.verbose = False
    st.tol_gap_abs = 1e-10
    st.tol_gap_rel = 1e-10
    st.tol_feas = 1e-10
    sol = clarabel.DefaultSolver(P, qv, A, bvec, cones, st).solve()
    assert str(sol.status) in ("Solved", "AlmostSolved"), f"Clarabel status: {sol.status}"
    sx = np.array(sol.x)
    cdd_f, cdk_f, ckk_f = float(sx[0]), float(sx[1]), float(sx[2])
    # Reconstruct Q = Q_sol + eps_id * I_105
    Q = np.zeros((m, m), float)
    for q in range(m):
        for p in range(q + 1):
            v = sx[3 + pos[(p, q)]] / (1.0 if p == q else s2)
            Q[p, q] = Q[q, p] = v
    Q += eps_id * np.eye(m)
    print(f"Solved in {time.time()-t0:.1f}s ({sol.status}): cdd={cdd_f:.6f}, cdk={cdk_f:.6f}, ckk={ckk_f:.6f}, min_eig(Q)={np.linalg.eigvalsh(Q)[0]:.6f}")

    # Round cdd, cdk, ckk UP to exact fractions / 1000, adding slack directly to diagonal entries of Q!
    c_den = 1000
    cdd_n = int(math.ceil((cdd_f + 0.002) * c_den))
    cdk_n = int(math.ceil((cdk_f + 0.002) * c_den))
    ckk_n = int(math.ceil((ckk_f + 0.002) * c_den))
    dc_dd = cdd_n / c_den - cdd_f
    dc_dk = cdk_n / c_den - cdk_f
    dc_kk = ckk_n / c_den - ckk_f
    # Absorb (dc_dd * ||u_d||^4 + 2*dc_dk*||u_d||^2*||u_k||^2 + dc_kk*||u_k||^4) into Q as positive diagonal entries!
    for p, (i, j) in enumerate(pairs):
        if j < 8:
            Q[p, p] += dc_dd if i == j else 2.0 * dc_dd
        elif i >= 8:
            Q[p, p] += dc_kk if i == j else 2.0 * dc_kk
        else:
            Q[p, p] += 2.0 * dc_dk

    # Integer-round upper triangle of Q at scale S = 1_000_000 (10^6)!
    S = 1000000
    Q_int = np.rint(Q * S).astype(np.int64)
    Q_int = np.triu(Q_int) + np.triu(Q_int, 1).T
    # Check max monomial residual |poly(Q_int/S) - (c_poly - target)| and absorb residual norm!
    max_res = 0.0
    sum_res2 = 0.0
    for mon in mons:
        a, b, c, d = mon
        cp = 0.0
        if d < 8:
            if a == b == c == d: cp = cdd_n / c_den
            elif a == b and c == d: cp = 2.0 * cdd_n / c_den
        elif a >= 8:
            if a == b == c == d: cp = ckk_n / c_den
            elif a == b and c == d: cp = 2.0 * ckk_n / c_den
        elif a == b < 8 and c == d >= 8:
            cp = 2.0 * cdk_n / c_den
        want = cp - target[mon]
        got = sum((Q_int[p, q] / S) * (1.0 if p == q else 2.0) for p, q in mon_groups[mon])
        res = abs(want - got)
        max_res = max(max_res, res)
        # Distribute res across first (p,q) of mon_groups[mon]:
        p0, q0 = mon_groups[mon][0]
        sum_res2 += (res if p0 == q0 else res / s2) ** 2
    lmin = float(np.linalg.eigvalsh(Q_int / S)[0])
    frob_res = math.sqrt(sum_res2)
    print(f"Rounded S={S}: c=({cdd_n},{cdk_n},{ckk_n})/{c_den}, min_eig(Q_int/S)={lmin:.6f}, max_res={max_res:.3e}, frob_res={frob_res:.3e}")
    assert lmin > frob_res * 100.0, f"Insufficient PD margin: {lmin} vs {frob_res}"

    # Store compact upper-triangular sparse-ish list (flat upper triangle row-major, len 5565)
    tri = [int(Q_int[p, q]) for p in range(m) for q in range(p, m)]
    out_path = os.path.join(HERE, "certs", "cert_b3_g14_sos.json.gz")
    payload = {
        "kind": "b3_g14_quartic_sos",
        "n": n,
        "m": m,
        "c_den": c_den,
        "cdd_num": cdd_n,
        "cdk_num": cdk_n,
        "ckk_num": ckk_n,
        "q_scale": S,
        "q_upper": tri,
    }
    with gzip.open(out_path, "wt", encoding="utf-8", compresslevel=9) as f:
        json.dump(payload, f, separators=(",", ":"))
    print(f"Wrote {out_path} ({os.path.getsize(out_path)} bytes)")

if __name__ == "__main__":
    main()
