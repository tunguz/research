#!/usr/bin/env python3
"""Build exact integer 3-way PPT (18x18 + 9x9) certificates for linear cuts
  wa*a + wb*b + wc*c <= rhs
over ALL 4x4 zero-diagonal row-stochastic matrices X (S_{ij} = sqrt(X_{ij})),
hence over ALL four antidistinguishable pure states in ANY Hilbert space C^d
with arbitrary finite-outcome complex opposing POVMs!
Outputs: round5/rigidity4/cert_ppt18_cuts.json
"""
import json, os
from fractions import Fraction
import numpy as np
import scipy.sparse as sp
import clarabel

r0 = {1: 0, 2: 1, 3: 2}
r1 = {0: 0, 2: 1, 3: 2}
r2 = {0: 0, 1: 1, 3: 2}
r3 = {0: 0, 1: 1, 2: 2}
Ta = np.zeros((3, 3, 3, 3), dtype=int)
Tb = np.zeros((3, 3, 3, 3), dtype=int)
Tc = np.zeros((3, 3, 3, 3), dtype=int)
for k in (2, 3):
    for m in (0, 1):
        Ta[r0[k], r1[k], r2[m], r3[m]] += 1
for k in (1, 3):
    for m in (0, 2):
        Tb[r0[k], r1[m], r2[k], r3[m]] += 1
for k in (1, 2):
    for m in (0, 3):
        Tc[r0[k], r1[m], r2[m], r3[k]] += 1

BIPS = [((0, 1), (2, 3)), ((0, 2), (1, 3)), ((0, 3), (1, 2))]

idx9 = {}
kk = 0
for j in range(9):
    for i in range(j + 1):
        idx9[(i, j)] = kk
        kk += 1

def s9(i, j):
    return idx9[(min(i, j), max(i, j))]

def flat4(i0, i1, i2, i3):
    return 27 * i0 + 9 * i1 + 3 * i2 + i3

def pt2(M):
    return M.reshape(3, 3, 3, 3).transpose(0, 3, 2, 1).reshape(9, 9)

def solve_strict_center(wa, wb, wc, target_num, target_den, scale=100000):
    """Maximize minimum eigenvalue margin eps of all 15 PSD blocks subject to
    t1 + t2 + t3 = target_num / target_den, without N or N1/N2 (works for all R/C unit vectors!)."""
    target = target_num / target_den
    T = wa * Ta + wb * Tb + wc * Tc
    s2 = np.sqrt(2.0)
    # Vars: eps (0), t1 (1), t2 (2), [t3 = target - t1 - t2]
    # For each bp in 0,1,2: A (45), B (45), Q1 (45), Q2 (45) = 180 vars -> 540 vars
    # T2 (81), T3 (81) -> 162 vars
    # Total = 3 + 540 + 162 = 705 vars!
    nv = 3 + 3 * 180 + 2 * 81
    offT2 = 3 + 3 * 180
    offT3 = offT2 + 81
    ri, rj, rv, bl, cones = [], [], [], [], []
    rc = 0

    def add_psd(n, me, ce):
        nonlocal rc
        pos = {}
        k = 0
        for j in range(n):
            for i in range(j + 1):
                pos[(i, j)] = k
                k += 1
        cv = np.zeros(k)
        for (i, j), val in ce.items():
            ii, jj = min(i, j), max(i, j)
            cv[pos[(ii, jj)]] += val * (1.0 if ii == jj else s2)
        for (i, j, v), val in me.items():
            ii, jj = min(i, j), max(i, j)
            ri.append(rc + pos[(ii, jj)])
            rj.append(v)
            rv.append(-val * (1.0 if ii == jj else s2))
        bl.append(cv)
        cones.append(clarabel.PSDTriangleConeT(n))
        rc += k

    for bp, ((a0, a1), (b0, b1)) in enumerate(BIPS):
        base = 3 + 180 * bp
        offA, offB, offQ1, offQ2 = [base + 45 * m for m in range(4)]
        # [[A, -M_bp], [-M_bp^T, B]] - eps * I_18 >= 0
        me = {}
        ce = {}
        for i in range(18):
            me[(i, i, 0)] = -1.0
        for j in range(9):
            for i in range(j + 1):
                me[(i, j, offA + s9(i, j))] = me.get((i, j, offA + s9(i, j)), 0.0) + 1.0
                me[(9 + i, 9 + j, offB + s9(i, j))] = me.get((9 + i, 9 + j, offB + s9(i, j)), 0.0) + 1.0
        for i0, i1, i2, i3 in np.ndindex(3, 3, 3, 3):
            tup = (i0, i1, i2, i3)
            row = 3 * tup[a0] + tup[a1]
            col = 3 * tup[b0] + tup[b1]
            f = flat4(*tup)
            if bp == 0:
                if T[tup] != 0:
                    ce[(row, 9 + col)] = ce.get((row, 9 + col), 0.0) - float(T[tup])
                me[(row, 9 + col, offT2 + f)] = me.get((row, 9 + col, offT2 + f), 0.0) + 1.0
                me[(row, 9 + col, offT3 + f)] = me.get((row, 9 + col, offT3 + f), 0.0) + 1.0
            elif bp == 1:
                me[(row, 9 + col, offT2 + f)] = me.get((row, 9 + col, offT2 + f), 0.0) - 1.0
            else:
                me[(row, 9 + col, offT3 + f)] = me.get((row, 9 + col, offT3 + f), 0.0) - 1.0
        add_psd(18, me, ce)

        # Q1 - eps I >= 0, Q2 - eps I >= 0
        for oQ in (offQ1, offQ2):
            meQ = {(i, j, oQ + s9(i, j)): 1.0 for j in range(9) for i in range(j + 1)}
            for i in range(9):
                meQ[(i, i, 0)] = -1.0
            add_psd(9, meQ, {})

        # t_bp I - A - pt2(Q1) - eps I >= 0, same for B, Q2
        for oA, oQ in ((offA, offQ1), (offB, offQ2)):
            meP = {}
            ceP = {}
            for i in range(9):
                meP[(i, i, 0)] = -1.0
                if bp == 0:
                    meP[(i, i, 1)] = 1.0
                elif bp == 1:
                    meP[(i, i, 2)] = 1.0
                else:
                    ceP[(i, i)] = target
                    meP[(i, i, 1)] = -1.0
                    meP[(i, i, 2)] = -1.0
            for j in range(9):
                for i in range(j + 1):
                    meP[(i, j, oA + s9(i, j))] = meP.get((i, j, oA + s9(i, j)), 0.0) - 1.0
                    aa, bb = divmod(i, 3)
                    cc, dd = divmod(j, 3)
                    pi, pj = 3 * aa + dd, 3 * cc + bb
                    meP[(i, j, oQ + s9(pi, pj))] = meP.get((i, j, oQ + s9(pi, pj)), 0.0) - 1.0
            add_psd(9, meP, ceP)

    q = np.zeros(nv)
    q[0] = -1.0  # maximize eps
    # Small quadratic reg to keep rounded entries modest
    P = sp.diags([0.0] + [1e-6] * (nv - 1), format="csc")
    st = clarabel.DefaultSettings()
    st.verbose = False
    sol = clarabel.DefaultSolver(P, q, sp.csc_matrix((rv, (ri, rj)), shape=(rc, nv)),
                                 np.concatenate(bl), cones, st).solve()
    sx = np.array(sol.x)
    eps = float(sx[0])
    assert eps > 0, f"failed strict interior for {(wa,wb,wc)} <= {target_num}/{target_den}: eps={eps}"

    # Round to integers scaled by S_int = scale * target_den (so target * S_int is exact integer!)
    S_int = scale * target_den
    rhs_int = scale * target_num
    T2_i = np.rint(sx[offT2:offT2 + 81] * S_int).astype(int)
    T3_i = np.rint(sx[offT3:offT3 + 81] * S_int).astype(int)
    T1_i = (T.ravel() * S_int) - T2_i - T3_i
    Ts_i = [T1_i.reshape(3, 3, 3, 3), T2_i.reshape(3, 3, 3, 3), T3_i.reshape(3, 3, 3, 3)]

    t1_i = int(round(sx[1] * S_int))
    t2_i = int(round(sx[2] * S_int))
    t3_i = rhs_int - t1_i - t2_i
    ts_i = [t1_i, t2_i, t3_i]

    def unpack_sym9_int(arr):
        M = np.zeros((9, 9), dtype=int)
        for j in range(9):
            for i in range(j + 1):
                v = int(round(arr[s9(i, j)] * S_int))
                M[i, j] = M[j, i] = v
        return M

    def pack_tri9(M):
        return [int(M[i, j]) for j in range(9) for i in range(j + 1)]

    blocks = []
    min_eig_all = 1e18
    for bp, ((a0, a1), (b0, b1)) in enumerate(BIPS):
        base = 3 + 180 * bp
        A = unpack_sym9_int(sx[base:base + 45])
        B = unpack_sym9_int(sx[base + 45:base + 90])
        Q1 = unpack_sym9_int(sx[base + 90:base + 135])
        Q2 = unpack_sym9_int(sx[base + 135:base + 180])
        M_bp = np.zeros((9, 9), dtype=int)
        Tcur = Ts_i[bp]
        for i0, i1, i2, i3 in np.ndindex(3, 3, 3, 3):
            tup = (i0, i1, i2, i3)
            M_bp[3 * tup[a0] + tup[a1], 3 * tup[b0] + tup[b1]] = Tcur[tup]
        big = np.block([[A, -M_bp], [-M_bp.T, B]])
        P1 = ts_i[bp] * np.eye(9, dtype=int) - A - pt2(Q1)
        P2 = ts_i[bp] * np.eye(9, dtype=int) - B - pt2(Q2)
        for mat in (big, Q1, Q2, P1, P2):
            ev = float(np.min(np.linalg.eigvalsh(mat.astype(float))))
            min_eig_all = min(min_eig_all, ev)
        blocks.append({
            "t": ts_i[bp],
            "A": pack_tri9(A),
            "B": pack_tri9(B),
            "Q1": pack_tri9(Q1),
            "Q2": pack_tri9(Q2),
        })
    assert min_eig_all > 1.0, f"rounding lost SPD for {(wa,wb,wc)}: min_eig_int={min_eig_all}"
    print(f"OK w=({wa},{wb},{wc}) <= {target_num}/{target_den} ({target:.6f}): eps={eps:.3e}, S={S_int}, min_eig_int={min_eig_all:.1f}")
    return {
        "w": [wa, wb, wc],
        "rhs_num": target_num,
        "rhs_den": target_den,
        "scale": S_int,
        "T2": [int(x) for x in T2_i],
        "T3": [int(x) for x in T3_i],
        "blocks": blocks,
    }

def main():
    # Exact cuts (1,0,0)<=1, (1,1,0)<=1, (1,1,1)<=4/3, (2,1,1)<=2 are proved by 4-line zero-slack SOS!
    # These 7 strict-SPD 18x18 PPT cuts sharpen alpha=3/5 -> alpha=17/25 (EXACT RHS 1!),
    # plus alpha=11/16 <= 10005/10000 and alpha=1 <= 3202/2700!
    specs = [
        (3, 2, 2, 16001, 5000, 200),      # exact limit 16/5 = 3.2
        (3, 3, 2, 18001, 5000, 200),      # exact limit 18/5 = 3.6
        (5, 4, 4, 6401, 1100, 500),       # exact limit 64/11 = 5.81818
        (5, 5, 4, 2501, 400, 500),        # exact limit 25/4 = 6.25
        (3, 2, 1, 3001, 1000, 500),       # exact limit 3
        (10, 10, 9, 4001, 310, 2000),     # exact limit 400/31 = 12.903226
        (10, 9, 9, 3241, 260, 2000),      # exact limit 4*81/(36-10) = 324/26 = 162/13 = 12.461538
    ]
    certs = [solve_strict_center(*sp_row) for sp_row in specs]
    out_p = os.path.join(os.path.dirname(os.path.abspath(__file__)), "cert_ppt18_cuts.json")
    with open(out_p, "w", encoding="utf-8") as f:
        json.dump({"cuts": certs}, f, separators=(",", ":"))
    print(f"Wrote {out_p} ({os.path.getsize(out_p)} bytes)")

if __name__ == "__main__":
    main()
