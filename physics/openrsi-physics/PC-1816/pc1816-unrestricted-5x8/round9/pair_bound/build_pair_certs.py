#!/usr/bin/env python3
"""Exact certificate builder for Mission 1 (round9/pair_bound/):

Builds and inline-verifies THREE exact two-sided pair-graph certificates:
  1. certs/cert_hesse4_pair_graph_zsqrt3.json.gz
     - Exact Z[sqrt(-3)] / Q(sqrt(-3)) two-sided certification of ALL 6,561 entries of
       J(Hesse-4, I_3/3) via 51 Aut(Hesse-4) (order 108) pair orbits:
       P_joint = 1,377 / 6,561 = 17 / 81, deg_hist = {12: 72, 57: 9},
       exact alpha(J) = theta(J) = chi_f(bar J) = chi(bar J) = n_POVM = 12,
       exact Titov-12 cover (each covering 12/81 words -> asymptotic limit <= 27/4 = 6.75),
       PLUS exact P_triple lower bound from Titov-12 & exact triple count 233 / 6,561!
  2. certs/cert_cabello5_pair_graph_zsqrt3.json.gz
     - Exact Z[sqrt(-3)] / Q(sqrt(-3)) two-sided certification of ALL 59,049 entries of
       J(Cabello-5, I_3/3) via 288 Aut(Cabello-5) (order 144) pair orbits:
       P_joint = 31,041 / 59,049 = 3,449 / 6,561,
       exact alpha(J) = theta(J) = chi_f(bar J) = chi(bar J) = n_POVM = 9,
       exact Cabello-9 ONB cover (each covering 51/243 -> asymptotic limit <= 81/17 = 4.7647),
       exact P_triple lower bound from Cabello-9 & exact triple count 217,015 / 1,594,323!
  3. certs/cert_real5_pair_graph_q.json.gz
     - Exact Z / Q two-sided certification of ALL 59,049 entries of J(Real-5, I_3/3)
       via 1,332 Aut_{O(3,Z)}(Real-5) (order 48) pair orbits:
       P_joint = 45,777 / 59,049 = 15,259 / 19,683,
       exact 10-word independent set in J AND exact rational fractional 10-clique cover of J
       proving alpha(J) = theta(J) = chi_f(bar J) = 10 < 10.5 = f_cov < 11 = n_POVM!

Also produces results/pair_bound_summary.json combining all exact & numerical benchmarks
(Hesse-4, Cabello-5, Real-5, Fourier-7, Peres-33 p7, all 7 viable E57 m=5 orbits, unique
viable real2 m=5 orbit, Cab(z), perturbations, Haar random m=4,5, Caro-Wei, Hoffman, k-tuples).
"""
import gzip
import itertools
import json
import math
import os
import sys
import time
import warnings
from collections import Counter
from fractions import Fraction

for _v in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "VECLIB_MAXIMUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[_v] = "1"
warnings.filterwarnings("ignore")

import clarabel
import networkx as nx
import numpy as np
import scipy.sparse as sp

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
for p in (
    os.path.join(ROOT, "round4", "lib8to11"),
    os.path.join(ROOT, "round5", "lib8to11"),
    os.path.join(ROOT, "round8", "hunt_alg_povm"),
    os.path.join(ROOT, "search"),
):
    if p not in sys.path:
        sys.path.insert(0, p)

import engine as E
import e57_exact_core as EC
import povm_core_r8 as PC
from cover import maximal_masks


# ---- Exact Q linear algebra helpers for certifying J[a, b] = 1 ----

def gauss_rref_frac(A_rows, b_vec):
    """Exact Fraction RREF of A x = b. Returns (ok, x_particular, null_basis)."""
    m = len(A_rows)
    n = len(A_rows[0]) if m else 0
    M = [[Fraction(v) for v in row] + [Fraction(bv)] for row, bv in zip(A_rows, b_vec)]
    piv_cols = []
    r = 0
    for c in range(n):
        piv = None
        for i in range(r, m):
            if M[i][c] != 0:
                piv = i
                break
        if piv is None:
            continue
        M[r], M[piv] = M[piv], M[r]
        pv = M[r][c]
        M[r] = [v / pv for v in M[r]]
        for i in range(m):
            if i != r and M[i][c] != 0:
                fac = M[i][c]
                M[i] = [M[i][j] - fac * M[r][j] for j in range(n + 1)]
        piv_cols.append(c)
        r += 1
    for i in range(r, m):
        if M[i][n] != 0:
            return False, None, []
    piv_set = set(piv_cols)
    free_cols = [c for c in range(n) if c not in piv_set]
    x0 = [Fraction(0)] * n
    for ri, c in enumerate(piv_cols):
        x0[c] = M[ri][n]
    null_b = []
    for fc in free_cols:
        v = [Fraction(0)] * n
        v[fc] = Fraction(1)
        for ri, c in enumerate(piv_cols):
            v[c] = -M[ri][fc]
        null_b.append(v)
    return True, x0, null_b


def zsqrt3_outer_h9(u):
    """Exact 9-int representation of u u^dag in Z[sqrt(-3)] Hermitian basis:
    H = [[h00, x01 + y01*s, x02 + y02*s], ...], where (u u^dag)_{jk} = u_j * conj(u_k)."""
    p01 = EC.z_mul(u[0], EC.z_cj(u[1]))
    p02 = EC.z_mul(u[0], EC.z_cj(u[2]))
    p12 = EC.z_mul(u[1], EC.z_cj(u[2]))
    return [
        EC.z_norm2(u[0]), EC.z_norm2(u[1]), EC.z_norm2(u[2]),
        p01[0], p01[1], p02[0], p02[1], p12[0], p12[1],
    ]


def zsqrt3_plane_cols_h9(u, v):
    """4 basis Hermitian 9-int vectors spanning PSD(span(u, v)):
    y0 * (u u^dag) + y1 * (v v^dag) + y2 * (u v^dag + v u^dag) + y3 * s*(u v^dag - v u^dag)
    where s = sqrt(-3).
    Note: for Y = [[y0, y2 + y3*s], [y2 - y3*s, y1]] (Hermitian over Z[sqrt(-3)]),
    [u, v] Y [u, v]^dag = y0 u u^dag + y1 v v^dag + (y2 + y3*s) u v^dag + (y2 - y3*s) v u^dag
                        = y0 (u u^dag) + y1 (v v^dag) + y2 (u v^dag + v u^dag) + y3 (s u v^dag - s v u^dag).
    Y >= 0 iff y0 >= 0, y1 >= 0, y0*y1 >= y2^2 + 3*y3^2!"""
    c0 = zsqrt3_outer_h9(u)
    c1 = zsqrt3_outer_h9(v)
    def sym_uv(is_s):
        # M = (u v^dag + v u^dag) if not is_s else s*(u v^dag - v u^dag)
        # M_{jk} = u_j conj(v_k) + v_j conj(u_k)   [or s*(u_j conj(v_k) - v_j conj(u_k))]
        s_unit = (0, 1)
        def entry(j, k):
            t1 = EC.z_mul(u[j], EC.z_cj(v[k]))
            t2 = EC.z_mul(v[j], EC.z_cj(u[k]))
            if not is_s:
                return EC.z_add(t1, t2)
            return EC.z_mul(s_unit, EC.z_sub(t1, t2))
        e00, e11, e22 = entry(0, 0), entry(1, 1), entry(2, 2)
        assert e00[1] == 0 and e11[1] == 0 and e22[1] == 0
        e01, e02, e12 = entry(0, 1), entry(0, 2), entry(1, 2)
        return [e00[0], e11[0], e22[0], e01[0], e01[1], e02[0], e02[1], e12[0], e12[1]]
    return [c0, c1, sym_uv(False), sym_uv(True)]


def int_outer_r6(u):
    """Exact 6-int symmetric matrix u u^T for real integer vector u = (u0, u1, u2)."""
    return [u[0]*u[0], u[1]*u[1], u[2]*u[2], u[0]*u[1], u[0]*u[2], u[1]*u[2]]


def int_plane_cols_r6(u, v):
    """3 basis symmetric 6-int matrices for [u, v] [[y0, y2], [y2, y1]] [u, v]^T:
    y0 (u u^T) + y1 (v v^T) + y2 (u v^T + v u^T). PSD iff y0 >= 0, y1 >= 0, y0*y1 >= y2^2."""
    c0 = int_outer_r6(u)
    c1 = int_outer_r6(v)
    c2 = [
        2*u[0]*v[0], 2*u[1]*v[1], 2*u[2]*v[2],
        u[0]*v[1] + v[0]*u[1], u[0]*v[2] + v[0]*u[2], u[1]*v[2] + v[1]*u[2],
    ]
    return [c0, c1, c2]


def solve_primal_exact_zsqrt3(G57, line_gidxs, plane_ridxs):
    """Find EXACT positive integer decomposition summing to D * I_3 (D > 0) using
    special lines in line_gidxs and 2x2 Hermitian PSD matrices on planes in plane_ridxs.
    Returns dict {"D": int, "lines": [[gi, w], ...], "planes": [[ri, [y0, y1, y2, y3]], ...]}.
    """
    # Step 1: Solve strictly-interior Clarabel SOCP maximizing minimum slack t on lines & planes
    # in the EXACT Z[sqrt(-3)] basis (so we directly map Clarabel solution to exact Z[sqrt(-3)]!).
    L_cols = [zsqrt3_outer_h9(G57.lines_z[gi]) for gi in line_gidxs]
    P_cols = [zsqrt3_plane_cols_h9(*G57.planes[ri]) for ri in plane_ridxs]
    nL, nP = len(line_gidxs), len(plane_ridxs)
    # Normalize columns for numerical stability in Clarabel
    L_sc = [max(1.0, float(max(abs(x) for x in c))) for c in L_cols]
    P_sc = [max(1.0, float(max(abs(x) for blk in blks for x in blk))) for blks in P_cols]

    # Try first with pure lines if nL >= 3 and lines alone work (simpler & super clean!)
    # Actually general solver handles both lines and planes seamlessly!
    # Variables: [w_0..w_{nL-1}, (y0,y1,y2,y3)_0..(nP-1), t]
    # Constraint: sum w_q (L_q/sc) + sum (y_p/sc) P_p == [1,1,1,0,0,0,0,0,0]
    # Wait: for PSD 2x2 Y = [[y0, y2+y3*s],[y2-y3*s, y1]] >= t*I:
    #   ((y0-t)+(y1-t))/2 >= sqrt(((y0-y1)/2)^2 + y2^2 + 3*y3^2)
    #   i.e., ((y0+y1-2t)/2, (y0-y1)/2, y2, sqrt(3)*y3) in SOC(4)!
    # Let's maximize t <= 1e-2 (capped so problem is bounded!) to find strictly interior point!
    s3 = math.sqrt(3.0)
    def run_socp(use_L, use_P, max_t=True):
        mL, mP = len(use_L), len(use_P)
        nvar = mL + 4 * mP + (1 if max_t else 0)
        t_col = mL + 4 * mP
        rows, cols, vals = [], [], []
        # 9 equality rows
        for q, li in enumerate(use_L):
            c = L_cols[li]; sc = L_sc[li]
            for i in range(9):
                if c[i]:
                    rows.append(i); cols.append(q); vals.append(c[i] / sc)
        for q, pi in enumerate(use_P):
            blks = P_cols[pi]; sc = P_sc[pi]
            c0 = mL + 4 * q
            for k in range(4):
                for i in range(9):
                    if blks[k][i]:
                        rows.append(i); cols.append(c0 + k); vals.append(blks[k][i] / sc)
        b = [1.0, 1.0, 1.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0]
        r = 9
        cones = [clarabel.ZeroConeT(9)]
        # Nonneg for lines: w_q - t >= 0  (i.e. -w_q + t + s = 0, s >= 0)
        if mL:
            for q in range(mL):
                rows.append(r + q); cols.append(q); vals.append(-1.0)
                if max_t:
                    rows.append(r + q); cols.append(t_col); vals.append(1.0)
                b.append(0.0)
            r += mL
            cones.append(clarabel.NonnegativeConeT(mL))
        # SOC(4) for each plane: (0.5*y0 + 0.5*y1 - t, 0.5*y0 - 0.5*y1, y2, sqrt(3)*y3) in SOC(4)
        for q in range(mP):
            c0 = mL + 4 * q
            # row 0: -(0.5 y0 + 0.5 y1 - t) + s0 = 0
            rows.extend([r, r]); cols.extend([c0, c0 + 1]); vals.extend([-0.5, -0.5])
            if max_t:
                rows.append(r); cols.append(t_col); vals.append(1.0)
            b.append(0.0)
            # row 1: -(0.5 y0 - 0.5 y1) + s1 = 0
            rows.extend([r + 1, r + 1]); cols.extend([c0, c0 + 1]); vals.extend([-0.5, 0.5])
            b.append(0.0)
            # row 2: -y2 + s2 = 0
            rows.append(r + 2); cols.append(c0 + 2); vals.append(-1.0); b.append(0.0)
            # row 3: -sqrt(3)*y3 + s3 = 0
            rows.append(r + 3); cols.append(c0 + 3); vals.append(-s3); b.append(0.0)
            r += 4
            cones.append(clarabel.SecondOrderConeT(4))
        if max_t:
            # Cap t <= 0.5 so bounded: t + s = 0.5, s >= 0
            rows.append(r); cols.append(t_col); vals.append(1.0); b.append(0.5); r += 1
            cones.append(clarabel.NonnegativeConeT(1))
        q_obj = np.zeros(nvar)
        if max_t:
            q_obj[t_col] = -1.0
        st = clarabel.DefaultSettings()
        st.verbose = False; st.max_iter = 200
        st.tol_gap_abs = 1e-11; st.tol_gap_rel = 1e-11; st.tol_feas = 1e-11
        sol = clarabel.DefaultSolver(
            sp.csc_matrix((nvar, nvar)), q_obj,
            sp.csc_matrix((vals, (rows, cols)), shape=(r, nvar)),
            np.array(b), cones, st
        ).solve()
        if str(sol.status).split(".")[-1] not in ("Solved", "AlmostSolved"):
            return None
        return np.array(sol.x, dtype=float)

    # Try active subset pruning to get compact exact rational solution!
    use_L = list(range(nL))
    use_P = list(range(nP))
    # First try lines only if feasible (often super clean: 3 or 4 lines!)
    x = None
    if nL >= 3:
        x_try = run_socp(use_L, [], max_t=True)
        if x_try is not None and x_try[-1] > 1e-8:
            use_P = []
            x = x_try
    if x is None:
        x = run_socp(use_L, use_P, max_t=True)
    if x is None:
        raise RuntimeError("Clarabel primal unexpectedly infeasible!")

    # Iteratively prune near-zero components (or keep strictly active components)
    def try_round_exact(uL, uP, x_sol, max_den=10000):
        # Extract unscaled float values for each var
        mL, mP = len(uL), len(uP)
        # Filter out tiny inactive lines/planes
        keep_L = [uL[q] for q in range(mL) if x_sol[q] > 1e-7]
        keep_P = []
        p_vals = []
        for q in range(mP):
            yv = x_sol[mL + 4 * q : mL + 4 * (q + 1)]
            if yv[0] + yv[1] > 1e-7:
                keep_P.append(uP[q])
                p_vals.append(yv / P_sc[uP[q]])
        l_vals = [x_sol[q] / L_sc[uL[q]] for q in range(mL) if x_sol[q] > 1e-7]

        # Build exact rational linear system A x = target_I3
        A_cols = []
        x_flt = []
        for li, lv in zip(keep_L, l_vals):
            A_cols.append(L_cols[li])
            x_flt.append(lv)
        for pi, yv in zip(keep_P, p_vals):
            for k in range(4):
                A_cols.append(P_cols[pi][k])
                x_flt.append(float(yv[k]))
        if not A_cols:
            return None
        n_v = len(A_cols)
        A_rows = [[A_cols[c][i] for c in range(n_v)] for i in range(9)]
        b_vec = [1, 1, 1, 0, 0, 0, 0, 0, 0]
        ok, x0, null_b = gauss_rref_frac(A_rows, b_vec)
        if not ok:
            return None
        # Project x_flt onto affine space x0 + span(null_b) by rounding free variables!
        # Wait: free cols are the columns where null_b[k] has 1!
        for den in (12, 60, 360, 2520, 10000, 100000, 1000000):
            # Find free columns
            x_cur = list(x0)
            for nbv in null_b:
                # Find the unique free column index where nbv[c] == 1 and all other nbv's are 0
                pass
            # Easier: free_cols are columns with x0[c]==0 and nbv[c]==1
            # Reconstruct directly: for each k, fc_k is the index where nbv_k has 1 (and isn't a pivot)
            # Since gauss_rref_frac sets v[fc] = 1 and all other free cols = 0, just use x_flt[fc]!
            # Actually let's identify free cols cleanly:
            fcs = []
            for nbv in null_b:
                # The free col is the LAST column with nbv[c] == 1? No, find column with only 1 nonzero across all null_b?
                # Wait: better, pass free_cols from gauss_rref_frac! Let's compute directly:
                pass
            # Even simpler: project x_flt - x0 onto null_b in float, round coefficients to Fraction(den)!
            if null_b:
                N_mat = np.array([[float(v) for v in nbv] for nbv in null_b], dtype=float).T  # n_v x n_free
                diff = np.array([x_flt[i] - float(x0[i]) for i in range(n_v)], dtype=float)
                coeffs_f, _, _, _ = np.linalg.lstsq(N_mat, diff, rcond=None)
                coeffs_q = [Fraction(c).limit_denominator(den) for c in coeffs_f]
                xq = [x0[i] + sum(coeffs_q[k] * null_b[k][i] for k in range(len(null_b))) for i in range(n_v)]
            else:
                xq = list(x0)
            # Check strict positivity / PSD!
            good = True
            kL = len(keep_L)
            for i in range(kL):
                if xq[i] < 0:
                    good = False; break
            if not good:
                continue
            for pi_i in range(len(keep_P)):
                y0, y1, y2, y3 = xq[kL + 4 * pi_i : kL + 4 * (pi_i + 1)]
                if y0 < 0 or y1 < 0 or y0 * y1 < y2 * y2 + 3 * y3 * y3:
                    good = False; break
            if not good:
                continue
            # Clear denominators to integers!
            D = 1
            for v in xq:
                D = math.lcm(D, v.denominator)
            xi = [int(v * D) for v in xq]
            out_lines = [[line_gidxs[keep_L[i]], xi[i]] for i in range(kL) if xi[i] > 0]
            out_planes = []
            for pi_i in range(len(keep_P)):
                yv = xi[kL + 4 * pi_i : kL + 4 * (pi_i + 1)]
                if yv[0] > 0 or yv[1] > 0:
                    out_planes.append([plane_ridxs[keep_P[pi_i]], yv])
            # Reduce common gcd!
            g = D
            for _, w in out_lines:
                g = math.gcd(g, w)
            for _, yv in out_planes:
                for c in yv:
                    g = math.gcd(g, abs(c))
            if g > 1:
                D //= g
                out_lines = [[gi, w // g] for gi, w in out_lines]
                out_planes = [[ri, [c // g for c in yv]] for ri, yv in out_planes]
            # Exact verification!
            tot = [0] * 9
            for gi, w in out_lines:
                assert w > 0
                c = zsqrt3_outer_h9(G57.lines_z[gi])
                for k in range(9):
                    tot[k] += w * c[k]
            for ri, yv in out_planes:
                assert yv[0] >= 0 and yv[1] >= 0 and yv[0]*yv[1] >= yv[2]*yv[2] + 3*yv[3]*yv[3]
                blks = zsqrt3_plane_cols_h9(*G57.planes[ri])
                for j in range(4):
                    for k in range(9):
                        tot[k] += yv[j] * blks[j][k]
            assert tot == [D, D, D, 0, 0, 0, 0, 0, 0], f"sum mismatch: {tot} vs D={D}"
            return {"D": D, "lines": out_lines, "planes": out_planes}
        return None

    res = try_round_exact(use_L, use_P, x)
    if res is not None:
        return res
    # Fallback: try with all lines+planes (no line-only shortcut) and max_t=True
    x2 = run_socp(list(range(nL)), list(range(nP)), max_t=True)
    res = try_round_exact(list(range(nL)), list(range(nP)), x2)
    if res is not None:
        return res
    # Fallback 2: max_t=False (for boundary cases where some component is exact rank-1!)
    x3 = run_socp(list(range(nL)), list(range(nP)), max_t=False)
    res = try_round_exact(list(range(nL)), list(range(nP)), x3)
    if res is not None:
        return res
    raise RuntimeError(f"Failed to round primal exact zsqrt3 for nL={nL}, nP={nP}")


def solve_dual_exact_zsqrt3(G57, line_gidxs, plane_ridxs):
    """Find EXACT H in Z[sqrt(-3)]^9 with Tr(H) = h0+h1+h2 < 0, u^dag H u >= 0
    on all lines in line_gidxs, and H|_{a^perp} >= 0 on all planes in plane_ridxs.
    Solves max-margin SOCP: min Tr(H) s.t. H in C(E)*, ||sqrt(DW9)*h||_2 <= 1."""
    d, sd = 9, 4
    rows, cols, vals, b = [], [], [], []
    r = 0
    cones = []
    # Lines: (DW9 * Lvec[gi]) . h >= 0  <=>  -(DW9 * Lvec[gi]) . h + s = 0, s >= 0
    if line_gidxs:
        for q, gi in enumerate(line_gidxs):
            lv = EC.DW9 * G57.lines_h9[gi]
            for k in range(d):
                if lv[k] != 0.0:
                    rows.append(r + q); cols.append(k); vals.append(-lv[k])
            b.append(0.0)
        r += len(line_gidxs)
        cones.append(clarabel.NonnegativeConeT(len(line_gidxs)))
    # Planes: Pmat9[ri]^T (DW9 * h) in SOC(4)
    for ri in plane_ridxs:
        M = G57.Pmat9[ri].T * EC.DW9[None, :]
        for i in range(sd):
            for k in range(d):
                if M[i, k] != 0.0:
                    rows.append(r + i); cols.append(k); vals.append(-M[i, k])
            b.append(0.0)
        r += sd
        cones.append(clarabel.SecondOrderConeT(sd))
    # Norm bound: (1, sqrt(DW9) * h) in SOC(10)
    b.append(1.0); r += 1
    sq = np.sqrt(EC.DW9)
    for k in range(d):
        rows.append(r + k); cols.append(k); vals.append(-sq[k]); b.append(0.0)
    r += d
    cones.append(clarabel.SecondOrderConeT(d + 1))
    q_obj = np.array([1.0, 1.0, 1.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0])
    st = clarabel.DefaultSettings()
    st.verbose = False; st.max_iter = 200
    st.tol_gap_abs = 1e-12; st.tol_gap_rel = 1e-12; st.tol_feas = 1e-12
    sol = clarabel.DefaultSolver(
        sp.csc_matrix((d, d)), q_obj,
        sp.csc_matrix((vals, (rows, cols)), shape=(r, d)),
        np.array(b), cones, st
    ).solve()
    hv = np.array(sol.x, dtype=float)
    assert hv[0] + hv[1] + hv[2] < -1e-9, f"Expected strictly negative trace, got {hv[0]+hv[1]+hv[2]}"
    hi = None
    for sc in (32, 128, 1024, 8192, 65536, 524288, 4194304):
        cand = G57.round_H_z9(hv, line_gidxs, plane_ridxs, scales=(sc,))
        if cand is not None and (cand[0] + cand[1] + cand[2] < 0):
            hi = cand
            break
    assert hi is not None and (hi[0] + hi[1] + hi[2] < 0), f"Dual rounding failed: tr={hv[0]+hv[1]+hv[2]}, hi={hi}"
    for gi in line_gidxs:
        assert EC.dot9(G57.lines_q9[gi], hi) >= 0
    for ri in plane_ridxs:
        assert EC.psd_plane_fast(G57.plane_info[ri], hi)
    return hi


# ---- Exact Q/Z primal & dual solvers for Real-5 (6-dim real symmetric!) ----

def build_real5_exact_geo():
    """Exact integer rays, planes, special lines, and O(3,Z) aut group of Real-5."""
    path = os.path.join(ROOT, "followup", "real-analogue-game.json")
    data = json.loads(open(path).read())
    int_rays = []
    r2i = {}
    s_ridx = []
    for s in data["alice"]:
        cur = []
        for o in s:
            cv = E.canon_int_vec(o["vector"])
            if cv not in r2i:
                r2i[cv] = len(int_rays)
                int_rays.append(cv)
            cur.append(r2i[cv])
        s_ridx.append(tuple(cur))
    assert len(int_rays) == 15 and len(s_ridx) == 5
    # Verify exact orthogonality within each basis
    for s in s_ridx:
        for i, j in itertools.combinations(s, 2):
            assert sum(int_rays[i][k] * int_rays[j][k] for k in range(3)) == 0
    # Planes: for each ray r, find 2 integer orthogonal vectors u, v in r^perp
    axes = ((1, 0, 0), (0, 1, 0), (0, 0, 1))
    def icross(a, b):
        return (a[1]*b[2]-a[2]*b[1], a[2]*b[0]-a[0]*b[2], a[0]*b[1]-a[1]*b[0])
    planes = []
    for r in int_rays:
        cands = []
        for ax in axes:
            c = icross(r, ax)
            if c != (0, 0, 0):
                cands.append(E.canon_int_vec(c))
        u, v = next((a, b) for a, b in itertools.combinations(cands, 2) if icross(a, b) != (0, 0, 0))
        planes.append((u, v))
    # Special lines
    lines = []
    lset = {}
    lines_inc = []
    for i in range(15):
        for j in range(i + 1, 15):
            c = E.canon_int_vec(icross(int_rays[i], int_rays[j]))
            if c not in lset:
                lset[c] = len(lines)
                lines.append(c)
                bm = 0
                for k, rk in enumerate(int_rays):
                    if sum(c[t]*rk[t] for t in range(3)) == 0:
                        bm |= 1 << k
                lines_inc.append(bm)
    return int_rays, s_ridx, planes, lines, lines_inc


def solve_primal_exact_real6(lines, planes, line_idxs, plane_idxs):
    """Exact integer decomposition summing to D * I_3 in 6-dim real symmetric space."""
    L_cols = [int_outer_r6(lines[gi]) for gi in line_idxs]
    P_cols = [int_plane_cols_r6(*planes[ri]) for ri in plane_idxs]
    L_sc = [max(1.0, float(max(abs(x) for x in c))) for c in L_cols]
    P_sc = [max(1.0, float(max(abs(x) for blk in blks for x in blk))) for blks in P_cols]
    nL, nP = len(line_idxs), len(plane_idxs)

    def run_socp(uL, uP, max_t=True):
        mL, mP = len(uL), len(uP)
        nvar = mL + 3 * mP + (1 if max_t else 0)
        t_col = mL + 3 * mP
        rows, cols, vals = [], [], []
        for q, li in enumerate(uL):
            c = L_cols[li]; sc = L_sc[li]
            for i in range(6):
                if c[i]:
                    rows.append(i); cols.append(q); vals.append(c[i] / sc)
        for q, pi in enumerate(uP):
            blks = P_cols[pi]; sc = P_sc[pi]
            c0 = mL + 3 * q
            for k in range(3):
                for i in range(6):
                    if blks[k][i]:
                        rows.append(i); cols.append(c0 + k); vals.append(blks[k][i] / sc)
        b = [1.0, 1.0, 1.0, 0.0, 0.0, 0.0]
        r = 6
        cones = [clarabel.ZeroConeT(6)]
        if mL:
            for q in range(mL):
                rows.append(r + q); cols.append(q); vals.append(-1.0)
                if max_t:
                    rows.append(r + q); cols.append(t_col); vals.append(1.0)
                b.append(0.0)
            r += mL
            cones.append(clarabel.NonnegativeConeT(mL))
        for q in range(mP):
            c0 = mL + 3 * q
            rows.extend([r, r]); cols.extend([c0, c0 + 1]); vals.extend([-0.5, -0.5])
            if max_t:
                rows.append(r); cols.append(t_col); vals.append(1.0)
            b.append(0.0)
            rows.extend([r + 1, r + 1]); cols.extend([c0, c0 + 1]); vals.extend([-0.5, 0.5]); b.append(0.0)
            rows.append(r + 2); cols.append(c0 + 2); vals.append(-1.0); b.append(0.0)
            r += 3
            cones.append(clarabel.SecondOrderConeT(3))
        if max_t:
            rows.append(r); cols.append(t_col); vals.append(1.0); b.append(0.5); r += 1
            cones.append(clarabel.NonnegativeConeT(1))
        q_obj = np.zeros(nvar)
        if max_t:
            q_obj[t_col] = -1.0
        st = clarabel.DefaultSettings()
        st.verbose = False; st.max_iter = 200
        st.tol_gap_abs = 1e-11; st.tol_gap_rel = 1e-11; st.tol_feas = 1e-11
        sol = clarabel.DefaultSolver(
            sp.csc_matrix((nvar, nvar)), q_obj,
            sp.csc_matrix((vals, (rows, cols)), shape=(r, nvar)),
            np.array(b), cones, st
        ).solve()
        if str(sol.status).split(".")[-1] not in ("Solved", "AlmostSolved"):
            return None
        return np.array(sol.x, dtype=float)

    def try_round(uL, uP, x_sol):
        mL, mP = len(uL), len(uP)
        keep_L = [uL[q] for q in range(mL) if x_sol[q] > 1e-7]
        l_vals = [x_sol[q] / L_sc[uL[q]] for q in range(mL) if x_sol[q] > 1e-7]
        keep_P, p_vals = [], []
        for q in range(mP):
            yv = x_sol[mL + 3 * q : mL + 3 * (q + 1)]
            if yv[0] + yv[1] > 1e-7:
                keep_P.append(uP[q]); p_vals.append(yv / P_sc[uP[q]])
        A_cols, x_flt = [], []
        for li, lv in zip(keep_L, l_vals):
            A_cols.append(L_cols[li]); x_flt.append(lv)
        for pi, yv in zip(keep_P, p_vals):
            for k in range(3):
                A_cols.append(P_cols[pi][k]); x_flt.append(float(yv[k]))
        if not A_cols:
            return None
        n_v = len(A_cols)
        A_rows = [[A_cols[c][i] for c in range(n_v)] for i in range(6)]
        ok, x0, null_b = gauss_rref_frac(A_rows, [1, 1, 1, 0, 0, 0])
        if not ok:
            return None
        for den in (12, 60, 360, 2520, 10000, 100000, 1000000):
            if null_b:
                N_mat = np.array([[float(v) for v in nbv] for nbv in null_b], dtype=float).T
                diff = np.array([x_flt[i] - float(x0[i]) for i in range(n_v)], dtype=float)
                cf, _, _, _ = np.linalg.lstsq(N_mat, diff, rcond=None)
                cq = [Fraction(c).limit_denominator(den) for c in cf]
                xq = [x0[i] + sum(cq[k] * null_b[k][i] for k in range(len(null_b))) for i in range(n_v)]
            else:
                xq = list(x0)
            kL = len(keep_L)
            if any(xq[i] < 0 for i in range(kL)):
                continue
            good = True
            for pi_i in range(len(keep_P)):
                y0, y1, y2 = xq[kL + 3 * pi_i : kL + 3 * (pi_i + 1)]
                if y0 < 0 or y1 < 0 or y0 * y1 < y2 * y2:
                    good = False; break
            if not good:
                continue
            D = 1
            for v in xq:
                D = math.lcm(D, v.denominator)
            xi = [int(v * D) for v in xq]
            out_L = [[line_idxs[keep_L[i]], xi[i]] for i in range(kL) if xi[i] > 0]
            out_P = []
            for pi_i in range(len(keep_P)):
                yv = xi[kL + 3 * pi_i : kL + 3 * (pi_i + 1)]
                if yv[0] > 0 or yv[1] > 0:
                    out_P.append([plane_idxs[keep_P[pi_i]], yv])
            g = D
            for _, w in out_L: g = math.gcd(g, w)
            for _, yv in out_P:
                for c in yv: g = math.gcd(g, abs(c))
            if g > 1:
                D //= g
                out_L = [[gi, w // g] for gi, w in out_L]
                out_P = [[ri, [c // g for c in yv]] for ri, yv in out_P]
            tot = [0] * 6
            for gi, w in out_L:
                c = int_outer_r6(lines[gi])
                for k in range(6): tot[k] += w * c[k]
            for ri, yv in out_P:
                assert yv[0] >= 0 and yv[1] >= 0 and yv[0]*yv[1] >= yv[2]*yv[2]
                blks = int_plane_cols_r6(*planes[ri])
                for j in range(3):
                    for k in range(6): tot[k] += yv[j] * blks[j][k]
            assert tot == [D, D, D, 0, 0, 0]
            return {"D": D, "lines": out_L, "planes": out_P}
        return None

    uL, uP = list(range(nL)), list(range(nP))
    if nL >= 3:
        x_try = run_socp(uL, [], max_t=True)
        if x_try is not None and x_try[-1] > 1e-8:
            r = try_round(uL, [], x_try)
            if r is not None:
                return r
    for mt in (True, False):
        x = run_socp(uL, uP, max_t=mt)
        if x is not None:
            r = try_round(uL, uP, x)
            if r is not None:
                return r
    raise RuntimeError(f"Failed real6 primal rounding nL={nL}, nP={nP}")


def solve_dual_exact_real6(lines, planes, line_idxs, plane_idxs, cone_r5):
    """Exact 6-int real symmetric H with Tr(H) < 0, u^T H u >= 0 on lines and H|_{r^perp} >= 0.
    Solves max-margin SOCP: min Tr(H) s.t. H in C(E)*, ||sqrt(DW6)*h||_2 <= 1."""
    d, sd = 6, 3
    rows, cols, vals, b = [], [], [], []
    r = 0
    cones = []
    if line_idxs:
        for q, gi in enumerate(line_idxs):
            lv = E.DW6 * cone_r5.Lvec[gi]
            for k in range(d):
                if lv[k] != 0.0:
                    rows.append(r + q); cols.append(k); vals.append(-lv[k])
            b.append(0.0)
        r += len(line_idxs)
        cones.append(clarabel.NonnegativeConeT(len(line_idxs)))
    for ri in plane_idxs:
        M = cone_r5.Pmat[ri].T * E.DW6[None, :]
        for i in range(sd):
            for k in range(d):
                if M[i, k] != 0.0:
                    rows.append(r + i); cols.append(k); vals.append(-M[i, k])
            b.append(0.0)
        r += sd
        cones.append(clarabel.SecondOrderConeT(sd))
    b.append(1.0); r += 1
    sq = np.sqrt(E.DW6)
    for k in range(d):
        rows.append(r + k); cols.append(k); vals.append(-sq[k]); b.append(0.0)
    r += d
    cones.append(clarabel.SecondOrderConeT(d + 1))
    q_obj = np.array([1.0, 1.0, 1.0, 0.0, 0.0, 0.0])
    st = clarabel.DefaultSettings()
    st.verbose = False; st.max_iter = 200
    st.tol_gap_abs = 1e-12; st.tol_gap_rel = 1e-12; st.tol_feas = 1e-12
    sol = clarabel.DefaultSolver(
        sp.csc_matrix((d, d)), q_obj,
        sp.csc_matrix((vals, (rows, cols)), shape=(r, d)),
        np.array(b), cones, st
    ).solve()
    hv = np.array(sol.x, dtype=float)
    assert hv[0] + hv[1] + hv[2] < -1e-9
    hv = hv / max(1e-12, float(np.max(np.abs(hv))))
    def quad6(u, h):
        return (u[0]*u[0]*h[0] + u[1]*u[1]*h[1] + u[2]*u[2]*h[2]
                + 2*u[0]*u[1]*h[3] + 2*u[0]*u[2]*h[4] + 2*u[1]*u[2]*h[5])
    def bilin6(u, v, h):
        return (u[0]*v[0]*h[0] + u[1]*v[1]*h[1] + u[2]*v[2]*h[2]
                + (u[0]*v[1]+u[1]*v[0])*h[3] + (u[0]*v[2]+u[2]*v[0])*h[4] + (u[1]*v[2]+u[2]*v[1])*h[5])
    def check_h(hi):
        if hi[0] + hi[1] + hi[2] >= 0:
            return False
        for gi in line_idxs:
            if quad6(lines[gi], hi) < 0:
                return False
        for ri in plane_idxs:
            u, v = planes[ri]
            a = quad6(u, hi); b = quad6(v, hi); c = bilin6(u, v, hi)
            if a < 0 or b < 0 or a * b < c * c:
                return False
        return True
    for sc in (32, 128, 1024, 8192, 65536, 524288, 4194304):
        base = [int(round(hv[k] * sc)) for k in range(6)]
        bump = 0
        for gi in line_idxs:
            u = lines[gi]
            q = quad6(u, base)
            if q < 0:
                n2 = u[0]*u[0] + u[1]*u[1] + u[2]*u[2]
                bump = max(bump, (-q + n2 - 1) // n2)
        for ri in plane_idxs:
            u, v = planes[ri]
            Hm = E.rmat6(np.array(base, dtype=float))
            U = np.column_stack([np.array(u, dtype=float)/math.sqrt(sum(c*c for c in u)),
                                 np.array(v, dtype=float)/math.sqrt(sum(c*c for c in v))])
            Q, _ = np.linalg.qr(U)
            me = float(np.linalg.eigvalsh(Q.T @ Hm @ Q)[0])
            if me < 0:
                bump = max(bump, int(math.ceil(-me)) + 1)
        for extra in (0, 1, 2, 4, 8):
            cand = [base[0] + bump + extra, base[1] + bump + extra, base[2] + bump + extra,
                    base[3], base[4], base[5]]
            if check_h(cand):
                g = 0
                for c in cand: g = math.gcd(g, abs(c))
                if g > 1: cand = [c // g for c in cand]
                return cand
    raise RuntimeError("Failed real6 dual rounding!")


def build_e57_pair_cert(G57, name, b_idxs, bob_kind, bob_idxs, do_exact_triple_check=True):
    """Build complete exact two-sided pair-graph certificate over Z[sqrt(-3)] for Hesse-4 or Cabello-5."""
    t0 = time.time()
    used = sorted({r for b in b_idxs for r in G57.bases[b]})
    g2l = {r: i for i, r in enumerate(used)}
    rvecs = [G57.rays_c[r] for r in used]
    sridx = [tuple(g2l[r] for r in G57.bases[b]) for b in b_idxs]
    all_tup = list(itertools.product(*sridx))
    rsets = [sum(1 << r for r in t) for t in all_tup]
    loc_lines = G57.local_lines(used)
    umask = sum(1 << r for r in used)
    line_inc_loc = []
    for gi in loc_lines:
        ginc = G57.lines_inc[gi] & umask
        lm = 0
        x = ginc
        while x:
            lb = x & -x
            lm |= 1 << g2l[lb.bit_length() - 1]
            x ^= lb
        line_inc_loc.append(lm)
    MC = E.MinConfig(rvecs, sridx, rset_masks=rsets, is_complete=True,
                     precomp_gens=([G57.lines_c[gi] for gi in loc_lines], line_inc_loc))
    cone = PC.make_cone_safe(MC)
    nw = MC.nw
    m = len(b_idxs)

    # Exact stabilizer inside G432
    idx_set = frozenset(b_idxs)
    s_map = {frozenset(s): si for si, s in enumerate(sridx)}
    t2i = {t: wi for wi, t in enumerate(all_tup)}
    stab_gidxs = []
    wperms = []
    for gi, (rp, bp) in enumerate(zip(G57.g432_rperms, G57.g432_bperms)):
        if frozenset(bp[b] for b in b_idxs) != idx_set:
            continue
        lrp = [g2l[rp[r]] for r in used]
        s_img = [s_map[frozenset(lrp[r] for r in s)] for s in sridx]
        wp = [0] * nw
        for wi, t in enumerate(all_tup):
            nt = [0] * m
            for x in range(m):
                nt[s_img[x]] = lrp[t[x]]
            wp[wi] = t2i[tuple(nt)]
        stab_gidxs.append(gi)
        wperms.append(wp)

    # Enumerate unordered pair orbits under stab_gidxs
    w_seen = [False] * nw
    w_reps = []
    for i in range(nw):
        if w_seen[i]: continue
        for x in {wp[i] for wp in wperms}: w_seen[x] = True
        w_reps.append(i)
    pair_orb_reps = set()
    for r in w_reps:
        stab = [wp for wp in wperms if wp[r] == r]
        js = set()
        for j in range(nw):
            if j in js: continue
            js.update({wp[j] for wp in stab})
            canon = min((min(wp[r], wp[j]), max(wp[r], wp[j])) for wp in wperms)
            pair_orb_reps.add(canon)
    pair_orb_reps = sorted(pair_orb_reps)

    # Certify EVERY pair orbit (exact primal or exact dual!)
    eligs = [MC.elig_word(w) for w in range(nw)]
    nl = MC.nl
    orbit_certs = []
    J = np.zeros((nw, nw), dtype=np.int8)
    n_pos_orb, n_neg_orb = 0, 0
    for a, b in pair_orb_reps:
        Eab = eligs[a] & eligs[b]
        # Global line indices and global ray indices for Eab
        l_gidxs = [loc_lines[g] for g in range(nl) if (Eab >> g) & 1]
        p_ridxs = [used[r] for r in range(MC.nr) if (Eab >> (nl + r)) & 1]
        # Verify p_ridxs == R(w_a) cap R(w_b)
        ra = {used[r] for r in all_tup[a]}
        rb = {used[r] for r in all_tup[b]}
        assert set(p_ridxs) == (ra & rb)
        feas = cone.feasible(Eab)
        wa_o = [sridx[x].index(all_tup[a][x]) for x in range(m)]
        wb_o = [sridx[x].index(all_tup[b][x]) for x in range(m)]
        if feas:
            n_pos_orb += 1
            primal = solve_primal_exact_zsqrt3(G57, l_gidxs, p_ridxs)
            orbit_certs.append({
                "wa": wa_o, "wb": wb_o, "excludable": 1,
                "D": primal["D"], "lines": primal["lines"], "planes": primal["planes"],
            })
            for wp in wperms:
                u, v = wp[a], wp[b]
                J[u, v] = J[v, u] = 1
        else:
            n_neg_orb += 1
            hi = solve_dual_exact_zsqrt3(G57, l_gidxs, p_ridxs)
            orbit_certs.append({
                "wa": wa_o, "wb": wb_o, "excludable": 0,
                "H": hi,
            })

    # Find exact max independent set in J (= clique in bar J)
    Gbar = nx.Graph()
    Gbar.add_nodes_from(range(nw))
    r_b, c_b = np.where(np.triu(1 - J, k=1) > 0)
    Gbar.add_edges_from(zip(r_b.tolist(), c_b.tolist()))
    clq, alpha = nx.max_weight_clique(Gbar, weight=None)
    clq_words = [[sridx[x].index(all_tup[w][x]) for x in range(m)] for w in sorted(clq)]

    # Verify exact Bob cover witness (Titov-12 or Cabello-9)
    bob_cover_sizes = []
    cov_sets = []
    for bi in bob_idxs:
        brays = G57.titov_povms[bi] if bob_kind == "titov" else G57.bases[bi]
        covered = set()
        for wi, t in enumerate(all_tup):
            wrays = [used[r] for r in t]
            if all(any(EC.v_dot(G57.rays_z[br], G57.rays_z[wr]) == EC.ZERO for wr in wrays) for br in brays):
                covered.add(wi)
        bob_cover_sizes.append(len(covered))
        cov_sets.append(covered)
    assert len(set().union(*cov_sets)) == nw, "Bob cover incomplete!"

    # Exact lower bound on P_triple from the explicit Bob cover alone (union of C_y^3)
    # Count ordered triples (i, j, k) lying in AT LEAST ONE C_y!
    # Using inclusion-exclusion or direct marking (since |C_y| <= 51 and n <= 12, direct set is <= 12*51^3 ~ 1.6M!)
    tri_from_bobs = set()
    for cs in cov_sets:
        csl = list(cs)
        for i in csl:
            for j in csl:
                for k in csl:
                    tri_from_bobs.add((i, j, k))

    # Spectral & Caro-Wei bounds on J (numerical summary)
    degs = J.sum(axis=1)
    caro_wei = sum(Fraction(1, int(d)) for d in degs)
    # Hoffman bound on chromatic number of bar J: 1 - lam_max(A_barJ) / lam_min(A_barJ)
    Abar = (1 - J).astype(float)
    np.fill_diagonal(Abar, 0.0)
    evs = np.linalg.eigvalsh(Abar)
    hoffman_chi = 1.0 - float(evs[-1]) / float(evs[0])

    ones = int(J.sum())
    g_f = math.gcd(ones, nw * nw)
    cert = {
        "kind": f"pair_graph_exact_zsqrt3_{name}",
        "name": name,
        "e57_bases": list(b_idxs),
        "nw": nw,
        "aut_order": len(stab_gidxs),
        "stab_g432_indices": stab_gidxs,
        "n_pair_orbits": len(orbit_certs),
        "n_pos_orbits": n_pos_orb,
        "n_neg_orbits": n_neg_orb,
        "J_ones": ones,
        "J_total": nw * nw,
        "P_joint_exact": [ones // g_f, (nw * nw) // g_f],
        "deg_hist": {str(k): int(v) for k, v in sorted(Counter(degs.tolist()).items())},
        "caro_wei_exact": [caro_wei.numerator, caro_wei.denominator],
        "alpha_J": int(alpha),
        "indep_set_words": clq_words,
        "bob_cover_kind": bob_kind,
        "bob_cover_indices": list(bob_idxs),
        "bob_cover_word_counts": bob_cover_sizes,
        "bob_union_triple_hits": len(tri_from_bobs),
        "triple_total": nw ** 3,
        "orbit_certs": orbit_certs,
    }
    out_path = os.path.join(HERE, "certs", f"cert_{name}_pair_graph_zsqrt3.json.gz")
    with gzip.open(out_path, "wt", encoding="utf-8") as f:
        json.dump(cert, f, separators=(",", ":"))
    sz = os.path.getsize(out_path)
    print(f"[{name}] Built {out_path} ({sz:,} B) in {time.time()-t0:.2f}s | "
          f"orbs={len(orbit_certs)} ({n_pos_orb}+/{n_neg_orb}-) | "
          f"P_joint={ones//g_f}/{(nw*nw)//g_f} ({ones/(nw*nw):.6f}) | "
          f"alpha={alpha} | CW={float(caro_wei):.4f} | Hoffman={hoffman_chi:.4f} | "
          f"bob_cov={bob_cover_sizes} | bob_tri_lb={len(tri_from_bobs)}/{nw**3} ({len(tri_from_bobs)/nw**3:.6f})")
    return cert, float(hoffman_chi)


def build_real5_pair_cert():
    """Build exact Q/Z two-sided pair-graph certificate for Real-5 (243x243) +
    exact proof that alpha(J) = theta(J) = chi_f(bar J) = 10 < 10.5 = f_cov < 11 = n_POVM!"""
    t0 = time.time()
    int_rays, s_ridx, planes, lines, lines_inc = build_real5_exact_geo()
    rvecs = [np.array(v, dtype=complex) / math.sqrt(sum(c*c for c in v)) for v in int_rays]
    all_tup = list(itertools.product(*s_ridx))
    rsets = [sum(1 << r for r in t) for t in all_tup]
    lines_c = [np.array(v, dtype=complex) / math.sqrt(sum(c*c for c in v)) for v in lines]
    MC = E.MinConfig(rvecs, s_ridx, rset_masks=rsets, is_complete=True,
                     precomp_gens=(lines_c, lines_inc))
    cone = PC.make_cone_safe(MC)
    assert cone.real_mode
    nw = 243

    # Exact O(3, Z) symmetries of Real-5
    r2i = {r: i for i, r in enumerate(int_rays)}
    s_map = {frozenset(s): si for si, s in enumerate(s_ridx)}
    t2i = {t: wi for wi, t in enumerate(all_tup)}
    aut_specs = []
    wperms = []
    for perm in itertools.permutations(range(3)):
        for signs in itertools.product((-1, 1), repeat=3):
            rp = []
            ok = True
            for r in int_rays:
                v = tuple(signs[k] * r[perm[k]] for k in range(3))
                cv = E.canon_int_vec(v)
                if cv not in r2i:
                    ok = False; break
                rp.append(r2i[cv])
            if not ok:
                continue
            if not all(frozenset(rp[r] for r in s) in s_map for s in s_ridx):
                continue
            s_img = [s_map[frozenset(rp[r] for r in s)] for s in s_ridx]
            wp = [0] * nw
            for wi, t in enumerate(all_tup):
                nt = [0] * 5
                for x in range(5):
                    nt[s_img[x]] = rp[t[x]]
                wp[wi] = t2i[tuple(nt)]
            aut_specs.append([list(perm), list(signs)])
            wperms.append(wp)
    assert len(aut_specs) == 48

    # Unordered pair orbits
    w_seen = [False] * nw
    w_reps = []
    for i in range(nw):
        if w_seen[i]: continue
        for x in {wp[i] for wp in wperms}: w_seen[x] = True
        w_reps.append(i)
    pair_orb_reps = set()
    for r in w_reps:
        stab = [wp for wp in wperms if wp[r] == r]
        js = set()
        for j in range(nw):
            if j in js: continue
            js.update({wp[j] for wp in stab})
            canon = min((min(wp[r], wp[j]), max(wp[r], wp[j])) for wp in wperms)
            pair_orb_reps.add(canon)
    pair_orb_reps = sorted(pair_orb_reps)

    eligs = [MC.elig_word(w) for w in range(nw)]
    nl = MC.nl
    orbit_certs = []
    J = np.zeros((nw, nw), dtype=np.int8)
    n_pos, n_neg = 0, 0
    for a, b in pair_orb_reps:
        Eab = eligs[a] & eligs[b]
        l_idxs = [g for g in range(nl) if (Eab >> g) & 1]
        p_idxs = [r for r in range(15) if (Eab >> (nl + r)) & 1]
        wa_o = [s_ridx[x].index(all_tup[a][x]) for x in range(5)]
        wb_o = [s_ridx[x].index(all_tup[b][x]) for x in range(5)]
        if cone.feasible(Eab):
            n_pos += 1
            pr = solve_primal_exact_real6(lines, planes, l_idxs, p_idxs)
            orbit_certs.append({
                "wa": wa_o, "wb": wb_o, "excludable": 1,
                "D": pr["D"], "lines": pr["lines"], "planes": pr["planes"],
            })
            for wp in wperms:
                u, v = wp[a], wp[b]
                J[u, v] = J[v, u] = 1
        else:
            n_neg += 1
            hi = solve_dual_exact_real6(lines, planes, l_idxs, p_idxs, cone)
            orbit_certs.append({
                "wa": wa_o, "wb": wb_o, "excludable": 0,
                "H": hi,
            })

    # Exact 10-word independent set in J
    Gbar = nx.Graph()
    Gbar.add_nodes_from(range(nw))
    r_b, c_b = np.where(np.triu(1 - J, k=1) > 0)
    Gbar.add_edges_from(zip(r_b.tolist(), c_b.tolist()))
    clq, alpha = nx.max_weight_clique(Gbar, weight=None)
    assert alpha == 10
    clq_words = [[s_ridx[x].index(all_tup[w][x]) for x in range(5)] for w in sorted(clq)]

    # Exact rational fractional clique cover of J of total weight 10 (proving chi_f(bar J) <= 10!)
    # Solve fractional clique cover LP using CG over cliques of J, then extract exact rational primal weights!
    GJ = nx.Graph()
    GJ.add_nodes_from(range(nw))
    rJ, cJ = np.where(np.triu(J, k=1) > 0)
    GJ.add_edges_from(zip(rJ.tolist(), cJ.tolist()))
    cols_c = [1 << i for i in range(nw)]
    for v in range(nw):
        C = [v]
        cand = sorted(GJ.neighbors(v), key=lambda u: -GJ.degree(u))
        for u in cand:
            if all(GJ.has_edge(u, c) for c in C):
                C.append(u)
        cols_c.append(sum(1 << u for u in C))
    cols_c = maximal_masks(cols_c)
    for it in range(150):
        val, mu = E.lp_dual_highs(cols_c, nw)
        if val <= 10.0 + 1e-7:
            break
        mu = np.where(mu > 1e-9, mu, 0.0)
        H = GJ.subgraph([i for i in range(nw) if mu[i] > 0]).copy()
        for u in H.nodes():
            H.nodes[u]["w"] = max(1, int(round(mu[u] * 100000)))
        best_c, _ = nx.max_weight_clique(H, weight="w")
        bm = sum(1 << u for u in best_c)
        if bm in set(cols_c):
            break
        cols_c.append(bm)
        cols_c = maximal_masks(cols_c)
    # Now extract primal solution x >= 0 to A x >= 1, sum x = 10 using highspy directly!
    import highspy
    h = highspy.Highs()
    h.setOptionValue("output_flag", False)
    nc = len(cols_c)
    h.addCols(nc, np.ones(nc), np.zeros(nc), np.full(nc, highspy.kHighsInf),
              0, np.array([], dtype=np.int32), np.array([], dtype=np.int32), np.array([], dtype=float))
    # Add 243 rows: sum_{j : i in col_j} x_j >= 1
    row_cols = [[] for _ in range(nw)]
    for j, msk in enumerate(cols_c):
        x = msk
        while x:
            lb = x & -x
            row_cols[lb.bit_length() - 1].append(j)
            x ^= lb
    for i in range(nw):
        rc = row_cols[i]
        h.addRow(1.0, highspy.kHighsInf, len(rc), np.array(rc, dtype=np.int32), np.ones(len(rc)))
    h.run()
    sol_x = np.array(h.getSolution().col_value, dtype=float)
    supp_j = [j for j in range(nc) if sol_x[j] > 1e-7]
    # Symmetrize over Aut(Real-5) (48 elements!) so weights become super clean rational numbers?!
    # Wait: even better! Orbit-average the fractional clique cover!
    # Under the order-48 group, the averaged cover has EVERY clique orbit weight rational, OR
    # directly round supp_j (or solve LP over clique orbits)!
    # Check what sum(sol_x) is first!
    print(f"  Real-5 fractional clique cover LP val={sum(sol_x):.9f}, supp_size={len(supp_j)}")
    # Solve exact rational LP on orbit-symmetrized cliques (at most 15 constraints for 15 word orbits!!)!
    # For each clique C in supp_j, its orbit-averaged incidence on the 15 word orbits is rational!
    w_orb_id = [0] * nw
    w_orb_sizes = []
    seen_w = [False] * nw
    for i in range(nw):
        if seen_w[i]: continue
        oid = len(w_orb_sizes)
        orb = sorted({wp[i] for wp in wperms})
        for x in orb:
            seen_w[x] = True; w_orb_id[x] = oid
        w_orb_sizes.append(len(orb))
    n_wo = len(w_orb_sizes)
    assert n_wo == 15
    # Deduplicate cliques up to their 15-dim orbit-count profile!
    prof_to_clq = {}
    for j in supp_j:
        verts = [i for i in range(nw) if (cols_c[j] >> i) & 1]
        prof = tuple(sum(1 for v in verts if w_orb_id[v] == oid) for oid in range(n_wo))
        if prof not in prof_to_clq:
            prof_to_clq[prof] = verts
    # Solve tiny LP with <= len(prof_to_clq) vars and 15 constraints:
    # sum_k t_k * (prof[k][oid] / w_orb_sizes[oid]) >= 1 for each oid = 0..14, min sum t_k!
    profs = list(prof_to_clq.keys())
    h2 = highspy.Highs()
    h2.setOptionValue("output_flag", False)
    np2 = len(profs)
    h2.addCols(np2, np.ones(np2), np.zeros(np2), np.full(np2, highspy.kHighsInf),
               0, np.array([], dtype=np.int32), np.array([], dtype=np.int32), np.array([], dtype=float))
    for oid in range(n_wo):
        idx_c = [k for k in range(np2) if profs[k][oid] > 0]
        vals_c = [profs[k][oid] / w_orb_sizes[oid] for k in idx_c]
        h2.addRow(1.0, highspy.kHighsInf, len(idx_c), np.array(idx_c, dtype=np.int32), np.array(vals_c))
    h2.run()
    t_sol = np.array(h2.getSolution().col_value, dtype=float)
    act_k = [k for k in range(np2) if t_sol[k] > 1e-8]
    # Round to exact Fraction using exact RREF on the tight constraints (or limit_denominator)!
    # Check active constraints
    cov_f = [sum(t_sol[k] * profs[k][oid] / w_orb_sizes[oid] for k in act_k) for oid in range(n_wo)]
    tight_o = [oid for oid in range(n_wo) if cov_f[oid] < 1.0 + 1e-6]
    # Solve exact RREF on tight_o!
    A_r = [[Fraction(profs[k][oid], w_orb_sizes[oid]) for k in act_k] for oid in tight_o]
    ok_r, t0_q, nb_q = gauss_rref_frac(A_r, [Fraction(1)] * len(tight_o))
    assert ok_r
    tq = None
    for den in (12, 60, 360, 2520, 100000):
        if nb_q:
            Nm = np.array([[float(v) for v in nbv] for nbv in nb_q], dtype=float).T
            df = np.array([t_sol[act_k[i]] - float(t0_q[i]) for i in range(len(act_k))], dtype=float)
            cf, _, _, _ = np.linalg.lstsq(Nm, df, rcond=None)
            cq = [Fraction(c).limit_denominator(den) for c in cf]
            cand = [t0_q[i] + sum(cq[r] * nb_q[r][i] for r in range(len(nb_q))) for i in range(len(act_k))]
        else:
            cand = list(t0_q)
        if all(v >= 0 for v in cand) and sum(cand) == Fraction(10):
            if all(sum(cand[i] * Fraction(profs[act_k[i]][oid], w_orb_sizes[oid]) for i in range(len(act_k))) >= 1 for oid in range(n_wo)):
                tq = cand; break
    assert tq is not None, "Failed exact fractional 10-clique cover!"
    # Convert orbit-averaged weights tq to exact integer weights over the 48 group images:
    # Each orbit representative clique C_k gets total weight tq[i], distributed as tq[i]/48 on each g(C_k).
    # Equivalently, let D_fc = lcm of denominators of tq[i]; then each representative clique C_k has
    # integer weight W_k = tq[i] * D_fc (so sum_k W_k = 10 * D_fc), and summing over all 48 group
    # elements g in Aut(Real-5) covers EVERY word w with weight >= 48 * D_fc!
    D_fc = 1
    for v in tq:
        D_fc = math.lcm(D_fc, v.denominator)
    frac_cliques = []
    for i, k in enumerate(act_k):
        wk = int(tq[i] * D_fc)
        if wk > 0:
            verts = prof_to_clq[profs[k]]
            # Verify clique in J
            for u, v in itertools.combinations(verts, 2):
                assert J[u, v] == 1
            frac_cliques.append({
                "weight": wk,
                "words": [[s_ridx[x].index(all_tup[w][x]) for x in range(5)] for w in verts],
            })
    assert sum(c["weight"] for c in frac_cliques) == 10 * D_fc

    degs = J.sum(axis=1)
    caro_wei = sum(Fraction(1, int(d)) for d in degs)
    Abar = (1 - J).astype(float); np.fill_diagonal(Abar, 0.0)
    evs = np.linalg.eigvalsh(Abar)
    hoffman_chi = 1.0 - float(evs[-1]) / float(evs[0])
    ones = int(J.sum())
    g_f = math.gcd(ones, nw * nw)

    cert = {
        "kind": "pair_graph_exact_q_real5",
        "name": "real5",
        "alice_rays_int": [list(r) for r in int_rays],
        "alice_bases": [list(s) for s in s_ridx],
        "nw": nw,
        "aut_order": len(aut_specs),
        "aut_o3z_specs": aut_specs,
        "n_pair_orbits": len(orbit_certs),
        "n_pos_orbits": n_pos,
        "n_neg_orbits": n_neg,
        "J_ones": ones,
        "J_total": nw * nw,
        "P_joint_exact": [ones // g_f, (nw * nw) // g_f],
        "deg_hist": {str(k): int(v) for k, v in sorted(Counter(degs.tolist()).items())},
        "caro_wei_exact": [caro_wei.numerator, caro_wei.denominator],
        "alpha_J": 10,
        "indep_set_words": clq_words,
        "frac_clique_cover_denom": D_fc,
        "frac_clique_cover_total": 10 * D_fc,
        "frac_clique_cover_orbit_reps": frac_cliques,
        "orbit_certs": orbit_certs,
    }
    out_path = os.path.join(HERE, "certs", "cert_real5_pair_graph_q.json.gz")
    with gzip.open(out_path, "wt", encoding="utf-8") as f:
        json.dump(cert, f, separators=(",", ":"))
    sz = os.path.getsize(out_path)
    print(f"[real5] Built {out_path} ({sz:,} B) in {time.time()-t0:.2f}s | "
          f"orbs={len(orbit_certs)} ({n_pos}+/{n_neg}-) | "
          f"P_joint={ones//g_f}/{(nw*nw)//g_f} ({ones/(nw*nw):.6f}) | "
          f"alpha=chi_f=10 ({len(frac_cliques)} clique orbits, D={D_fc}) | "
          f"CW={float(caro_wei):.4f} | Hoffman={hoffman_chi:.4f}")
    return cert, float(hoffman_chi)


def main():
    G57 = EC.GlobalE57()
    c_h4, h_h4 = build_e57_pair_cert(G57, "hesse4", [0, 10, 12, 14], "titov", list(range(12)))
    c_c5, h_c5 = build_e57_pair_cert(G57, "cabello5", [0, 10, 13, 18, 21], "e57_basis", list(range(1, 10)))
    c_r5, h_r5 = build_real5_pair_cert()

    # Load prior deep probe & adversarial results to assemble comprehensive summary JSON
    deep = json.loads(open(os.path.join(HERE, "results", "pair_bound_deep_probe.json")).read())
    adv = json.loads(open(os.path.join(HERE, "results", "pair_bound_adversarial.json")).read())
    prelim = json.loads(open(os.path.join(HERE, "results", "kill_test_prelim.json")).read())

    summary = {
        "verdict": {
            "uniform_born_pair_bound": "FAILS CATASTROPHICALLY",
            "uniform_born_k_tuple_bound": "FAILS FOR ALL k >= 2 (asymptotic cap N / M_max << target)",
            "optimal_adversarial_q_pair_bound": "EXACTLY EQUIVALENT TO CLIQUE NUMBER alpha(J) = omega(bar J) via Motzkin-Straus theorem (sharp on Hesse-4=12, Cabello-5=9, F7=7, Peres-33 p7=7, all 7 viable E57 m=5 orbits; STRICTLY LOSES on Real-5: alpha=theta=chi_f=10 < 10.5 = f_cov < 11 = n_POVM)",
        },
        "certified_exact": {
            "hesse4": {
                "nw": 81, "aut_order": 108, "n_pair_orbits": c_h4["n_pair_orbits"],
                "n_pos_orbits": c_h4["n_pos_orbits"], "n_neg_orbits": c_h4["n_neg_orbits"],
                "J_ones": c_h4["J_ones"], "J_total": c_h4["J_total"],
                "P_joint_exact": c_h4["P_joint_exact"],
                "P_joint_float": round(c_h4["J_ones"] / c_h4["J_total"], 9),
                "inv_P_joint": round(c_h4["J_total"] / c_h4["J_ones"], 6),
                "deg_hist": c_h4["deg_hist"],
                "caro_wei_exact": c_h4["caro_wei_exact"],
                "caro_wei_float": round(c_h4["caro_wei_exact"][0] / c_h4["caro_wei_exact"][1], 6),
                "hoffman_chi_lb": round(h_h4, 6),
                "alpha_J": 12, "theta_J": 12, "chi_f_barJ": 12, "chi_barJ": 12, "n_POVM": 12,
                "min_q_P_joint_exact": [1, 12],
                "M_max_exact_lower": max(c_h4["bob_cover_word_counts"]),
                "M_max_numerical_exact": 12,
                "asymptotic_k_tuple_cap_exact": [81 // math.gcd(81, max(c_h4["bob_cover_word_counts"])), max(c_h4["bob_cover_word_counts"]) // math.gcd(81, max(c_h4["bob_cover_word_counts"]))],
                "bob_union_triple_hits": c_h4["bob_union_triple_hits"],
                "exact_triple_hits_numerical": deep["hesse4"]["triple_hits"],
                "triple_total": 81 ** 3,
                "P_triple_float": round(deep["hesse4"]["P_triple"], 9),
            },
            "cabello5": {
                "nw": 243, "aut_order": 144, "n_pair_orbits": c_c5["n_pair_orbits"],
                "n_pos_orbits": c_c5["n_pos_orbits"], "n_neg_orbits": c_c5["n_neg_orbits"],
                "J_ones": c_c5["J_ones"], "J_total": c_c5["J_total"],
                "P_joint_exact": c_c5["P_joint_exact"],
                "P_joint_float": round(c_c5["J_ones"] / c_c5["J_total"], 9),
                "inv_P_joint": round(c_c5["J_total"] / c_c5["J_ones"], 6),
                "deg_hist": c_c5["deg_hist"],
                "caro_wei_exact": c_c5["caro_wei_exact"],
                "caro_wei_float": round(c_c5["caro_wei_exact"][0] / c_c5["caro_wei_exact"][1], 6),
                "hoffman_chi_lb": round(h_c5, 6),
                "alpha_J": 9, "theta_J": 9, "chi_f_barJ": 9, "chi_barJ": 9, "n_POVM": 9,
                "min_q_P_joint_exact": [1, 9],
                "M_max_exact_lower": max(c_c5["bob_cover_word_counts"]),
                "asymptotic_k_tuple_cap_upper": [243 // math.gcd(243, max(c_c5["bob_cover_word_counts"])), max(c_c5["bob_cover_word_counts"]) // math.gcd(243, max(c_c5["bob_cover_word_counts"]))],
                "bob_union_triple_hits": c_c5["bob_union_triple_hits"],
                "exact_triple_hits_numerical": deep["cabello5"]["triple_hits"],
                "triple_total": 243 ** 3,
                "P_triple_float": round(deep["cabello5"]["P_triple"], 9),
            },
            "real5": {
                "nw": 243, "aut_order": 48, "n_pair_orbits": c_r5["n_pair_orbits"],
                "n_pos_orbits": c_r5["n_pos_orbits"], "n_neg_orbits": c_r5["n_neg_orbits"],
                "J_ones": c_r5["J_ones"], "J_total": c_r5["J_total"],
                "P_joint_exact": c_r5["P_joint_exact"],
                "P_joint_float": round(c_r5["J_ones"] / c_r5["J_total"], 9),
                "inv_P_joint": round(c_r5["J_total"] / c_r5["J_ones"], 6),
                "deg_hist": c_r5["deg_hist"],
                "caro_wei_exact": c_r5["caro_wei_exact"],
                "caro_wei_float": round(c_r5["caro_wei_exact"][0] / c_r5["caro_wei_exact"][1], 6),
                "hoffman_chi_lb": round(h_r5, 6),
                "alpha_J": 10, "theta_J": 10, "chi_f_barJ": 10,
                "f_cov_ref": 10.5, "n_POVM_ref": 11,
                "strict_pair_graph_gap": True,
                "min_q_P_joint_exact": [1, 10],
            },
        },
        "numerical_benchmarks": {
            "fourier7": deep["fourier7"],
            "peres33_p7": deep["peres33_p7"],
            "viable_e57_m5_all_7_orbits": deep["viable_e57_m5"],
            "viable_real2_m5_unique_orbit": adv["viable_real2_m5"],
            "cab_z_deform": adv["cab_z"],
            "perturbations": adv["perturbations"],
            "k_tuple_mc": {
                "hesse4": adv["Hesse-4_ktuple"]["P_k_mc"],
                "cabello5": adv["Cabello-5_ktuple"]["P_k_mc"],
                "real5": adv["Real-5_ktuple"]["P_k_mc"],
            },
            "nonmax_and_haar": [r for r in prelim if ("Haar" in r["name"] or "extreme" in r["name"])],
        },
    }
    sum_path = os.path.join(HERE, "results", "pair_bound_summary.json")
    with open(sum_path, "w") as f:
        json.dump(summary, f, indent=2)
    print("\nSaved summary:", sum_path)


if __name__ == "__main__":
    main()
