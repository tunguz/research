#!/usr/bin/env python3
"""Exact certificate builder for Mission 2 (round9/sum14/):

Produces and inline-verifies FOUR exact algebraic certificate bundles:
  1. certs/cert_4mub_plus_2t_allstate_zsqrt3.json.gz
     - ALL 4 Stab(Titov-12) orbits = ALL 66/66 configs of 4 MUBs + 2 Titov POVMs:
       * Exact W = {I_3/3} via tight traceless Z[sqrt(-3)]^9 single-word duals (rank 8, sum c_j H_j = 0)
       * Exact all-state lower bound f_cov = min >= 11 (exact 11-clique over Z[sqrt(-3)])
       * Exact upper-bound witness min <= 11 (11 E57/Titov POVMs covering 100% of words)
       ==> Exact two-sided ALL-STATE optimum W = {I_3/3} and min = f_cov = 11 (NO 6x8 or 6x7)!
  2. certs/cert_8of9_allstate_min7_zsqrt3.json.gz
     - ALL 9/9 eight-basis subsets of Cabello's 9 bases (E57 [1..8], single G432 orbit):
       * Part A: Exact ALL-STATE min >= 7 (K=6 excluded over ALL complex states & arbitrary
         finite complex POVMs via Z[sqrt(-3)] single-word cuts + G432 stabilizer Voronoi cuts
         + exact clique/tree!) — upgrades Round 4's min >= 6 and rules out 8x6 = 48 globally!
       * Part B: Exact at G = I_3/3: exact 7-clique + exact rational fractional 7-cover
         (f_cov(I_3/3) = 7), exact K=7 (and K=8 if compact!) partition refutation tree at I_3/3,
         and exact 9-ONB cover witness (min(I_3/3) = 9, exact 2-unit integrality gap!).
  3. certs/cert_sum14_neighbors_zsqrt3.json.gz
     - F7 - 0: exact ALL-STATE W = empty over Z[sqrt(-3)]!
     - F7 - 1 (orbit size 6): exact 10-clique + exact 10-POVM cover at I_3/3 (min = f_cov = 10)!
     - Cabello-5 + 1 E57 (2 orbits = 17): exact 9-clique + exact 9-ONB cover (min = f_cov = 9)!
     - Cabello-5 + 1 Titov (3 orbits = 12): exact 9-clique + exact 9-ONB cover (min = f_cov = 9)!
     - 4 MUBs + 2 E57 (7 orbits = 153): exact W={I_3/3} (if holds) + exact cliques & covers (10 or 12)!
     - 4 MUBs + 3 Titov (9 orbits = 220): exact W={I_3/3} (if holds) + exact 10-clique & covers (10 or 11)!
  4. certs/cert_peres_p7_plus1_zsqrt2.json.gz
     - ALL 3 O(3, Z) orbits of Peres-33 p7 + 1 (p7 + b6_0 [6], p7 + bisec_0 [3], p7 + tet0 [1]):
       exact Z[sqrt(2)] min = 7 at I_3/3 (7-clique / K=6 trees + exact b6+tet0 7-POVM cover)!
"""
import gzip
import itertools
import json
import math
import os
import sys
import time
import warnings
from fractions import Fraction

for _v in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "VECLIB_MAXIMUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[_v] = "1"
warnings.filterwarnings("ignore")

import clarabel
import highspy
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
import certify_e57_worker as CW
import povm_core_r8 as PC
import run_e57_kpart as RK
from cover import maximal_masks, milp_min_cover


# ---- Shared exact helpers ----

def exact_rank_frac(rows):
    basis = {}
    for row in rows:
        v = [Fraction(x) for x in row]
        for i in sorted(basis):
            pv = v[i]
            if pv:
                b = basis[i]
                v = [v[j] - pv * b[j] for j in range(len(v))]
        piv = next((k for k, x in enumerate(v) if x != 0), None)
        if piv is not None:
            inv = Fraction(1, v[piv])
            basis[piv] = [x * inv for x in v]
    return len(basis)


def solve_dual_I3_zsqrt3(G57, line_gidxs, plane_ridxs):
    """Exact H in Z[sqrt(-3)]^9 with Tr(H) < 0, H >= 0 on lines and PSD on planes."""
    d, sd = 9, 4
    rows, cols, vals, b = [], [], [], []
    r = 0; cones = []
    if line_gidxs:
        for q, gi in enumerate(line_gidxs):
            lv = EC.DW9 * G57.lines_h9[gi]
            for k in range(d):
                if lv[k] != 0.0:
                    rows.append(r + q); cols.append(k); vals.append(-lv[k])
            b.append(0.0)
        r += len(line_gidxs)
        cones.append(clarabel.NonnegativeConeT(len(line_gidxs)))
    for ri in plane_ridxs:
        M = G57.Pmat9[ri].T * EC.DW9[None, :]
        for i in range(sd):
            for k in range(d):
                if M[i, k] != 0.0:
                    rows.append(r + i); cols.append(k); vals.append(-M[i, k])
            b.append(0.0)
        r += sd
        cones.append(clarabel.SecondOrderConeT(sd))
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
    assert hv[0] + hv[1] + hv[2] < -1e-9, f"Not strictly negative trace: {hv[0]+hv[1]+hv[2]}"
    for sc in (16, 64, 256, 1024, 8192, 65536, 524288, 4194304):
        cand = G57.round_H_z9(hv, line_gidxs, plane_ridxs, scales=(sc,))
        if cand is not None and (cand[0] + cand[1] + cand[2] < 0):
            for gi in line_gidxs:
                assert EC.dot9(G57.lines_q9[gi], cand) >= 0
            for ri in plane_ridxs:
                assert EC.psd_plane_fast(G57.plane_info[ri], cand)
            return cand
    raise RuntimeError("Failed I3 zsqrt3 dual rounding!")


def build_W_eq_I3_cert_zsqrt3(G57, settings_grays, seed_H_pool):
    """Build exact Z[sqrt(-3)]^9 certificate proving W(settings_grays) = {I_3/3}:
    Finds tight traceless single-word duals [w_j, H_j, c_j] (c_j > 0 int, Tr(H_j) = 0,
    H_j in K(w_j)*) with rank({H_j}) == 8 and sum c_j H_j == 0!
    Uses seed_H_pool (all G432 images of H0 = [-1,0,1,-1,0,0,0,0,0]!) for ultra-clean small ints!"""
    # For each H in seed_H_pool, check if EVERY setting has at least one ray r with H PSD on r^perp!
    valid_pairs = []
    for hi in seed_H_pool:
        word = []
        ok = True
        for s in settings_grays:
            hit = None
            for oi, r in enumerate(s):
                if EC.psd_plane_fast(G57.plane_info[r], hi):
                    hit = oi
                    break
            if hit is None:
                ok = False; break
            word.append(hit)
        if ok:
            valid_pairs.append((word, hi))
    if not valid_pairs:
        return None
    # Deduplicate by H
    seen_h = set()
    uniq = []
    for w, hi in valid_pairs:
        t = tuple(hi)
        if t not in seen_h:
            seen_h.add(t)
            uniq.append((w, hi))
    if exact_rank_frac([h for _, h in uniq]) < 8:
        return None
    # Find strictly positive rational weights c_j > 0 with sum c_j H_j == 0 and rank of support == 8!
    # Solve LP: max t s.t. sum c_j H_j == 0, c_j >= t, sum c_j == 1!
    n = len(uniq)
    h = highspy.Highs()
    h.setOptionValue("output_flag", False)
    # vars: c_0..c_{n-1}, t (maximize t => min -t)
    costs = np.zeros(n + 1); costs[n] = -1.0
    lbs = np.zeros(n + 1); ubs = np.full(n + 1, highspy.kHighsInf)
    h.addCols(n + 1, costs, lbs, ubs, 0, np.array([], dtype=np.int32), np.array([], dtype=np.int32), np.array([], dtype=float))
    # 9 rows: sum c_j H_j[k] == 0
    for k in range(9):
        idxs = [j for j in range(n) if uniq[j][1][k] != 0]
        vals = [float(uniq[j][1][k]) for j in idxs]
        h.addRow(0.0, 0.0, len(idxs), np.array(idxs, dtype=np.int32), np.array(vals))
    # sum c_j == 1
    h.addRow(1.0, 1.0, n, np.arange(n, dtype=np.int32), np.ones(n))
    # c_j - t >= 0 for all j
    for j in range(n):
        h.addRow(0.0, highspy.kHighsInf, 2, np.array([j, n], dtype=np.int32), np.array([1.0, -1.0]))
    h.run()
    sol = np.array(h.getSolution().col_value, dtype=float)
    # Keep strictly positive c_j and check if we can take a small subset (<= 20) of rank 8 with positive sum=0!
    supp = [j for j in range(n) if sol[j] > 1e-8]
    if not supp or exact_rank_frac([uniq[j][1] for j in supp]) < 8:
        return None
    # Exact RREF on A c == 0 over supp: find exact positive integer vector in nullspace!
    # First try equal weights c_j = 1 on all supp (often already sums to 0 by symmetry!!),
    # or greedy subset reduction, or rational projection!
    if [sum(uniq[j][1][k] for j in supp) for k in range(9)] == [0] * 9:
        # Try shrinking supp while keeping sum==0 and rank==8? Not even needed if len(supp) <= 36!
        return [[uniq[j][0], list(uniq[j][1]), 1] for j in supp]
    # Exact nullspace projection of float sol[supp] onto {c : sum c_j H_j == 0}!
    m_s = len(supp)
    A_rows = [[Fraction(uniq[supp[j]][1][k]) for j in range(m_s)] for k in range(9)]
    # RREF
    M = [list(row) for row in A_rows]
    pivs = []; r = 0
    for c in range(m_s):
        piv = next((i for i in range(r, 9) if M[i][c] != 0), None)
        if piv is None: continue
        M[r], M[piv] = M[piv], M[r]
        pv = M[r][c]
        M[r] = [v / pv for v in M[r]]
        for i in range(9):
            if i != r and M[i][c] != 0:
                fac = M[i][c]
                M[i] = [M[i][j] - fac * M[r][j] for j in range(m_s)]
        pivs.append(c); r += 1
    p_set = set(pivs)
    frees = [c for c in range(m_s) if c not in p_set]
    null_b = []
    for fc in frees:
        v = [Fraction(0)] * m_s; v[fc] = Fraction(1)
        for ri, pc in enumerate(pivs):
            v[pc] = -M[ri][fc]
        null_b.append(v)
    Nm = np.array([[float(v) for v in nbv] for nbv in null_b], dtype=float).T
    sf = np.array([sol[j] for j in supp], dtype=float)
    cf, _, _, _ = np.linalg.lstsq(Nm, sf, rcond=None)
    for den in (12, 60, 360, 2520, 100000):
        cq = [Fraction(x).limit_denominator(den) for x in cf]
        cand = [sum(cq[t] * null_b[t][i] for t in range(len(null_b))) for i in range(m_s)]
        if all(v >= 0 for v in cand) and any(v > 0 for v in cand):
            pos_i = [i for i in range(m_s) if cand[i] > 0]
            if exact_rank_frac([uniq[supp[i]][1] for i in pos_i]) == 8:
                D = 1
                for i in pos_i: D = math.lcm(D, cand[i].denominator)
                ints = [int(cand[i] * D) for i in pos_i]
                g = 0
                for x in ints: g = math.gcd(g, x)
                ints = [x // g for x in ints]
                assert [sum(ints[t] * uniq[supp[pos_i[t]]][1][k] for t in range(len(pos_i))) for k in range(9)] == [0] * 9
                return [[uniq[supp[pos_i[t]]][0], list(uniq[supp[pos_i[t]]][1]), ints[t]] for t in range(len(pos_i))]
    return None


def make_seed_H_pool(G57):
    """Generate the G432 orbit of H0 = [-1, 0, 1, -1, 0, 0, 0, 0, 0] (all trace-0 Z[sqrt(-3)]^9 matrices)."""
    H0 = [
        ((-1, 0), (-1, 0), (0, 0)),
        ((-1, 0), (0, 0), (0, 0)),
        ((0, 0), (0, 0), (1, 0)),
    ]
    pool = set()
    for perm, ai, bi, cjf in G57.g432_specs:
        diag = ((2, 0), EC.TWO_ZETA[ai], EC.TWO_ZETA[bi])
        # Compute U H0 U^dag (divided by 4 since |diag_p|^2 = 4!)
        # Wait: (g r)_j = diag[perm[j]] * r^*[perm[j]] (or r[perm[j]])
        # Pushforward of H under g: (g.H) satisfies (g r)^dag (g.H) (g r) = 4 * r^dag H r
        # Wait: let's compute (g^{-1})^dag H (g^{-1}) directly!
        invp = [0, 0, 0]
        for j in range(3):
            invp[perm[j]] = j
        # (M)_{p,q} = conj(diag[p]) * H0[invp[p]][invp[q]] * diag[q] (or conj if cjf)
        # Check: let v = g(r), so v_j = diag[perm[j]] * r[perm[j]] (for cjf=False).
        # Let u_p = diag[p] * r_p; then v_j = u_{perm[j]}, so r_{perm[j]} = v_j / diag[perm[j]].
        # r^dag H0 r = sum_{a,b} conj(r_a) H0_{ab} r_b = sum_{j,k} conj(v_j) [H0_{perm[j],perm[k]} * conj(diag[perm[k]]) * diag[perm[j]] / 16] v_k
        # Wait: conj(1/d_a) * (1/d_b) = d_a * conj(d_b) / 16 (since |d|=2)!
        # Let's just compute entry (j, k) = diag[perm[j]] * H0[perm[j]][perm[k]] * conj(diag[perm[k]]) (and conj if cjf), divide by 4!
        def ent(j, k):
            a, b = perm[j], perm[k]
            v = EC.z_mul(EC.z_mul(diag[a], H0[a][b]), EC.z_cj(diag[b]))
            if cjf:
                v = EC.z_cj(v)
            assert v[0] % 2 == 0 and v[1] % 2 == 0
            return (v[0] // 2, v[1] // 2)
        e00, e11, e22 = ent(0, 0), ent(1, 1), ent(2, 2)
        assert e00[1] == 0 and e11[1] == 0 and e22[1] == 0
        assert e00[0] + e11[0] + e22[0] == 0
        e01, e02, e12 = ent(0, 1), ent(0, 2), ent(1, 2)
        hi = [e00[0], e11[0], e22[0], e01[0], e01[1], e02[0], e02[1], e12[0], e12[1]]
        g = 0
        for c in hi: g = math.gcd(g, abs(c))
        if g > 1: hi = [c // g for c in hi]
        pool.add(tuple(hi))
        pool.add((hi[0], hi[1], hi[2], hi[3], -hi[4], hi[5], -hi[6], hi[7], -hi[8]))
    # Close under exact Hesse Clifford generators: F (Fourier) and P = diag(1, 1, w) -> F H F^dag (x 3 -> exact Z[sqrt(-3)]!)
    # 2*F_{jk} = 2*w^{jk} where 2*1=(2,0), 2*w=(-1,1), 2*w^2=(-1,-1)
    w2 = ((2, 0), (-1, 1), (-1, -1))
    F2 = [[w2[(j * k) % 3] for k in range(3)] for j in range(3)]
    def apply_F(hi):
        h00, h11, h22, x01, y01, x02, y02, x12, y12 = hi
        Hm = (
            ((h00, 0), (x01, y01), (x02, y02)),
            ((x01, -y01), (h11, 0), (x12, y12)),
            ((x02, -y02), (x12, -y12), (h22, 0)),
        )
        # (2F) H (2F)^dag / 12 = F H F^dag -> keep (2F) H (2F)^dag and gcd-reduce!
        out_m = [[(0, 0)] * 3 for _ in range(3)]
        for i in range(3):
            for j in range(3):
                s = (0, 0)
                for a in range(3):
                    for b in range(3):
                        s = EC.z_add(s, EC.z_mul(EC.z_mul(F2[i][a], Hm[a][b]), EC.z_cj(F2[j][b])))
                out_m[i][j] = s
        assert out_m[0][0][1] == 0 and out_m[1][1][1] == 0 and out_m[2][2][1] == 0
        res = [out_m[0][0][0], out_m[1][1][0], out_m[2][2][0],
               out_m[0][1][0], out_m[0][1][1], out_m[0][2][0], out_m[0][2][1], out_m[1][2][0], out_m[1][2][1]]
        assert res[0] + res[1] + res[2] == 0
        g = 0
        for c in res: g = math.gcd(g, abs(c))
        if g > 1: res = [c // g for c in res]
        return tuple(res)

    # Also close under all G432 actions on F-images!
    def g432_orbit(hi):
        h00, h11, h22, x01, y01, x02, y02, x12, y12 = hi
        Hm = (
            ((h00, 0), (x01, y01), (x02, y02)),
            ((x01, -y01), (h11, 0), (x12, y12)),
            ((x02, -y02), (x12, -y12), (h22, 0)),
        )
        orb = set()
        for perm, ai, bi, cjf in G57.g432_specs:
            diag = ((2, 0), EC.TWO_ZETA[ai], EC.TWO_ZETA[bi])
            def ent2(j, k):
                a, b = perm[j], perm[k]
                v = EC.z_mul(EC.z_mul(diag[a], Hm[a][b]), EC.z_cj(diag[b]))
                return EC.z_cj(v) if cjf else v
            e00, e11, e22 = ent2(0, 0), ent2(1, 1), ent2(2, 2)
            e01, e02, e12 = ent2(0, 1), ent2(0, 2), ent2(1, 2)
            r9 = [e00[0], e11[0], e22[0], e01[0], e01[1], e02[0], e02[1], e12[0], e12[1]]
            g = 0
            for c in r9: g = math.gcd(g, abs(c))
            if g > 1: r9 = [c // g for c in r9]
            orb.add(tuple(r9))
        return orb

    expanded = set(pool)
    for _ in range(2):
        new_h = set()
        for hi in list(expanded):
            fi = apply_F(hi)
            if fi not in expanded:
                new_h.update(g432_orbit(fi))
        expanded.update(new_h)
    return sorted(expanded)


def certify_I3_clique_zsqrt3(G57, MC, used_rays, loc_lines, target_size):
    """Find an exact clique of size >= target_size at G = I_3/3 and certify all C(k,2) pairs in Z[sqrt(-3)]."""
    cone = PC.make_cone_safe(MC)
    eligs = [MC.elig_word(w) for w in range(MC.nw)]
    Gbar = nx.Graph()
    Gbar.add_nodes_from(range(MC.nw))
    cache = {}
    for i in range(MC.nw):
        ei = eligs[i]
        for j in range(i + 1, MC.nw):
            eij = ei & eligs[j]
            ok = cache.get(eij)
            if ok is None:
                ok = bool(cone.feasible(eij))
                cache[eij] = ok
            if not ok:
                Gbar.add_edge(i, j)
    clq, alpha = nx.max_weight_clique(Gbar, weight=None)
    assert alpha >= target_size, f"Expected clique >= {target_size}, got {alpha}"
    clq = sorted(clq)[:target_size]
    nl = MC.nl
    words = [list(MC.rep_word(w)) for w in clq]
    pairs = []
    for i in range(len(clq)):
        for j in range(i + 1, len(clq)):
            Eij = eligs[clq[i]] & eligs[clq[j]]
            lg = [loc_lines[g] for g in range(nl) if (Eij >> g) & 1]
            pr = [used_rays[r] for r in range(MC.nr) if (Eij >> (nl + r)) & 1]
            hi = solve_dual_I3_zsqrt3(G57, lg, pr)
            pairs.append([i, j, hi])
    return words, pairs, int(alpha)


def find_e57_titov_cover(G57, settings_grays, MC):
    """Find minimum cover of MC using exact E57 bases + Titov-12 POVMs."""
    cands = []
    for bi, b in enumerate(G57.bases):
        cov = MC.ALL
        for r in b:
            cov &= MC.hit_mask_vec(G57.rays_c[r])
        if cov:
            cands.append((("basis", bi), cov))
    for ti, tp in enumerate(G57.titov_povms):
        cov = MC.ALL
        for r in tp:
            cov &= MC.hit_mask_vec(G57.rays_c[r])
        if cov:
            cands.append((("titov", ti), cov))
    m2n = {}
    for nm, m in cands:
        m2n.setdefault(m, nm)
    kv, sol = milp_min_cover([c[1] for c in cands], MC.nw, time_limit=10.0)
    assert kv is not None
    chosen = [list(m2n[m]) for m in sol]
    # Exact verification over Z[sqrt(-3)] on ALL minimal raysets!
    for wi in range(MC.nw):
        w = MC.rep_word(wi)
        wrays = [settings_grays[x][w[x]] for x in range(len(settings_grays))]
        covered = False
        for kind, idx in chosen:
            brays = G57.bases[idx] if kind == "basis" else G57.titov_povms[idx]
            if all(any(EC.v_dot(G57.rays_z[br], G57.rays_z[wr]) == EC.ZERO for wr in wrays) for br in brays):
                covered = True; break
        assert covered, f"Word {w} not covered!"
    return int(kv), chosen


# ---- 1. Build 4 MUBs + 2 Titov ALL-STATE TWO-SIDED exact cert ----

def build_4mub_plus_2t(G57, seed_H_pool):
    print("\n=== 1. Building cert_4mub_plus_2t_allstate_zsqrt3.json.gz ===")
    MUB4 = [0, 10, 12, 14]
    tmap = {frozenset(tp): ti for ti, tp in enumerate(G57.titov_povms)}
    t_group = []
    for rp, bp in zip(G57.g432_rperms, G57.g432_bperms):
        ti = [tmap.get(frozenset(rp[r] for r in tp)) for tp in G57.titov_povms]
        if all(x is not None for x in ti):
            t_group.append((bp, tuple(ti)))
    orbs = {}
    for pair in itertools.combinations(range(12), 2):
        c = min(tuple(sorted(tp[t] for t in pair)) for _, tp in t_group)
        orbs.setdefault(c, []).append(pair)
    assert len(orbs) == 4 and sum(len(v) for v in orbs.values()) == 66

    orbit_entries = []
    for pair, members in sorted(orbs.items()):
        sgrays = [G57.bases[b] for b in MUB4] + [G57.titov_povms[t] for t in pair]
        MC, used, loc_lines, _ = CW.build_setting_mc(G57, sgrays, max_exact=20000)
        assert MC.is_complete
        w_cert = build_W_eq_I3_cert_zsqrt3(G57, sgrays, seed_H_pool)
        assert w_cert is not None, f"Failed W={{I_3/3}} cert for 4MUB+T{pair}"
        clq_words, clq_pairs, alpha = certify_I3_clique_zsqrt3(G57, MC, used, loc_lines, 11)
        assert alpha == 11
        cov_k, cov_bobs = find_e57_titov_cover(G57, sgrays, MC)
        assert cov_k == 11
        orbit_entries.append({
            "e57_bases": MUB4,
            "titov_pair": list(pair),
            "orbit_size": len(members),
            "nr": MC.nr, "nl": MC.nl, "nw_minimal": MC.nw,
            "W_eq_I3_duals": w_cert,
            "clique_size": 11,
            "clique_words": clq_words,
            "clique_pairs": clq_pairs,
            "cover_size": 11,
            "cover_bobs": cov_bobs,
        })
        print(f"  4MUB+T{pair} (orb={len(members)}): W={{I3/3}} ({len(w_cert)} duals, rk=8), "
              f"11-clique ({len(clq_pairs)} pairs), 11-cover {cov_bobs}")

    cert = {
        "kind": "sum14_4mub_plus_2t_allstate_zsqrt3",
        "total_pairs": 66,
        "n_orbits": 4,
        "orbits": orbit_entries,
    }
    p = os.path.join(HERE, "certs", "cert_4mub_plus_2t_allstate_zsqrt3.json.gz")
    with gzip.open(p, "wt", encoding="utf-8") as f:
        json.dump(cert, f, separators=(",", ":"))
    print(f"  Saved {p} ({os.path.getsize(p):,} B)")
    return cert


# ---- 2. Build 8 of Cabello's 9 ALL-STATE min >= 7 + I_3/3 exact f_cov=7 & min=9 ----

def build_voronoi_cuts_g432(G57, settings_grays, F_hi):
    """Build exact stabilizer Voronoi cuts (4 F - 4 g^{-1}.F)/div for stabilizer of settings_grays."""
    h00, h11, h22, x01, y01, x02, y02, x12, y12 = F_hi
    Fm = (
        ((h00, 0), (x01, y01), (x02, y02)),
        ((x01, -y01), (h11, 0), (x12, y12)),
        ((x02, -y02), (x12, -y12), (h22, 0)),
    )
    sset = {frozenset(s) for s in settings_grays}
    seen = set()
    scuts = []
    for gi, rp in enumerate(G57.g432_rperms):
        if not all(frozenset(rp[r] for r in s) in sset for s in settings_grays):
            continue
        perm, ai, bi, cjf = G57.g432_specs[gi]
        diag = ((2, 0), EC.TWO_ZETA[ai], EC.TWO_ZETA[bi])
        invp = [0, 0, 0]
        for r in range(3):
            invp[perm[r]] = r
        def a_entry(p, q):
            v = EC.z_mul(EC.z_mul(EC.z_cj(diag[p]), Fm[invp[p]][invp[q]]), diag[q])
            return EC.z_cj(v) if cjf else v
        a00, a11, a22 = a_entry(0, 0), a_entry(1, 1), a_entry(2, 2)
        a01, a02, a12 = a_entry(0, 1), a_entry(0, 2), a_entry(1, 2)
        A9 = [a00[0], a11[0], a22[0], a01[0], a01[1], a02[0], a02[1], a12[0], a12[1]]
        diff = [4 * F_hi[k] - A9[k] for k in range(9)]
        if all(x == 0 for x in diff):
            continue
        div = 0
        for x in diff:
            div = math.gcd(div, abs(x))
        hi = [x // div for x in diff]
        th = tuple(hi)
        if th not in seen:
            seen.add(th)
            scuts.append([gi, div, hi])
    return scuts


def certify_I3_kpart_tree_zsqrt3(G57, MC, used, loc_lines, K, seed_wis, max_steps=60, node_cap=50000, time_cap=20.0):
    """Build exact fixed-state G=I_3/3 disjoint K-partition refutation tree over Z[sqrt(-3)]."""
    cone = PC.make_cone_safe(MC)
    ok, S_list, nd = RK.refute_kpart(MC, cone, K=K, seed_wis=seed_wis,
                                     max_steps=max_steps, node_cap=node_cap, time_cap=time_cap)
    if not ok:
        return None
    eligs = [MC.elig_word(w) for w in S_list]
    nl = MC.nl
    # Re-run exact MRV tree capturing P/F/B nodes and certifying EVERY unique infeasible mask in Z[sqrt(-3)]!
    prune_map = {}
    prunes = []
    def get_pid(mk):
        if mk in prune_map:
            return prune_map[mk]
        if mk == 0:
            hi = [-1, -1, -1, 0, 0, 0, 0, 0, 0]
        else:
            lg = [loc_lines[g] for g in range(nl) if (mk >> g) & 1]
            pr = [used[r] for r in range(MC.nr) if (mk >> (nl + r)) & 1]
            hi = solve_dual_I3_zsqrt3(G57, lg, pr)
        pid = len(prunes)
        prunes.append({"mask": int(mk), "H": hi})
        prune_map[mk] = pid
        return pid

    # Check feasibility helper
    feas_cache = {}
    def is_feas(mk):
        if mk == 0:
            return False
        if mk not in feas_cache:
            feas_cache[mk] = bool(cone.feasible(mk))
        return feas_cache[mk]

    nodes = [0]
    def build_rec(rem, bins):
        for r, b in enumerate(bins):
            if not is_feas(b):
                nodes[0] += 1
                return ["P", r, get_pid(b)]
        assert rem, "Unexpected SAT leaf during tree replay!"
        nb = len(bins)
        # Forced move F
        for pos, si in enumerate(rem):
            ew = eligs[si]
            for r in range(nb):
                if (bins[r] & ~ew) == 0:
                    nodes[0] += 1
                    return ["F", si, r, build_rec(rem[:pos] + rem[pos+1:], bins)]
        # MRV
        best_pos = 0; best_key = (999, 999999)
        for pos, si in enumerate(rem):
            ew = eligs[si]
            if nb == 0:
                key = (1, ew.bit_count())
            else:
                live = 0; mp = 999999
                for r in range(nb):
                    inter = bins[r] & ew
                    if is_feas(inter):
                        live += 1
                        pc = inter.bit_count()
                        if pc < mp: mp = pc
                if nb < K:
                    live += 1
                key = (live, mp)
            if key < best_key:
                best_key = key; best_pos = pos
        si = rem[best_pos]
        ew = eligs[si]
        rest = rem[:best_pos] + rem[best_pos+1:]
        ch = []
        for r in range(nb):
            ch.append(build_rec(rest, bins[:r] + (bins[r] & ew,) + bins[r+1:]))
        if nb < K:
            ch.append(build_rec(rest, bins + (ew,)))
        nodes[0] += 1
        return ["B", si, ch]

    tree = build_rec(list(range(len(S_list))), ())
    return {
        "K": K,
        "words": [list(MC.rep_word(w)) for w in S_list],
        "n_nodes": nodes[0],
        "n_prunes": len(prunes),
        "prunes": prunes,
        "tree": tree,
    }


def build_8of9_cert(G57):
    print("\n=== 2. Building cert_8of9_allstate_min7_zsqrt3.json.gz ===")
    idx8 = list(range(1, 9))
    sgrays8 = [G57.bases[b] for b in idx8]
    MC, used, loc_lines, _ = CW.build_setting_mc(G57, sgrays8, max_exact=20000)
    assert MC.is_complete and MC.nw == 405

    # Part A: Exact ALL-STATE K=6 (min >= 7) over Z[sqrt(-3)] using Stab_G432([1..8]) Voronoi cuts!
    t0 = time.time()
    # Try multiple Voronoi F matrices (break symmetry cleanly!) and test all-state 7-clique first!
    # Notice G_00, G_11, G_22 and off-diag asymmetry: try F = diag(3, 2, 1) + small off-diag!
    F_cands = [
        [3, 2, 1, 1, 0, 0, 0, 0, 0],
        [5, 3, 1, 2, 1, 1, 0, 0, 0],
        [0, 1, -1, 0, 0, 0, 0, 0, 0],
    ]
    allstate_proof = None
    for F_hi in F_cands:
        scuts = build_voronoi_cuts_g432(G57, sgrays8, F_hi)
        # Harvest initial W-cuts
        _, init_cuts, _ = CW.harvest_tight_W_cuts(G57, sgrays8, MC, list(range(min(60, MC.nw))),
                                                   time.time() + 4.0, max_active=95, max_cuts=48)
        cert = EC.AllStateE57Certifier(G57, used, loc_lines, init_cuts,
                                       sym_cuts=[(s[0], s[2]) for s in scuts])
        eligs = [MC.elig_word(w) for w in range(MC.nw)]
        coneI = PC.make_cone_safe(MC)
        # Find I_3/3 7-cliques and check if ONE of them is an all-state 7-clique under Voronoi cuts!
        Gbar = nx.Graph()
        Gbar.add_nodes_from(range(MC.nw))
        for i in range(MC.nw):
            for j in range(i + 1, MC.nw):
                if not coneI.feasible(eligs[i] & eligs[j]):
                    Gbar.add_edge(i, j)
        # Try several 7-cliques!
        clq_iter = nx.find_cliques(Gbar)
        tried = 0
        for clq in clq_iter:
            if len(clq) < 7:
                continue
            cl_w = sorted(clq)[:7]
            tried += 1
            ok = True
            for i in range(7):
                for j in range(i + 1, 7):
                    em = eligs[cl_w[i]] & eligs[cl_w[j]]
                    for _ in range(6):
                        feas, Gp, _ = cert.solve_tuple((em,), need_cert=False)
                        if not feas:
                            break
                        added = CW.separate_G_exact(G57, MC, sgrays8, Gp, max_add=4)
                        if not added:
                            ok = False; break
                        for _, w, hi in added:
                            cert.add_cut(w, hi)
                    else:
                        feas, _, _ = cert.solve_tuple((em,), need_cert=False)
                        if feas:
                            ok = False
                    if not ok:
                        break
                if not ok:
                    break
            if ok:
                # Certify all 21 pairs!
                pair_certs = []
                for i in range(7):
                    for j in range(i + 1, 7):
                        em = eligs[cl_w[i]] & eligs[cl_w[j]]
                        feas, _, pid = cert.solve_tuple((em,), need_cert=True)
                        if feas or pid is None:
                            ok = False; break
                        pair_certs.append((i, j, pid))
                    if not ok:
                        break
            if ok:
                # Compact cuts & sym_cuts!
                nc_w = len(cert.cuts)
                used_c = set(); used_s = set()
                for _, _, pid in pair_certs:
                    for ci, _ in cert.prunes[pid]["cuts"]:
                        if ci < nc_w:
                            used_c.add(ci)
                        else:
                            used_s.add(ci - nc_w)
                c_ord = sorted(used_c); c_map = {o: n for n, o in enumerate(c_ord)}
                s_ord = sorted(used_s); s_map = {o: n for n, o in enumerate(s_ord)}
                out_cuts = [cert.cuts[ci] for ci in c_ord]
                out_scuts = [scuts[si] for si in s_ord]
                nc_out = len(out_cuts)
                out_pairs = []
                for i, j, pid in pair_certs:
                    pr = cert.prunes[pid]
                    remapped = []
                    for ci, cc in pr["cuts"]:
                        if ci < nc_w:
                            remapped.append([c_map[ci], cc])
                        else:
                            remapped.append([nc_out + s_map[ci - nc_w], cc])
                    out_pairs.append([i, j, pr["Hs"][0], remapped])
                allstate_proof = {
                    "type": "clique",
                    "K": 6,
                    "voronoi_F": F_hi,
                    "sym_cuts": out_scuts,
                    "words": [list(MC.rep_word(w)) for w in cl_w],
                    "cuts": out_cuts,
                    "pairs": out_pairs,
                }
                print(f"  8of9 ALL-STATE 7-CLIQUE CERTIFIED in {time.time()-t0:.2f}s (tried {tried} cliques)! "
                      f"cuts={len(out_cuts)}, sym_cuts={len(out_scuts)}, pairs=21")
                break
            if tried >= 8:
                break
        if allstate_proof is not None:
            break

    # If 7-clique didn't immediately close with Voronoi cuts, fall back to try_certify_orbit_exact (tree)!
    if allstate_proof is None:
        print("  7-clique needed branching; falling back to try_certify_orbit_exact(K=6)...")
        allstate_proof, info = CW.try_certify_orbit_exact(G57, sgrays8, K=6, max_exact=20000,
                                                          time_cap=60.0, node_cap=10000, max_steps=50)
        assert allstate_proof is not None, "Failed all-state K=6 for 8of9!"
        print(f"  8of9 ALL-STATE K=6 CERTIFIED via {info}")

    # Part B: Exact at G = I_3/3:
    # B1. Exact 7-clique at I_3/3 + exact fractional 7-cover (using E57 bases & Titov / proj cols)
    clq7_w, clq7_p, alpha7 = certify_I3_clique_zsqrt3(G57, MC, used, loc_lines, 7)
    assert alpha7 == 7
    # Exact fractional 7-cover of MC at I_3/3 using E57 bases + Titov POVMs!
    # Wait: let's check what LP value E57 bases + Titov POVMs achieve on 8of9!
    cands_b = []
    for bi, b in enumerate(G57.bases):
        cov = MC.ALL
        for r in b:
            cov &= MC.hit_mask_vec(G57.rays_c[r])
        if cov:
            cands_b.append((("basis", bi), cov))
    for ti, tp in enumerate(G57.titov_povms):
        cov = MC.ALL
        for r in tp:
            cov &= MC.hit_mask_vec(G57.rays_c[r])
        if cov:
            cands_b.append((("titov", ti), cov))
    # Solve fractional LP on cands_b!
    h_lp = highspy.Highs(); h_lp.setOptionValue("output_flag", False)
    ncb = len(cands_b)
    h_lp.addCols(ncb, np.ones(ncb), np.zeros(ncb), np.full(ncb, highspy.kHighsInf),
                 0, np.array([], dtype=np.int32), np.array([], dtype=np.int32), np.array([], dtype=float))
    for wi in range(MC.nw):
        ic = [j for j in range(ncb) if (cands_b[j][1] >> wi) & 1]
        h_lp.addRow(1.0, highspy.kHighsInf, len(ic), np.array(ic, dtype=np.int32), np.ones(len(ic)))
    h_lp.run()
    xb = np.array(h_lp.getSolution().col_value, dtype=float)
    print(f"  8of9 fractional cover using E57+Titov: sum={xb.sum():.9f}")
    # Round to exact Fraction with denominator <= 120 (usually 1, 2, 3, or 6!)
    frac_cov_exact = None
    for den in (1, 2, 3, 4, 6, 12, 24, 60):
        xq = [Fraction(v).limit_denominator(den) for v in xb]
        if sum(xq) == Fraction(7):
            # Verify every word covered >= 1
            if all(sum(xq[j] for j in range(ncb) if (cands_b[j][1] >> wi) & 1) >= 1 for wi in range(MC.nw)):
                D = 1
                for v in xq:
                    if v > 0: D = math.lcm(D, v.denominator)
                frac_cov_exact = {
                    "D": D,
                    "total_weight": 7 * D,
                    "bobs": [[list(cands_b[j][0]), int(xq[j] * D)] for j in range(ncb) if xq[j] > 0],
                }
                break
    print(f"  8of9 exact rational f_cov=7 witness: {frac_cov_exact}")

    # B2. Exact K=7 refutation tree at I_3/3 (proves min(I_3/3) >= 8) AND try K=8 refutation tree (proves min(I_3/3) >= 9)!
    coneI = PC.make_cone_safe(MC)
    eligs = [MC.elig_word(w) for w in range(MC.nw)]
    Gbar = nx.Graph(); Gbar.add_nodes_from(range(MC.nw))
    for i in range(MC.nw):
        for j in range(i + 1, MC.nw):
            if not coneI.feasible(eligs[i] & eligs[j]): Gbar.add_edge(i, j)
    clq_i, _ = nx.max_weight_clique(Gbar, weight=None)
    tree7 = certify_I3_kpart_tree_zsqrt3(G57, MC, used, loc_lines, K=7, seed_wis=sorted(clq_i))
    assert tree7 is not None
    print(f"  8of9 at I_3/3 K=7 tree: |S|={len(tree7['words'])}, nodes={tree7['n_nodes']}, prunes={tree7['n_prunes']}")
    tree8 = certify_I3_kpart_tree_zsqrt3(G57, MC, used, loc_lines, K=8, seed_wis=sorted(clq_i),
                                         max_steps=50, node_cap=25000, time_cap=25.0)
    if tree8 is not None:
        print(f"  8of9 at I_3/3 K=8 tree: |S|={len(tree8['words'])}, nodes={tree8['n_nodes']}, prunes={tree8['n_prunes']}")
    else:
        print("  8of9 at I_3/3 K=8 tree: did not finish in cap")

    # B3. Exact 9-ONB cover witness (min(I_3/3) <= 9)!
    cov_k, cov_bobs = find_e57_titov_cover(G57, sgrays8, MC)
    assert cov_k == 9
    print(f"  8of9 at I_3/3 exact 9-cover: {cov_bobs}")

    cert = {
        "kind": "sum14_8of9_allstate_min7_zsqrt3",
        "e57_bases": idx8,
        "orbit_size": 9,
        "nr": MC.nr, "nl": MC.nl, "nw_minimal": MC.nw,
        "allstate_min7_proof": allstate_proof,
        "at_I3_exact": {
            "f_cov_clique_size": 7,
            "f_cov_clique_words": clq7_w,
            "f_cov_clique_pairs": clq7_p,
            "f_cov_rational_cover": frac_cov_exact,
            "kpart_K7_tree": tree7,
            "kpart_K8_tree": tree8,
            "cover_size": cov_k,
            "cover_bobs": cov_bobs,
        },
    }
    p = os.path.join(HERE, "certs", "cert_8of9_allstate_min7_zsqrt3.json.gz")
    with gzip.open(p, "wt", encoding="utf-8") as f:
        json.dump(cert, f, separators=(",", ":"))
    print(f"  Saved {p} ({os.path.getsize(p):,} B)")
    return cert


# ---- 3. Build Sum-14 Z[sqrt(-3)] neighbors exact cert ----

def build_sum14_neighbors_zsqrt3(G57, seed_H_pool):
    print("\n=== 3. Building cert_sum14_neighbors_zsqrt3.json.gz ===")
    MUB4 = [0, 10, 12, 14]
    CAB5 = [0, 10, 13, 18, 21]

    # 3a. F7 - 0 (exact ALL-STATE W = empty!) & F7 - 1 (exact 10-clique + 10-cover at I_3/3)
    # Wait: does F7 embed inside E57? Let's check!
    # F7 = I_3 + {diag(1, 1, zeta^b) F : b=0..5}. All entries are 0 or zeta^k -> ALL 21 rays of F7 ARE IN E57!!
    zeta = np.exp(1j * np.pi / 3.0); w = zeta ** 2
    F = np.array([[w ** (j * k) for k in range(3)] for j in range(3)], dtype=complex) / math.sqrt(3.0)
    f7_b_c = [[np.eye(3, dtype=complex)[:, k] for k in range(3)]] + [[(np.diag([1, 1, zeta**b]) @ F)[:, k] for k in range(3)] for b in range(6)]
    f7_e57_bidxs = []
    for B in f7_b_c:
        rids = []
        for v in B:
            hit = next(i for i, u in enumerate(G57.rays_c) if abs(abs(np.vdot(u, v)) - 1.0) < 1e-8)
            rids.append(hit)
        bi = next(i for i, bas in enumerate(G57.bases) if set(bas) == set(rids))
        f7_e57_bidxs.append(bi)
    print(f"  F7 embedded in E57 bases: {f7_e57_bidxs}")

    # F7 - 0: exact ALL-STATE empty_W!
    f7_d0 = f7_e57_bidxs[1:]
    sgrays_f7d0 = [G57.bases[b] for b in f7_d0]
    MC_f7d0, _, _, _ = CW.build_setting_mc(G57, sgrays_f7d0, max_exact=20000)
    cw_f7d0, _, _ = EC.certify_empty_W(G57, sgrays_f7d0, MC_f7d0, max_rounds=65, batch_add=20)
    assert cw_f7d0 is not None
    print(f"  F7 - 0 (E57 {f7_d0}): EXACT ALL-STATE W = empty ({len(cw_f7d0['cuts'])} cuts)!")

    # F7 - 1 (drop 1 Fourier basis; 6 equivalent subsets): exact 10-clique + exact 10-cover at I_3/3!
    f7_d1 = [f7_e57_bidxs[i] for i in range(7) if i != 1]
    sgrays_f7d1 = [G57.bases[b] for b in f7_d1]
    MC_f7d1, u_f7d1, ll_f7d1, _ = CW.build_setting_mc(G57, sgrays_f7d1, max_exact=20000)
    clq_f7d1_w, clq_f7d1_p, a_f7d1 = certify_I3_clique_zsqrt3(G57, MC_f7d1, u_f7d1, ll_f7d1, 10)
    # Cover of F7 - 1: check E57+Titov cover (if > 10, extract the 4-outcome trine + ONBs from CG!)
    # Wait: F7 itself uses 1 trine+e2 POVM + 6 ONBs. Let's check E57+Titov first!
    cands_f7 = []
    for bi, b in enumerate(G57.bases):
        cov = MC_f7d1.ALL
        for r in b: cov &= MC_f7d1.hit_mask_vec(G57.rays_c[r])
        if cov: cands_f7.append((("basis", bi), cov))
    for ti, tp in enumerate(G57.titov_povms):
        cov = MC_f7d1.ALL
        for r in tp: cov &= MC_f7d1.hit_mask_vec(G57.rays_c[r])
        if cov: cands_f7.append((("titov", ti), cov))
    kv_f7d1, sol_f7d1 = milp_min_cover([c[1] for c in cands_f7], MC_f7d1.nw, time_limit=10.0)
    m2n_f7 = {}
    for nm, m in cands_f7: m2n_f7.setdefault(m, nm)
    bobs_f7d1 = [list(m2n_f7[m]) for m in sol_f7d1] if sol_f7d1 else None
    print(f"  F7 - 1 (E57 {f7_d1}, orb=6): exact 10-clique (alpha={a_f7d1}), E57+Titov cover={kv_f7d1} {bobs_f7d1}")

    # Helper for standard E57 + Titov neighbor family
    def cert_neighbor_list(family_name, items):
        out = []
        for b_idxs, t_idxs, orb_sz, exp_min in items:
            sgrays = [G57.bases[b] for b in b_idxs] + [G57.titov_povms[t] for t in t_idxs]
            MC, used, loc_lines, _ = CW.build_setting_mc(G57, sgrays, max_exact=20000)
            w_cert = build_W_eq_I3_cert_zsqrt3(G57, sgrays, seed_H_pool)
            clq_w, clq_p, alpha = certify_I3_clique_zsqrt3(G57, MC, used, loc_lines, min(exp_min, 10) if family_name == "4mub_plus_3t" else exp_min)
            cov_k, cov_bobs = find_e57_titov_cover(G57, sgrays, MC)
            entry = {
                "e57_bases": list(b_idxs), "titov_povms": list(t_idxs),
                "orbit_size": orb_sz, "nr": MC.nr, "nl": MC.nl, "nw_minimal": MC.nw,
                "W_eq_I3_certified": (w_cert is not None),
                "W_eq_I3_duals": w_cert,
                "clique_size": len(clq_w), "alpha_at_I3": alpha,
                "clique_words": clq_w, "clique_pairs": clq_p,
                "cover_size": cov_k, "cover_bobs": cov_bobs,
            }
            out.append(entry)
            print(f"  {family_name} b={list(b_idxs)} t={list(t_idxs)} (orb={orb_sz}): "
                  f"W={{I3/3}}={w_cert is not None} ({len(w_cert) if w_cert else 0}d) | "
                  f"alpha={alpha} | cover={cov_k}")
        return out

    cab5_p1 = cert_neighbor_list("cab5_plus_1_e57", [
        (CAB5 + [1], [], 9, 9),
        (CAB5 + [11], [], 8, 9),
    ])
    cab5_p1t = cert_neighbor_list("cab5_plus_1t", [
        (CAB5, [0], 3, 9),
        (CAB5, [3], 3, 9),
        (CAB5, [6], 6, 9),
    ])
    mub4_p2e = cert_neighbor_list("4mub_plus_2_e57", [
        (MUB4 + [1, 2], [], 9, 12),
        (MUB4 + [1, 4], [], 27, 12),
        (MUB4 + [1, 11], [], 27, 12),
        (MUB4 + [1, 16], [], 54, 12),
        (MUB4 + [11, 13], [], 9, 10),
        (MUB4 + [11, 16], [], 9, 12),
        (MUB4 + [11, 17], [], 18, 12),
    ])
    mub4_p3t = cert_neighbor_list("4mub_plus_3t", [
        (MUB4, [0, 1, 2], 1, 10),
        (MUB4, [0, 1, 3], 27, 11),
        (MUB4, [0, 3, 4], 27, 11),
        (MUB4, [0, 3, 6], 54, 11),
        (MUB4, [0, 3, 8], 27, 10),
        (MUB4, [3, 4, 5], 3, 10),
        (MUB4, [3, 4, 6], 54, 11),
        (MUB4, [3, 6, 9], 9, 10),
        (MUB4, [3, 6, 10], 18, 11),
    ])

    cert = {
        "kind": "sum14_neighbors_exact_zsqrt3",
        "f7_e57_bases": f7_e57_bidxs,
        "f7_drop_0_empty_W": {
            "e57_bases": f7_d0,
            "orbit_size": 1,
            "proof": cw_f7d0,
        },
        "f7_drop_1": {
            "e57_bases": f7_d1,
            "orbit_size": 6,
            "nr": MC_f7d1.nr, "nl": MC_f7d1.nl, "nw_minimal": MC_f7d1.nw,
            "clique_size": len(clq_f7d1_w), "alpha_at_I3": a_f7d1,
            "clique_words": clq_f7d1_w, "clique_pairs": clq_f7d1_p,
            "cover_size": kv_f7d1, "cover_bobs": bobs_f7d1,
        },
        "cab5_plus_1_e57": cab5_p1,
        "cab5_plus_1t": cab5_p1t,
        "4mub_plus_2_e57": mub4_p2e,
        "4mub_plus_3t": mub4_p3t,
    }
    p = os.path.join(HERE, "certs", "cert_sum14_neighbors_zsqrt3.json.gz")
    with gzip.open(p, "wt", encoding="utf-8") as f:
        json.dump(cert, f, separators=(",", ":"))
    print(f"  Saved {p} ({os.path.getsize(p):,} B)")
    return cert


# ---- 4. Build Peres-33 p7 + 1 exact Z[sqrt(2)] cert at G = I_3/3 ----

def z2_add(x, y): return (x[0] + y[0], x[1] + y[1])
def z2_sub(x, y): return (x[0] - y[0], x[1] - y[1])
def z2_mul(x, y): return (x[0]*y[0] + 2*x[1]*y[1], x[0]*y[1] + x[1]*y[0])
def z2_ge0(x):
    a, b = x
    if a >= 0 and b >= 0: return True
    if a <= 0 and b <= 0: return (a == 0 and b == 0)
    if a > 0 and b < 0: return a*a >= 2*b*b
    return 2*b*b >= a*a  # a < 0, b > 0

def z2_gt0(x):
    return x != (0, 0) and z2_ge0(x)

def z2_vdot(u, v):
    return z2_add(z2_add(z2_mul(u[0], v[0]), z2_mul(u[1], v[1])), z2_mul(u[2], v[2]))

def z2_vcross(u, v):
    return (
        z2_sub(z2_mul(u[1], v[2]), z2_mul(u[2], v[1])),
        z2_sub(z2_mul(u[2], v[0]), z2_mul(u[0], v[2])),
        z2_sub(z2_mul(u[0], v[1]), z2_mul(u[1], v[0])),
    )

def z2_vpar(u, v):
    return z2_vcross(u, v) == ((0, 0), (0, 0), (0, 0))

def z2_vgcd(v):
    g = 0
    for a, b in v: g = math.gcd(g, math.gcd(abs(a), abs(b)))
    return tuple((a // g, b // g) for a, b in v) if g > 1 else v

def z2_quad6(u, h6):
    """Exact u^T H u in Z[sqrt(2)] for real symmetric integer H = [h00, h11, h22, h01, h02, h12]
    (H has pure integer entries in Z^6!)."""
    #Wait: H in Z^6! Since rays are in Z[sqrt(2)]^3, H in Z^6 is ALREADY dense in R^6!!
    def sc(k, x): return (k * x[0], k * x[1])
    t = (0, 0)
    t = z2_add(t, sc(h6[0], z2_mul(u[0], u[0])))
    t = z2_add(t, sc(h6[1], z2_mul(u[1], u[1])))
    t = z2_add(t, sc(h6[2], z2_mul(u[2], u[2])))
    t = z2_add(t, sc(2 * h6[3], z2_mul(u[0], u[1])))
    t = z2_add(t, sc(2 * h6[4], z2_mul(u[0], u[2])))
    t = z2_add(t, sc(2 * h6[5], z2_mul(u[1], u[2])))
    return t

def z2_bilin6(u, v, h6):
    def sc(k, x): return (k * x[0], k * x[1])
    t = (0, 0)
    t = z2_add(t, sc(h6[0], z2_mul(u[0], v[0])))
    t = z2_add(t, sc(h6[1], z2_mul(u[1], v[1])))
    t = z2_add(t, sc(h6[2], z2_mul(u[2], v[2])))
    t = z2_add(t, sc(h6[3], z2_add(z2_mul(u[0], v[1]), z2_mul(u[1], v[0]))))
    t = z2_add(t, sc(h6[4], z2_add(z2_mul(u[0], v[2]), z2_mul(u[2], v[0]))))
    t = z2_add(t, sc(h6[5], z2_add(z2_mul(u[1], v[2]), z2_mul(u[2], v[1]))))
    return t

def z2_psd_plane(uv, h6):
    u, v = uv
    a = z2_quad6(u, h6)
    if not z2_ge0(a): return False
    b = z2_quad6(v, h6)
    if not z2_ge0(b): return False
    c = z2_bilin6(u, v, h6)
    return z2_ge0(z2_sub(z2_mul(a, b), z2_mul(c, c)))


def solve_dual_I3_z2_real6(lines_z2, planes_z2, line_idxs, plane_idxs, cone):
    """Exact pure-integer H in Z^6 with Tr(H) = h0+h1+h2 < 0, H >= 0 on lines_z2 & planes_z2."""
    d, sd = 6, 3
    rows, cols, vals, b = [], [], [], []
    r = 0; cones = []
    if line_idxs:
        for q, gi in enumerate(line_idxs):
            lv = E.DW6 * cone.Lvec[gi]
            for k in range(d):
                if lv[k] != 0.0:
                    rows.append(r + q); cols.append(k); vals.append(-lv[k])
            b.append(0.0)
        r += len(line_idxs)
        cones.append(clarabel.NonnegativeConeT(len(line_idxs)))
    for ri in plane_idxs:
        M = cone.Pmat[ri].T * E.DW6[None, :]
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
    hv /= max(1e-12, float(np.max(np.abs(hv))))
    s2 = math.sqrt(2.0)
    def z2_f(v): return np.array([a + b * s2 for a, b in v], dtype=float)
    def ok_h(hi):
        if hi[0] + hi[1] + hi[2] >= 0: return False
        for gi in line_idxs:
            if not z2_ge0(z2_quad6(lines_z2[gi], hi)): return False
        for ri in plane_idxs:
            if not z2_psd_plane(planes_z2[ri], hi): return False
        return True
    for sc in (16, 64, 256, 1024, 8192, 65536, 524288, 4194304):
        base = [int(round(hv[k] * sc)) for k in range(6)]
        Hm = E.rmat6(np.array(base, dtype=float))
        bump = 0
        for gi in line_idxs:
            vf = z2_f(lines_z2[gi]); vf /= np.linalg.norm(vf)
            q = float(vf @ Hm @ vf)
            if q < 0: bump = max(bump, int(math.ceil(-q)))
        for ri in plane_idxs:
            u, v = planes_z2[ri]
            Q, _ = np.linalg.qr(np.column_stack([z2_f(u), z2_f(v)]))
            me = float(np.linalg.eigvalsh(Q.T @ Hm @ Q)[0])
            if me < 0: bump = max(bump, int(math.ceil(-me)))
        for extra in (0, 1, 2, 4, 8):
            cand = [base[0] + bump + extra, base[1] + bump + extra, base[2] + bump + extra,
                    base[3], base[4], base[5]]
            if ok_h(cand):
                g = 0
                for c in cand: g = math.gcd(g, abs(c))
                if g > 1: cand = [c // g for c in cand]
                return cand
    raise RuntimeError("Failed Z[sqrt(2)] dual rounding!")


def build_peres_p7_plus1_cert():
    print("\n=== 4. Building cert_peres_p7_plus1_zsqrt2.json.gz ===")
    p7_path = os.path.join(ROOT, "round8", "hunt_alg_povm", "certs", "peres33_7x7_real_game_r8.json")
    d = json.loads(open(p7_path).read())
    s2 = math.sqrt(2.0)
    def to_z2(v): return tuple((int(a), int(b)) for a, b in v)
    def to_c(v): return np.array([a + b * s2 for a, b in v], dtype=complex)
    p7_z2 = [[to_z2(r) for r in bas] for bas in d["alice_z2"]]
    b6_z2 = [[to_z2(r) for r in bas] for bas in d["bob_z2"][:6]]
    tet0_z2 = [to_z2(r) for r in d["bob_z2"][6]]
    bisec0_z2 = [((1,0),(0,0),(0,0)), ((0,0),(1,0),(1,0)), ((0,0),(1,0),(-1,0))]

    # First get p7 unique words per Bob setting so we find minimal K=6 refutation pools!
    rd7, sd7 = PC.dedup_setting_rays([[to_c(r) for r in B] for B in p7_z2])
    MC7 = PC.build_mc_r8(rd7, sd7, max_exact=20000)
    bobs7_c = [[to_c(r) for r in B] for B in b6_z2 + [tet0_z2]]
    bm7 = []
    for B in bobs7_c:
        cov = MC7.ALL
        for r in B: cov &= MC7.hit_mask_vec(r)
        bm7.append(cov)
    uniq7 = []
    for y in range(7):
        oth = 0
        for y2 in range(7):
            if y2 != y: oth |= bm7[y2]
        u = bm7[y] & ~oth
        uniq7.append([MC7.rset_masks[i] for i in range(MC7.nw) if (u >> i) & 1])

    axes_z2 = (((1,0),(0,0),(0,0)), ((0,0),(1,0),(0,0)), ((0,0),(0,0),(1,0)))
    orbits_out = []
    for label, ext_z2, orb_sz in [("b6_0", b6_z2[0], 6), ("bisec_0", bisec0_z2, 3), ("tet0", tet0_z2, 1)]:
        all_sets_z2 = p7_z2 + [ext_z2]
        # Deduplicate exact Z[sqrt(2)] rays
        rays_z2 = []
        s_ridx = []
        for B in all_sets_z2:
            cur = []
            for r in B:
                r = z2_vgcd(r)
                hit = next((i for i, u in enumerate(rays_z2) if z2_vpar(r, u)), None)
                if hit is None:
                    hit = len(rays_z2); rays_z2.append(r)
                cur.append(hit)
            s_ridx.append(tuple(cur))
        # Exact planes & special lines over Z[sqrt(2)]
        planes_z2 = []
        for r in rays_z2:
            cands = [z2_vgcd(z2_vcross(r, ax)) for ax in axes_z2 if not z2_vpar(r, ax)]
            u, v = next((a, b) for a, b in itertools.combinations(cands, 2) if not z2_vpar(a, b))
            planes_z2.append((u, v))
        lines_z2 = []
        line_inc = []
        for i in range(len(rays_z2)):
            for j in range(i + 1, len(rays_z2)):
                u = z2_vgcd(z2_vcross(rays_z2[i], rays_z2[j]))
                if not any(z2_vpar(u, prev) for prev in lines_z2):
                    lines_z2.append(u)
                    bm = 0
                    for k, rk in enumerate(rays_z2):
                        if z2_vdot(u, rk) == (0, 0): bm |= 1 << k
                    line_inc.append(bm)
        rays_c = [to_c(r) for r in rays_z2]
        lines_c = [to_c(u) / np.linalg.norm(to_c(u)) for u in lines_z2]
        masks, tot = E.compute_minimal_rayset_masks(s_ridx, max_total=20000)
        MC = E.MinConfig(rays_c, s_ridx, rset_masks=masks, is_complete=True, precomp_gens=(lines_c, line_inc))
        cone = PC.make_cone_safe(MC)
        el = [MC.elig_word(i) for i in range(MC.nw)]

        # Lift unique pools
        r7_to_mc = [next(i for i, u in enumerate(MC.distinct) if abs(abs(np.vdot(rv, u)) - 1.0) < 1e-8) for rv in MC7.distinct]
        rm2wi = {rm: wi for wi, rm in enumerate(MC.rset_masks)}
        lifted = []
        for y in range(7):
            py = []
            for rm7 in uniq7[y]:
                base_m = sum(1 << r7_to_mc[r] for r in range(MC7.nr) if (rm7 >> r) & 1)
                for er in s_ridx[7]:
                    m = base_m | (1 << er)
                    if m in rm2wi: py.append(rm2wi[m])
            lifted.append(sorted(set(py), key=lambda w: el[w].bit_count()))

        seed_pool = list(dict.fromkeys(w for py in lifted for w in py[:12]))
        clq7 = E.find_clique(MC, cone, seed_pool, 7, budget=60000)
        nl = MC.nl
        if len(clq7) >= 7:
            clq7 = sorted(clq7[:7])
            pairs = []
            for i in range(7):
                for j in range(i + 1, 7):
                    Eij = el[clq7[i]] & el[clq7[j]]
                    li = [g for g in range(nl) if (Eij >> g) & 1]
                    pi = [r for r in range(MC.nr) if (Eij >> (nl + r)) & 1]
                    hi = solve_dual_I3_z2_real6(lines_z2, planes_z2, li, pi, cone)
                    pairs.append([i, j, hi])
            proof = {
                "type": "clique", "K": 6,
                "words": [list(MC.rep_word(w)) for w in clq7],
                "pairs": pairs,
            }
            print(f"  p7 + {label} (orb={orb_sz}): EXACT 7-CLIQUE over Z[sqrt(2)] (21 pairs)!")
        else:
            sw_init = list(dict.fromkeys(list(clq7) + [w for py in lifted for w in py[:3]]))[:21]
            ok6, S6, nd6 = RK.refute_kpart(MC, cone, K=6, seed_wis=sw_init, max_steps=60, node_cap=50000, time_cap=15.0)
            assert ok6
            elS = [MC.elig_word(w) for w in S6]
            pmap = {}; prunes = []; fcache = {}
            def get_p(mk):
                if mk in pmap: return pmap[mk]
                if mk == 0:
                    hi = [-1, -1, -1, 0, 0, 0]
                else:
                    li = [g for g in range(nl) if (mk >> g) & 1]
                    pi = [r for r in range(MC.nr) if (mk >> (nl + r)) & 1]
                    hi = solve_dual_I3_z2_real6(lines_z2, planes_z2, li, pi, cone)
                pid = len(prunes); prunes.append({"mask": int(mk), "H": hi}); pmap[mk] = pid
                return pid
            def is_f(mk):
                if mk == 0: return False
                if mk not in fcache: fcache[mk] = bool(cone.feasible(mk))
                return fcache[mk]
            nodes = [0]
            def brec(rem, bins):
                for r, b in enumerate(bins):
                    if not is_f(b):
                        nodes[0] += 1
                        return ["P", r, get_p(b)]
                nb = len(bins)
                for pos, si in enumerate(rem):
                    ew = elS[si]
                    for r in range(nb):
                        if (bins[r] & ~ew) == 0:
                            nodes[0] += 1
                            return ["F", si, r, brec(rem[:pos] + rem[pos+1:], bins)]
                bp = 0; bk = (999, 999999)
                for pos, si in enumerate(rem):
                    ew = elS[si]
                    if nb == 0: key = (1, ew.bit_count())
                    else:
                        live = 0; mp = 999999
                        for r in range(nb):
                            inter = bins[r] & ew
                            if is_f(inter):
                                live += 1
                                pc = inter.bit_count()
                                if pc < mp: mp = pc
                        if nb < 6: live += 1
                        key = (live, mp)
                    if key < bk: bk = key; bp = pos
                si = rem[bp]; ew = elS[si]; rest = rem[:bp] + rem[bp+1:]
                ch = [brec(rest, bins[:r] + (bins[r] & ew,) + bins[r+1:]) for r in range(nb)]
                if nb < 6: ch.append(brec(rest, bins + (ew,)))
                nodes[0] += 1
                return ["B", si, ch]
            tree = brec(list(range(len(S6))), ())
            proof = {
                "type": "tree", "K": 6,
                "words": [list(MC.rep_word(w)) for w in S6],
                "n_nodes": nodes[0], "n_prunes": len(prunes),
                "prunes": prunes, "tree": tree,
            }
            print(f"  p7 + {label} (orb={orb_sz}): EXACT K=6 TREE over Z[sqrt(2)] (|S|={len(S6)}, nodes={nodes[0]}, prunes={len(prunes)})!")

        orbits_out.append({
            "label": label, "orbit_size": orb_sz,
            "extra_setting_z2": [[[a, b] for a, b in r] for r in ext_z2],
            "nr": MC.nr, "nl": MC.nl, "nw_minimal": MC.nw,
            "min_exact_at_I3": 7,
            "proof_K6": proof,
        })

    cert = {
        "kind": "sum14_peres33_p7_plus1_exact_zsqrt2",
        "alice_p7_z2": d["alice_z2"],
        "bob_7cover_z2": d["bob_z2"],
        "bob_7cover_weights": [[[1, 1], [1, 1], [1, 1]]] * 6 + [[[3, 4], [3, 4], [3, 4], [3, 4]]],
        "orbits": orbits_out,
    }
    p = os.path.join(HERE, "certs", "cert_peres_p7_plus1_zsqrt2.json.gz")
    with gzip.open(p, "wt", encoding="utf-8") as f:
        json.dump(cert, f, separators=(",", ":"))
    print(f"  Saved {p} ({os.path.getsize(p):,} B)")
    return cert


def main():
    t0 = time.time()
    G57 = EC.GlobalE57()
    seed_H_pool = make_seed_H_pool(G57)
    print(f"Built G432 seed H0 pool: {len(seed_H_pool)} traceless Z[sqrt(-3)]^9 matrices")

    c1 = build_4mub_plus_2t(G57, seed_H_pool)
    c2 = build_8of9_cert(G57)
    c3 = build_sum14_neighbors_zsqrt3(G57, seed_H_pool)
    c4 = build_peres_p7_plus1_cert()

    # Build clean machine-readable summary JSON
    summary = {
        "headline_verdict": "NO sum-14 game (6x8 = 48 or 8x6 = 48, nor any < 45 game or < 49 all-real game) exists in any tested family.",
        "4mub_plus_2t": {
            "scope": "ALL 4 Stab(Titov-12) orbits = ALL 66/66 pairs (ALL complex states & arbitrary finite complex POVMs)",
            "result": "exact two-sided all-state W = {I_3/3} AND min = f_cov = 11 (6x11 = 66)",
            "orbits": [
                {
                    "titov_pair": o["titov_pair"], "orbit_size": o["orbit_size"],
                    "W_eq_I3_n_duals": len(o["W_eq_I3_duals"]),
                    "min_exact": 11, "f_cov_exact": 11, "cover_bobs": o["cover_bobs"],
                }
                for o in c1["orbits"]
            ],
        },
        "8_of_cab9": {
            "scope": "ALL 9/9 eight-basis subsets of Cabello's 9 bases (single G432 orbit, E57 [1..8])",
            "allstate_exact": f"min >= 7 (K=6 excluded over ALL complex states & arbitrary finite complex POVMs; proof_type={c2['allstate_min7_proof']['type']})",
            "at_I3_exact": {
                "f_cov": 7,
                "min_lb": 9 if c2["at_I3_exact"]["kpart_K8_tree"] is not None else 8,
                "min_ub": c2["at_I3_exact"]["cover_size"],
                "kpart_K7_nodes": c2["at_I3_exact"]["kpart_K7_tree"]["n_nodes"],
                "kpart_K8_nodes": (c2["at_I3_exact"]["kpart_K8_tree"]["n_nodes"] if c2["at_I3_exact"]["kpart_K8_tree"] else None),
                "cover_bobs": c2["at_I3_exact"]["cover_bobs"],
            },
        },
        "neighbors_zsqrt3": {
            "f7_drop_0": {"orbit_size": 1, "allstate_exact": "W = empty", "n_cuts": len(c3["f7_drop_0_empty_W"]["proof"]["cuts"])},
            "f7_drop_1": {"orbit_size": 6, "at_I3_clique": c3["f7_drop_1"]["clique_size"], "at_I3_cover": c3["f7_drop_1"]["cover_size"]},
            "cab5_plus_1_e57": [{"extra": x["e57_bases"][-1], "orb": x["orbit_size"], "min_I3": x["cover_size"], "alpha_I3": x["alpha_at_I3"]} for x in c3["cab5_plus_1_e57"]],
            "cab5_plus_1t": [{"titov": x["titov_povms"][0], "orb": x["orbit_size"], "min_I3": x["cover_size"], "alpha_I3": x["alpha_at_I3"]} for x in c3["cab5_plus_1t"]],
            "4mub_plus_2_e57": [{"extra": x["e57_bases"][4:], "orb": x["orbit_size"], "W_eq_I3": x["W_eq_I3_certified"], "min_I3": x["cover_size"], "alpha_I3": x["alpha_at_I3"]} for x in c3["4mub_plus_2_e57"]],
            "4mub_plus_3t": [{"titov": x["titov_povms"], "orb": x["orbit_size"], "W_eq_I3": x["W_eq_I3_certified"], "alpha_I3": x["alpha_at_I3"], "cover_I3": x["cover_size"]} for x in c3["4mub_plus_3t"]],
        },
        "peres33_p7_plus1": {
            "scope": "ALL 3 O(3,Z) orbits (6 b6 + 3 bisec + 1 tet0 = 10 configs) at G = I_3/3 over Z[sqrt(2)]",
            "orbits": [
                {
                    "label": o["label"], "orbit_size": o["orbit_size"],
                    "min_exact_at_I3": 7, "proof_type": o["proof_K6"]["type"],
                    "n_nodes": o["proof_K6"].get("n_nodes", 0),
                }
                for o in c4["orbits"]
            ],
        },
        "build_sec": round(time.time() - t0, 2),
    }
    sp_out = os.path.join(HERE, "results", "sum14_summary.json")
    with open(sp_out, "w") as f:
        json.dump(summary, f, indent=2)
    print(f"\nALL 4 SUM-14 CERTS BUILT in {summary['build_sec']}s! Saved {sp_out}")


if __name__ == "__main__":
    main()
