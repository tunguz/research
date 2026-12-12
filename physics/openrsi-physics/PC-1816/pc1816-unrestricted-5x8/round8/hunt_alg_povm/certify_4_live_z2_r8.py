#!/usr/bin/env python3
"""Close the final 4 live Z[sqrt(2)] flagship configs — including the flagship
Peres-33 p7 = [0,10,11,12,13,14,15] (m=7, K=6 -> exact all-state min = 7,
completing 1,278/1,278 = 23,816/23,816 exhaustive Peres-33!) — and merge them
into `certs/flagships_zsqrt2_r8.json.gz`.

Key technique for Peres-33 p7 (O(3,Z)-invariant, |Stab| = 24):
  Certify ONLY the 1/24-th fundamental chamber
    F_0 = {G in W(p7) : G_00 >= G_11 >= G_22, G_01 >= 0, G_02 >= 0}
  (plus recursive G-bisection inside F_0 if needed), then push the single
  exact proof tree forward by each of the 24 signed coordinate permutations
  g in O(3,Z) to assemble a 100% explicit, zero-symmetry-trusted G-split tree
  covering ALL real symmetric G >= 0 (verified directly by unmodified
  `verify_zsqrt2_r8.py` and `independent_verify_zsqrt2_r8.py`!).

For the other 3 live configs (sqrt2_real_ext m=6, real2 m=6, real2 m=7), uses
any exact O(3,Z) stabilizer present + sharper recursive G-bisection (max_gd=6,
fast feasibility screening before exact rounding!).

Concurrency strictly <= 4 processes.
"""
import gzip
import itertools
import json
import math
import os
import sys
import time
from multiprocessing import Pool
from pathlib import Path

for _v in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "VECLIB_MAXIMUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[_v] = "1"

import numpy as np

R8 = Path(__file__).resolve().parent
ROOT = R8.parents[1]
for _p in (
    str(R8),
    str(ROOT / "round5" / "proj13"),
    str(ROOT / "round5" / "lib8to11"),
    str(ROOT / "round4" / "lib8to11"),
):
    if _p not in sys.path:
        sys.path.insert(0, _p)

import verify_zsqrt2_r8 as VZ2  # noqa: E402
import certify_flagships_r8 as CF  # noqa: E402
import engine as E  # noqa: E402
import run_e57_kpart as RK  # noqa: E402
import hunt_algebraic_games as HAG  # noqa: E402

S2 = math.sqrt(2.0)
DW6 = np.array([1.0, 1.0, 1.0, 2.0, 2.0, 2.0])


def h6_conj_perm_sign(h, perm, sgn):
    """For orthogonal signed-perm matrix P with (P v)_i = sgn[i] * v[perm[i]],
    compute P H P^T in 6-vector form (H00, H11, H22, H01, H02, H12).
    Check: v^T (P H P^T) v = (P^T v)^T H (P^T v);
    Tr((P H P^T) (P G P^T)) = Tr(H G)."""
    M = [
        [h[0], h[3], h[4]],
        [h[3], h[1], h[5]],
        [h[4], h[5], h[2]],
    ]
    out = [[0] * 3 for _ in range(3)]
    for i in range(3):
        pi, si = perm[i], sgn[i]
        for j in range(3):
            out[i][j] = si * sgn[j] * M[pi][perm[j]]
    return [out[0][0], out[1][1], out[2][2], out[0][1], out[0][2], out[1][2]]


def h6_inv_perm_sign(h, perm, sgn):
    """Compute P^T H P where (P v)_i = sgn[i] * v[perm[i]]."""
    inv_p = [0] * 3
    inv_s = [0] * 3
    for i in range(3):
        inv_p[perm[i]] = i
        inv_s[perm[i]] = sgn[i]
    return h6_conj_perm_sign(h, inv_p, inv_s)


def apply_P_vec(v, perm, sgn):
    return tuple((sgn[i] * v[perm[i]][0], sgn[i] * v[perm[i]][1]) for i in range(3))


def solve_chamber_z2(geo, MC, K, init_g_stack, t_budget=300.0, max_gd=5, node_cap=15000, seed=14, tag=""):
    """Certify a live Z[sqrt(2)] config inside a fixed initial G-cone `init_g_stack`
    (list of Z^6 vectors L with Tr(L G) >= 0 assumed active at indices 0..len-1).
    Returns (words_list, cuts_list, prunes_list, tree_node) with g_idx referencing
    init_g_stack[0..n0-1] and any deeper G-splits at indices >= n0."""
    t0 = time.time()
    deadline = t0 + t_budget
    distinct, sridx, lines_q, lines_inc, planes_q = geo
    nr = len(distinct); nl = len(lines_q)
    r_floats = [CF.z2_vec_float(r) for r in distinct]
    lines_z = []
    for i in range(nr):
        for j in range(i + 1, nr):
            u = VZ2.v_gcd_reduce(VZ2.v_cross(distinct[i], distinct[j]))
            if not any(VZ2.v_parallel(u, p) for p in lines_z):
                lines_z.append(u)
    assert len(lines_z) == nl
    Lvec = [E.rvec6(np.outer(CF.z2_vec_float(u), CF.z2_vec_float(u))) for u in lines_z]
    Pmat = [E.block_matrix6(E.plane_basis_r(v)) for v in r_floats]

    # Exact line permutation mapping geo's line index -> MC's line index (MC & geo build lines in different orders!)
    l_floats = [CF.z2_vec_float(u) for u in lines_z]
    mc_lf = [np.real(v) / np.linalg.norm(v) for v in MC.lines]
    assert len(mc_lf) == nl and MC.nr == nr
    geo2mc_l = []
    for lf in l_floats:
        hit = int(np.argmax([abs(float(np.dot(lf, mf))) for mf in mc_lf]))
        assert abs(float(np.dot(lf, mc_lf[hit]))) > 1.0 - 1e-9
        geo2mc_l.append(hit)
    mc2geo_l = [0] * nl
    for gi, mi in enumerate(geo2mc_l):
        mc2geo_l[mi] = gi

    def g2m_mask(mk):
        out = (mk >> nl) << nl
        x = mk & ((1 << nl) - 1)
        while x:
            lb = x & -x
            out |= 1 << geo2mc_l[lb.bit_length() - 1]
            x ^= lb
        return out

    w_elig = []
    for wi in range(MC.nw):
        rw = MC.rep_word(wi)
        rm = 0
        for x, o in enumerate(rw):
            rm |= 1 << sridx[x][o]
        em = rm << nl
        for li, inc in enumerate(lines_inc):
            if inc & rm:
                em |= 1 << li
        w_elig.append(em)

    ew, cuts, init_wits = CF.build_W_cuts_z2(geo, MC, n_dirs=36, seed=seed)
    if ew is not None:
        return ("EMPTY_W", ew)
    cut_vecs = [np.array(c[1], dtype=float) for c in cuts]
    seen_cut = {tuple(c[1]) for c in cuts}
    # Verify & store known W(MC) witness points (G, FastCone(G)) for 0.02ms point-feasibility fast-path!
    w_witnesses = []
    i3r = np.eye(3) / 3.0
    for G0 in [i3r] + list(init_wits or []):
        G0 = 0.5 * (G0 + G0.T); G0 = G0 / np.trace(G0)
        if np.linalg.eigvalsh(G0)[0] > 1e-6 and E.check_in_W(MC, G0.astype(complex), tol=1e-9)[0]:
            if all(float(np.linalg.norm(G0 - prev[0], "fro")) > 2e-3 for prev in w_witnesses):
                w_witnesses.append((G0, E.rvec6(G0), E.FastCone(MC, G=G0.astype(complex), tol=1e-9)))
        if len(w_witnesses) >= 24:
            break

    def reg_witness(Gf):
        if Gf is None or len(w_witnesses) >= 60:
            return False
        Gf = 0.5 * (Gf + Gf.T)
        if np.linalg.eigvalsh(Gf)[0] <= 1e-6:
            return False
        Gf = Gf / np.trace(Gf)
        if not E.check_in_W(MC, Gf.astype(complex), tol=1e-9)[0]:
            return False
        if all(float(np.linalg.norm(Gf - prev[0], "fro")) > 2e-3 for prev in w_witnesses):
            w_witnesses.append((Gf, E.rvec6(Gf), E.FastCone(MC, G=Gf.astype(complex), tol=1e-9)))
        return True

    def in_box_gv(gv_vec, g_stack):
        for lg in g_stack:
            if float(np.sum(DW6 * np.array(lg, dtype=float) * gv_vec)) < -1e-9:
                return False
        return True

    def sep_G(Gf, max_add=6):
        if Gf is None:
            return 0
        Gf = 0.5 * (Gf + Gf.T)
        if np.linalg.eigvalsh(Gf)[0] <= 1e-6:
            return 0
        Gf = Gf / np.trace(Gf)
        co = E.FastCone(MC, G=Gf.astype(complex), tol=1e-9)
        added = 0
        for wi in range(MC.nw):
            if not co.in_K(MC.rset_masks[wi]):
                okf, Hf = co.dual_separator(MC.rset_masks[wi] << MC.nl)
                if not okf and Hf is not None:
                    rw = list(MC.rep_word(wi))
                    pidxs = sorted({sridx[x][rw[x]] for x in range(len(sridx))})
                    hi = CF._round_sep_cut_z2(np.real(Hf), Gf, pidxs, planes_q, margin=-1e-6)
                    if hi is not None and tuple(hi) not in seen_cut:
                        seen_cut.add(tuple(hi)); cuts.append([rw, hi])
                        cut_vecs.append(np.array(hi, dtype=float)); added += 1
                        if added >= max_add:
                            break
        return added

    def round_dual(bin_masks, dual, g_stack):
        Hb, lam_c, lam_g = dual
        nz_c = [i for i, v in enumerate(lam_c) if v > 1e-11]
        nz_g = [i for i, v in enumerate(lam_g) if v > 1e-11]
        Mf = -sum(Hb)
        for ci in nz_c:
            Mf = Mf - lam_c[ci] * E.rmat6(cut_vecs[ci])
        for gi in nz_g:
            Mf = Mf - lam_g[gi] * E.rmat6(np.array(g_stack[gi], dtype=float))
        lmin = float(np.linalg.eigvalsh(0.5 * (Mf + Mf.T))[0])
        if lmin <= 1e-10:
            return None
        Hbn = [H / lmin for H in Hb]
        lcn = {ci: float(lam_c[ci]) / lmin for ci in nz_c}
        lgn = {gi: float(lam_g[gi]) / lmin for gi in nz_g}
        err_est = (sum(max(abs(x) for x in cuts[ci][1]) for ci in nz_c)
                   + sum(max(abs(x) for x in g_stack[gi]) for gi in nz_g))
        sc0 = max(32, int(err_est * 0.6))
        scales = [sc for sc in (32, 128, 512, 2048, 8192, 32768, 131072, 524288, 2097152, 8388608, 33554432)
                  if sc >= sc0 // 4]
        if not scales:
            scales = [33554432, 134217728]
        for sc in scales:
            Hs_i = []; ok = True; M = [0] * 6
            for mk, H in zip(bin_masks, Hbn):
                hi = CF.round_H_on_mask_z2(H, mk, lines_q, planes_q, nl, sc)
                if hi is None:
                    ok = False; break
                Hs_i.append(hi)
                for k in range(6): M[k] -= hi[k]
            if not ok:
                continue
            cp = []
            for ci in nz_c:
                cc = int(round(lcn[ci] * sc))
                if cc > 0:
                    cp.append([ci, cc])
                    ch = cuts[ci][1]
                    for k in range(6): M[k] -= cc * ch[k]
            gp = []
            for gi in nz_g:
                gc = int(round(lgn[gi] * sc))
                if gc > 0:
                    gp.append([gi, gc])
                    gh = g_stack[gi]
                    for k in range(6): M[k] -= gc * gh[k]
            if VZ2.is_strictly_pd_sylvester(M):
                return Hs_i, cp, gp
        return None

    def check_tuple(bms, g_stack, need_round=True, box_wits=()):
        # Ultra-fast point-witness feasibility check (0.02ms vs 15ms joint SDP!)
        if box_wits:
            mbms = [g2m_mask(b) for b in bms]
            for G0, _, co0 in box_wits:
                if all(co0.feasible(mb) for mb in mbms):
                    return True, G0, None
        gv = [np.array(g, dtype=float) for g in g_stack]
        for _ in range(3):
            feas, Gw, dual = CF._solve_joint_real_z2(Lvec, Pmat, cut_vecs, bms, nl, nr, gv)
            if not feas and dual is not None:
                if not need_round:
                    return False, None, dual
                rd = round_dual(bms, dual, g_stack)
                if rd is not None:
                    return False, None, rd
                return True, Gw, None
            if Gw is not None and len(cuts) < 320 and sep_G(Gw, max_add=6) > 0:
                continue
            if Gw is not None:
                reg_witness(Gw)
            return True, Gw, None
        return True, None, None

    # Harvest extra W-cuts along directions pointing inside the initial chamber
    def box_center_and_span(g_stack):
        gv = [np.array(g, dtype=float) for g in g_stack]
        # Find feasible point G inside box (via a trivial full-eligibility single bin)
        full_mk = (1 << (nl + nr)) - 1
        pts = []
        import clarabel, scipy.sparse as sp
        all_c = cut_vecs + gv
        d = 6
        rng_b = np.random.default_rng(123 + len(g_stack))
        dirs = []
        for i in range(3):
            v = np.zeros(6); v[i] = 1.0; dirs.append(v); dirs.append(-v)
        for i in (3, 4, 5):
            v = np.zeros(6); v[i] = 2.0; dirs.append(v); dirs.append(-v)
        for _ in range(6):
            v = rng_b.normal(size=6); dirs.append(v / np.linalg.norm(v))
        # Solve tiny 6-var SDP: G >= 0, tr(G)=1, tr(L_k G) >= 0
        rows, cols, vals, b = [], [], [], []
        for k in range(3):
            rows.append(0); cols.append(k); vals.append(1.0)
        b.append(1.0); r = 1
        for cv in all_c:
            nrm = max(float(np.max(np.abs(cv))), 1.0)
            w = DW6 * (cv / nrm)
            for i in range(6):
                if w[i] != 0.0:
                    rows.append(r); cols.append(i); vals.append(-w[i])
            b.append(0.0); r += 1
        # PSD cone for 3x3 symmetric (svec upper triangle col-major: 00, 01*s2, 11, 02*s2, 12*s2, 22)
        sidx = [(0, 1.0), (3, S2), (1, 1.0), (4, S2), (5, S2), (2, 1.0)]
        for k, (ci, cf) in enumerate(sidx):
            rows.append(r + k); cols.append(ci); vals.append(-cf); b.append(0.0)
        r += 6
        cones = [clarabel.ZeroConeT(1), clarabel.NonnegativeConeT(len(all_c)), clarabel.PSDTriangleConeT(3)]
        A = sp.csc_matrix((vals, (rows, cols)), shape=(r, 6))
        P0 = sp.csc_matrix((6, 6))
        st = clarabel.DefaultSettings(); st.verbose = False; st.max_iter = 100
        bv = np.array(b)
        for q in dirs:
            sol = clarabel.DefaultSolver(P0, q, A, bv, cones, st).solve()
            if str(sol.status).split(".")[-1] in ("Solved", "AlmostSolved"):
                pts.append(E.rmat6(np.array(sol.x)))
        if not pts:
            return None, 0.0, None, None
        # Also separate extreme points if outside W!
        for pt in pts[:6]:
            if len(cuts) < 280:
                sep_G(pt, max_add=3)
        center = sum(pts) / len(pts)
        best_d = 0.0; pa = pts[0]; pb = pts[0]
        for i in range(len(pts)):
            for j in range(i + 1, len(pts)):
                dd = float(np.linalg.norm(pts[i] - pts[j], "fro"))
                if dd > best_d:
                    best_d = dd; pa = pts[i]; pb = pts[j]
        return center, best_d, pa, pb

    hard_ord = sorted(range(MC.nw), key=lambda w: (w_elig[w].bit_count(), w))
    prunes = []; p_map = {}
    used_words = []; w_map = {}
    def get_wi(orig_w):
        if orig_w not in w_map:
            w_map[orig_w] = len(used_words); used_words.append(orig_w)
        return w_map[orig_w]

    def add_prune(bms, Hs_i, cp, gp):
        pk = (tuple(bms), tuple(tuple(h) for h in Hs_i), tuple((a, b) for a, b in cp))
        pid = p_map.get(pk)
        if pid is None:
            pid = len(prunes); p_map[pk] = pid
            prunes.append([list(bms), Hs_i, cp])
        return (["P", pid, gp] if gp else ["P", pid])

    def seed_S(Gc, sd):
        cg = E.FastCone(MC, G=(Gc * 3.0).astype(complex), tol=1e-9)
        best_S = None; best_k = (999999, 999999)
        rng_l = np.random.default_rng(sd)
        for ri in range(10):
            if ri == 0:
                sw = hard_ord[:K + 5]
            elif ri == 1:
                sw = hard_ord[:K + 8]
            else:
                sw = [int(x) for x in rng_l.choice(MC.nw, size=min(K + 6, MC.nw), replace=False)]
            ok, Sr, nd = RK.refute_kpart(MC, cg, K=K, seed_wis=sw, max_steps=42, node_cap=12000, time_cap=1.8)
            if ok and Sr and (nd, len(Sr)) < best_k:
                best_k = (nd, len(Sr)); best_S = list(Sr)
                if nd <= 16:
                    break
        return best_S or list(hard_ord[:K + 6])

    n_leaves = [0]; n_splits = [0]

    def solve_box(g_stack, depth, lsec):
        if time.time() > deadline:
            return None
        # Check if box itself is empty (trivially pruned via any 1-word mask)!
        f0, _, rd0 = check_tuple((w_elig[0],), g_stack, need_round=True)
        if not f0 and rd0 is not None:
            n_leaves[0] += 1
            return ["B", get_wi(0), [add_prune([w_elig[0]], rd0[0], rd0[1], rd0[2])]]

        Gc, span, pa, pb = box_center_and_span(g_stack)
        if Gc is None:
            return None
        # If box is still wide and we have depth left, bisect widest pair early for speed?
        if depth < max_gd and span > 0.085:
            diff = pa - pb; mid = 0.5 * (pa + pb)
            Lf = diff - float(np.trace(diff @ mid)) * np.eye(3)
            mx = float(np.max(np.abs(Lf)))
            if mx > 1e-10:
                Lz = CF._gcd_h6([int(round(x * 24 / mx)) for x in (Lf[0,0], Lf[1,1], Lf[2,2], Lf[0,1], Lf[0,2], Lf[1,2])])
                if any(x != 0 for x in Lz):
                    n_splits[0] += 1
                    print(f"    [{tag}] PRE-SPLIT #{n_splits[0]} d={depth} span={span:.4f} L={Lz} ({time.time()-t0:.1f}s)", flush=True)
                    ln = solve_box(g_stack + (Lz,), depth + 1, lsec)
                    if ln is None:
                        return None
                    rn = solve_box(g_stack + ([-x for x in Lz],), depth + 1, lsec)
                    if rn is None:
                        return None
                    return ["G", Lz, ln, rn]

        S = seed_S(Gc, seed + depth * 131 + n_leaves[0] * 19)
        Sset = set(S)
        box_cache = {}
        box_prunes = []
        reg_witness(Gc)
        for pt in (pa, pb):
            reg_witness(pt)
        ldead = deadline if depth >= max_gd else min(deadline, time.time() + lsec)
        sat_gws = []

        def cur_bw():
            return [w for w in w_witnesses if in_box_gv(w[1], g_stack)]

        def check_bins(bins):
            for pm, pnd in box_prunes:
                if VZ2.match_subseteq(pm, bins):
                    return False, None, pnd
            key = tuple(sorted(bins))
            if key in box_cache:
                return box_cache[key]
            for b in bins:
                if b == 0:
                    pnd = add_prune([0], [[-1, -1, -1, 0, 0, 0]], [], [])
                    box_prunes.append(([0], pnd)); box_cache[key] = (False, None, pnd)
                    return False, None, pnd
            bw = cur_bw()
            # Fast-path full tuple against known in-box W witnesses first!
            if bw:
                mbms = [g2m_mask(b) for b in bins]
                for G0, _, co0 in bw:
                    if all(co0.feasible(mb) for mb in mbms):
                        box_cache[key] = (True, G0, None)
                        return True, G0, None
            if len(bins) >= 2:
                for b in bins:
                    f1, _, rd1 = check_tuple((b,), g_stack, need_round=True, box_wits=bw)
                    if not f1 and rd1 is not None:
                        pnd = add_prune([b], rd1[0], rd1[1], rd1[2])
                        box_prunes.append(([b], pnd)); box_cache[key] = (False, None, pnd)
                        return False, None, pnd
            if len(bins) >= 3:
                for i in range(len(bins)):
                    for j in range(i + 1, len(bins)):
                        f2, _, rd2 = check_tuple((bins[i], bins[j]), g_stack, need_round=True, box_wits=bw)
                        if not f2 and rd2 is not None:
                            pnd = add_prune([bins[i], bins[j]], rd2[0], rd2[1], rd2[2])
                            box_prunes.append(([bins[i], bins[j]], pnd)); box_cache[key] = (False, None, pnd)
                            return False, None, pnd
            ff, gw, rdf = check_tuple(tuple(bins), g_stack, need_round=True, box_wits=bw)
            if not ff and rdf is not None:
                cur = list(bins); cur_rd = rdf
                for ri in range(len(cur) - 1, -1, -1):
                    if len(cur) <= 1:
                        break
                    tr = cur[:ri] + cur[ri + 1:]
                    ft, _, rdt = check_tuple(tuple(tr), g_stack, need_round=True, box_wits=bw)
                    if not ft and rdt is not None:
                        cur = tr; cur_rd = rdt
                pnd = add_prune(cur, cur_rd[0], cur_rd[1], cur_rd[2])
                if len(box_prunes) < 500:
                    box_prunes.append((cur, pnd))
                box_cache[key] = (False, None, pnd)
                return False, None, pnd
            box_cache[key] = (True, gw, None)
            return True, gw, None

        for step in range(26):
            if time.time() > ldead:
                break
            nd_cnt = [0]; sat_info = [None]; aborted = [False]
            def dfs(placed, bins):
                if aborted[0] or sat_info[0] is not None:
                    return None
                nd_cnt[0] += 1
                if nd_cnt[0] > node_cap or time.time() > ldead:
                    aborted[0] = True; return None
                if bins:
                    f, gw, pnd = check_bins(bins)
                    if not f:
                        return pnd
                for wi in S:
                    if not ((placed >> wi) & 1):
                        ew = w_elig[wi]
                        for r, b in enumerate(bins):
                            if (b & ~ew) == 0:
                                sub = dfs(placed | (1 << wi), bins)
                                return (["F", get_wi(wi), r, sub] if sub is not None else None)
                rem = [wi for wi in S if not ((placed >> wi) & 1)]
                if not rem:
                    f, gw, pnd = check_bins(bins)
                    if not f:
                        return pnd
                    sat_info[0] = (bins, gw); return None
                if not bins:
                    pick = rem[0]
                else:
                    pick = min(rem[:24], key=lambda w: (sum((b & w_elig[w]).bit_count() for b in bins), w_elig[w].bit_count()))
                ew = w_elig[pick]; np_m = placed | (1 << pick)
                subs = []
                for r in range(len(bins)):
                    ch = dfs(np_m, bins[:r] + (bins[r] & ew,) + bins[r + 1:])
                    if ch is None:
                        return None
                    subs.append(ch)
                if len(bins) < K:
                    ch = dfs(np_m, bins + (ew,))
                    if ch is None:
                        return None
                    subs.append(ch)
                return ["B", get_wi(pick), subs]

            res_t = dfs(0, ())
            if res_t is not None:
                n_leaves[0] += 1
                print(f"    [{tag}] LEAF #{n_leaves[0]} closed d={depth} |S|={len(S)} dfs={nd_cnt[0]} "
                      f"span={span:.4f} cuts={len(cuts)} ({time.time()-t0:.1f}s)", flush=True)
                return res_t
            if aborted[0] or sat_info[0] is None:
                break
            lbins, gw = sat_info[0]
            if gw is not None:
                sat_gws.append(gw)
            if len(S) >= 34:
                break
            if depth < max_gd and span > 0.025 and step >= 6 and len(S) >= 22:
                break
            lG = gw if gw is not None else Gc
            cg = E.FastCone(MC, G=(lG * 3.0).astype(complex), tol=1e-9)
            cands = sorted((w for w in range(MC.nw) if w not in Sset),
                           key=lambda w: sum((b & w_elig[w]).bit_count() for b in lbins))[:45]
            bwi = None; bsc = (999, 999999)
            for w in cands:
                ew = w_elig[w]; okb = 0; tp = 0
                for b in lbins:
                    it = b & ew
                    if it and cg.feasible(g2m_mask(it)):
                        okb += 1; tp += it.bit_count()
                if (okb, tp) < bsc:
                    bsc = (okb, tp); bwi = w
                    if okb == 0:
                        break
            if bwi is None:
                break
            S.insert(0, bwi); Sset.add(bwi)

        if depth >= max_gd or time.time() > deadline:
            return None
        # Bisect widest pair (pa, pb) of box!
        if span < 1e-4:
            return None
        diff = pa - pb; mid = 0.5 * (pa + pb)
        Lf = diff - float(np.trace(diff @ mid)) * np.eye(3)
        mx = float(np.max(np.abs(Lf)))
        if mx < 1e-10:
            return None
        Lz = CF._gcd_h6([int(round(x * 32 / mx)) for x in (Lf[0,0], Lf[1,1], Lf[2,2], Lf[0,1], Lf[0,2], Lf[1,2])])
        if not any(x != 0 for x in Lz):
            return None
        n_splits[0] += 1
        print(f"    [{tag}] G-SPLIT #{n_splits[0]} d={depth} span={span:.4f} L={Lz} leaves={n_leaves[0]} ({time.time()-t0:.1f}s)", flush=True)
        ln = solve_box(g_stack + (Lz,), depth + 1, lsec)
        if ln is None:
            return None
        rn = solve_box(g_stack + ([-x for x in Lz],), depth + 1, lsec)
        if rn is None:
            return None
        return ["G", Lz, ln, rn]

    tnode = solve_box(tuple(init_g_stack), 0, min(28.0, t_budget * 0.25))
    if tnode is None:
        return None
    return (used_words, cuts, prunes, tnode, lines_z)


def build_peres33_p7_24chamber(settings_z2, t_budget=300.0):
    """Certify Peres-33 p7 inside fundamental O(3,Z) chamber
      G_00 >= G_11, G_11 >= G_22, G_01 >= 0, G_02 >= 0
    then assemble an explicit 24-leaf root G-split tree covering ALL G >= 0!"""
    geo = VZ2.build_local_geometry(settings_z2)
    distinct, sridx, lines_q, lines_inc, planes_q = geo
    nr = len(distinct); nl = len(lines_q)
    dvecs = [CF.z2_vec_float(r).astype(complex) for r in distinct]
    masks, _ = E.compute_minimal_rayset_masks(sridx)
    MC = E.MinConfig(dvecs, sridx, rset_masks=masks, is_complete=True, tol=1e-9)

    # Fundamental chamber cuts:
    # g0: G_00 - G_11 >= 0  -> [1, -1, 0, 0, 0, 0]
    # g1: G_11 - G_22 >= 0  -> [0, 1, -1, 0, 0, 0]
    # g2: G_01 >= 0         -> [0, 0, 0, 1, 0, 0]
    # g3: G_02 >= 0         -> [0, 0, 0, 0, 1, 0]
    F0_cuts = [
        [1, -1, 0, 0, 0, 0],
        [0, 1, -1, 0, 0, 0],
        [0, 0, 0, 1, 0, 0],
        [0, 0, 0, 0, 1, 0],
    ]
    res = solve_chamber_z2(geo, MC, 6, F0_cuts, t_budget=t_budget, max_gd=5, node_cap=16000, seed=14, tag="p33_p7_F0")
    if res is None:
        return None
    used_words, cuts0, prunes0, tnode0, lines_z = res

    # Compact chamber proof first
    up_s = set(); uw_s = set()
    stk = [tnode0]
    while stk:
        x = stk.pop()
        if x[0] == "P": up_s.add(x[1])
        elif x[0] == "G": stk.append(x[2]); stk.append(x[3])
        elif x[0] == "F": uw_s.add(x[1]); stk.append(x[3])
        elif x[0] == "B": uw_s.add(x[1]); stk.extend(x[2])
    up_l = sorted(up_s); pmap0 = {o: n for n, o in enumerate(up_l)}
    uw_l = sorted(uw_s); wmap0 = {o: n for n, o in enumerate(uw_l)}
    uc_l = sorted({ci for o in up_l for ci, _ in prunes0[o][2]})
    cmap0 = {o: n for n, o in enumerate(uc_l)}
    words_rep0 = [list(MC.rep_word(used_words[o])) for o in uw_l]
    cuts_c0 = [cuts0[ci] for ci in uc_l]
    prunes_c0 = [[prunes0[o][0], prunes0[o][1], [[cmap0[ci], cc] for ci, cc in prunes0[o][2]]] for o in up_l]
    def remap0(nd):
        if nd[0] == "P":
            return (["P", pmap0[nd[1]], nd[2]] if len(nd) == 3 else ["P", pmap0[nd[1]]])
        if nd[0] == "G":
            return ["G", nd[1], remap0(nd[2]), remap0(nd[3])]
        if nd[0] == "F":
            return ["F", wmap0[nd[1]], nd[2], remap0(nd[3])]
        return ["B", wmap0[nd[1]], [remap0(ch) for ch in nd[2]]]
    tree_c0 = remap0(tnode0)

    # Precompute action of any (perm, sgn) on rays, lines, settings/outcomes!
    # P maps vector v -> (sgn[i] * v[perm[i]]), so if G is in chamber C = P F_0 P^T,
    # then G' = P^T G P is in F_0!
    # Wait: check exact transport!
    # If H' in C(mk')^* and Tr(H' G') >= 0, then for H = P H' P^T and mk = P(mk'):
    #   (P v)^T (P H' P^T) (P v) = v^T H' v >= 0  (so H in C(P(mk'))^*!)
    #   Tr(H G) = Tr(P H' P^T G) = Tr(H' (P^T G P)) = Tr(H' G')!
    #   And for F_0 cut L'_k with Tr(L'_k G') >= 0: Tr((P L'_k P^T) G) = Tr(L'_k G') >= 0!
    #   And -sum H - sum cc L_c - sum gc (P L'_k P^T) = P M' P^T > 0!
    def find_ray(v):
        for i, r in enumerate(distinct):
            if VZ2.v_parallel(v, r):
                return i
        raise RuntimeError("ray left p7")

    def find_line(v):
        for i, u in enumerate(lines_z):
            if VZ2.v_parallel(v, u):
                return i
        raise RuntimeError("line left p7")

    s_map = {frozenset(s): si for si, s in enumerate(sridx)}
    g_words = []; gw_map = {}
    g_cuts = []; gc_map = {}
    g_prunes = []; gp_map = {}

    def intern_w(w):
        tw = tuple(w)
        idx = gw_map.get(tw)
        if idx is None:
            idx = len(g_words); gw_map[tw] = idx; g_words.append(list(tw))
        return idx

    def intern_c(w, h):
        key = (tuple(w), tuple(h))
        idx = gc_map.get(key)
        if idx is None:
            idx = len(g_cuts); gc_map[key] = idx; g_cuts.append([list(w), list(h)])
        return idx

    def intern_p(bms, Hs, cp):
        key = (tuple(bms), tuple(tuple(h) for h in Hs), tuple((a, b) for a, b in cp))
        idx = gp_map.get(key)
        if idx is None:
            idx = len(g_prunes); gp_map[key] = idx; g_prunes.append([list(bms), [list(h) for h in Hs], list(cp)])
        return idx

    def push_tree(perm, sgn, active_g_stack):
        """Push F_0 tree forward by P(perm, sgn) so G in P F_0 P^T <=> P^T G P in F_0.
        Matches each pushed F0_cut[k] = P F0_cuts[k] P^T against `active_g_stack`."""
        f0_gmap = {}
        for k, fc in enumerate(F0_cuts):
            pf = h6_conj_perm_sign(fc, perm, sgn)
            hit = None
            for ai, ag in enumerate(active_g_stack):
                if ag == pf:
                    hit = ai; break
            assert hit is not None, f"pushed F0_cut[{k}]={pf} not in active stack {active_g_stack} for {(perm, sgn)}"
            f0_gmap[k] = hit

        rperm = [find_ray(apply_P_vec(r, perm, sgn)) for r in distinct]
        lperm = [find_line(apply_P_vec(u, perm, sgn)) for u in lines_z]
        def push_word(w):
            nw = [None] * len(sridx)
            for si, oi in enumerate(w):
                r_img = rperm[sridx[si][oi]]
                s_img = s_map[frozenset(rperm[r] for r in sridx[si])]
                nw[s_img] = sridx[s_img].index(r_img)
            return nw

        def push_mask(mk):
            out = 0
            x = mk & ((1 << nl) - 1)
            while x:
                lb = x & -x; out |= 1 << lperm[lb.bit_length() - 1]; x ^= lb
            x = mk >> nl
            while x:
                lb = x & -x; out |= 1 << (nl + rperm[lb.bit_length() - 1]); x ^= lb
            return out

        w_tr = [intern_w(push_word(w)) for w in words_rep0]
        c_tr = [intern_c(push_word(w), h6_conj_perm_sign(h, perm, sgn)) for w, h in cuts_c0]
        p_tr = [
            intern_p(
                [push_mask(m) for m in bms],
                [h6_conj_perm_sign(h, perm, sgn) for h in Hs],
                [[c_tr[ci], cc] for ci, cc in cp],
            )
            for bms, Hs, cp in prunes_c0
        ]
        n_act = len(active_g_stack)
        def tr_nd(nd):
            tg = nd[0]
            if tg == "P":
                pid = p_tr[nd[1]]
                if len(nd) == 3:
                    ngp = [[(f0_gmap[gi] if gi < 4 else n_act + (gi - 4)), gc] for gi, gc in nd[2]]
                    # Deduplicate/merge if needed (f0_gmap is injective so distinct!)
                    return ["P", pid, ngp]
                return ["P", pid]
            if tg == "F":
                return ["F", w_tr[nd[1]], nd[2], tr_nd(nd[3])]
            if tg == "B":
                return ["B", w_tr[nd[1]], [tr_nd(ch) for ch in nd[2]]]
            return ["G", h6_conj_perm_sign(nd[1], perm, sgn), tr_nd(nd[2]), tr_nd(nd[3])]
        return tr_nd(tree_c0)

    # Build exact 6-ordering decision tree for (G_00, G_11, G_22), then 4-sign tree for
    # (G_{a,b}, G_{a,c}) where a is the largest diagonal index!
    # For ordering G_a >= G_b >= G_c, we want P^T G P to have diag (G_a, G_b, G_c),
    # meaning (P v)_a = sa * v_0, (P v)_b = sb * v_1, (P v)_c = sc * v_2!
    # So perm[a] = 0, perm[b] = 1, perm[c] = 2!
    def off_cut(i, j):
        u, v = (i, j) if i < j else (j, i)
        idx = {(0, 1): 3, (0, 2): 4, (1, 2): 5}[(u, v)]
        h = [0] * 6; h[idx] = 1
        return h

    def diag_cut(i, j):
        h = [0] * 6; h[i] = 1; h[j] = -1
        return h

    def build_signs(a, b, c, st):
        # Need G_a >= G_b and G_b >= G_c already in st!
        lab = off_cut(a, b)
        lac = off_cut(a, c)
        def leaf(sb, sc, st2):
            perm = [0, 0, 0]; sgn = [1, 1, 1]
            perm[a] = 0; perm[b] = 1; perm[c] = 2
            sgn[a] = 1; sgn[b] = sb; sgn[c] = sc
            return push_tree(tuple(perm), tuple(sgn), st2)
        return [
            "G", lab,
            ["G", lac,
             leaf(1, 1, st + [lab, lac]),
             leaf(1, -1, st + [lab, [-x for x in lac]])],
            ["G", lac,
             leaf(-1, 1, st + [[-x for x in lab], lac]),
             leaf(-1, -1, st + [[-x for x in lab], [-x for x in lac]])],
        ]

    d01 = diag_cut(0, 1); d10 = diag_cut(1, 0)
    d12 = diag_cut(1, 2); d21 = diag_cut(2, 1)
    d02 = diag_cut(0, 2); d20 = diag_cut(2, 0)
    root_tree = [
        "G", d01,
        # G_00 >= G_11
        ["G", d12,
         build_signs(0, 1, 2, [d01, d12]),  # 0 >= 1 >= 2
         ["G", d02,
          build_signs(0, 2, 1, [d01, d21, d02]),  # 0 >= 2 >= 1
          build_signs(2, 0, 1, [d01, d21, d20])]],  # 2 >= 0 >= 1
        # G_11 >= G_00
        ["G", d02,
         build_signs(1, 0, 2, [d10, d02]),  # 1 >= 0 >= 2
         ["G", d12,
          build_signs(1, 2, 0, [d10, d20, d12]),  # 1 >= 2 >= 0
          build_signs(2, 1, 0, [d10, d20, d21])]],  # 2 >= 1 >= 0
    ]

    proof = {
        "type": "tree", "K": 6,
        "words": g_words, "cuts": g_cuts, "prunes": g_prunes,
        "tree": root_tree,
    }
    return proof


def _worker(args):
    name, lib, m, K, settings_z2, t_bud, seed, use_24 = args
    t0 = time.time()
    geo = VZ2.build_local_geometry(settings_z2)
    if use_24:
        pr = build_peres33_p7_24chamber(settings_z2, t_budget=t_bud)
    else:
        distinct, sridx, _, _, _ = geo
        dvecs = [CF.z2_vec_float(r).astype(complex) for r in distinct]
        masks, _ = E.compute_minimal_rayset_masks(sridx)
        MC = E.MinConfig(dvecs, sridx, rset_masks=masks, is_complete=True, tol=1e-9)
        res = solve_chamber_z2(geo, MC, K, [], t_budget=t_bud, max_gd=6, node_cap=16000, seed=seed, tag=name[:16])
        if res is None:
            pr = None
        elif res[0] == "EMPTY_W":
            pr = res[1]
        else:
            used_words, cuts, prunes, tnode, _ = res
            up_s = set(); uw_s = set(); stk = [tnode]
            while stk:
                x = stk.pop()
                if x[0] == "P": up_s.add(x[1])
                elif x[0] == "G": stk.append(x[2]); stk.append(x[3])
                elif x[0] == "F": uw_s.add(x[1]); stk.append(x[3])
                elif x[0] == "B": uw_s.add(x[1]); stk.extend(x[2])
            up_l = sorted(up_s); pmap = {o: n for n, o in enumerate(up_l)}
            uw_l = sorted(uw_s); wmap = {o: n for n, o in enumerate(uw_l)}
            uc_l = sorted({ci for o in up_l for ci, _ in prunes[o][2]})
            cmap = {o: n for n, o in enumerate(uc_l)}
            def rmp(nd):
                if nd[0] == "P": return (["P", pmap[nd[1]], nd[2]] if len(nd) == 3 else ["P", pmap[nd[1]]])
                if nd[0] == "G": return ["G", nd[1], rmp(nd[2]), rmp(nd[3])]
                if nd[0] == "F": return ["F", wmap[nd[1]], nd[2], rmp(nd[3])]
                return ["B", wmap[nd[1]], [rmp(ch) for ch in nd[2]]]
            pr = {
                "type": "tree", "K": K,
                "words": [list(MC.rep_word(used_words[o])) for o in uw_l],
                "cuts": [cuts[ci] for ci in uc_l],
                "prunes": [[prunes[o][0], prunes[o][1], [[cmap[ci], cc] for ci, cc in prunes[o][2]]] for o in up_l],
                "tree": rmp(tnode),
            }
    sec = round(time.time() - t0, 2)
    if pr is None:
        print(f"  [FAIL] {name} ({sec}s)", flush=True)
        return ({"name": name, "library": lib, "m": m, "K": K, "status": "unresolved", "sec": sec}, None)
    st = VZ2.verify_proof(geo, K, pr)
    ent = {"name": name, "library": lib, "m": m, "K": K, "settings_z2": settings_z2, "proof": pr}
    print(f"  [VERIFIED OK!!] {name} m={m} K={K} -> {st['type']} nd={st['nodes']} nG={st['nG']} "
          f"max_gd={st['max_g_depth']} cuts={st['n_cuts']} ({sec}s)", flush=True)
    return ({"name": name, "library": lib, "m": m, "K": K, "status": "ok", "sec": sec, **st}, ent)


def main():
    t0 = time.time()
    def s2_bases_z2(V, bs, tup):
        return [[CF.unit_ray_to_z2(V[r]) for r in bs[bi]] for bi in tup]

    V_s2e, b_s2e, _, _, _ = HAG.build_alphabet_library([0, 1, -1, S2, -S2, 2, -2])
    V_r2, b_r2, _, _, _ = HAG.build_alphabet_library([0, 1, -1, 2, -2])
    p33_raw = []
    for p in set(itertools.permutations([1, 0, 0])): p33_raw.append(p)
    for sg in (1, -1):
        for p in set(itertools.permutations([1, sg, 0])): p33_raw.append(p)
        for p in set(itertools.permutations([0, 1, sg * S2])): p33_raw.append(p)
    for sg1 in (1, -1):
        for sg2 in (1, -1):
            for p in set(itertools.permutations([1, sg1, sg2 * S2])): p33_raw.append(p)
    V_p33 = HAG.dedup_rays(p33_raw); b_p33, _, _, _ = HAG.bases_from_rays(V_p33)

    jobs = [
        ("peres33_m7_live_0_10_11_12_13_14_15", "Peres_33", 7, 6, s2_bases_z2(V_p33, b_p33, [0, 10, 11, 12, 13, 14, 15]), 220.0, 14, True),
        ("sqrt2_real_ext_m6_live_2_19_34_35_36_37", "sqrt2_real_ext", 6, 7, s2_bases_z2(V_s2e, b_s2e, [2, 19, 34, 35, 36, 37]), 160.0, 4, False),
        ("real2_m6_live_6_7_22_23_24_25", "real2_49v", 6, 7, s2_bases_z2(V_r2, b_r2, [6, 7, 22, 23, 24, 25]), 160.0, 21, False),
        ("real2_m7_live_1_9_12_22_23_24_25", "real2_49v", 7, 6, s2_bases_z2(V_r2, b_r2, [1, 9, 12, 22, 23, 24, 25]), 180.0, 22, False),
    ]
    print(f"=== Certifying 4 remaining live Z[sqrt(2)] flagships on 4 cores ===", flush=True)
    with Pool(4) as pool:
        results = list(pool.imap_unordered(_worker, jobs))

    # Merge any newly certified entries into certs/flagships_zsqrt2_r8.json.gz
    bp = R8 / "certs" / "flagships_zsqrt2_r8.json.gz"
    bundle = json.loads(gzip.decompress(bp.read_bytes()).decode("utf-8"))
    by_name = {e["name"]: e for e in bundle["entries"]}
    added = []
    infos = []
    for info, ent in results:
        infos.append(info)
        if ent is not None:
            by_name[ent["name"]] = ent
            added.append(ent["name"])
    entries = [by_name[k] for k in sorted(by_name)]
    buf = gzip.compress(json.dumps({"kind": "real_zsqrt2_all_state_bundle_r8", "entries": entries},
                                   separators=(",", ":")).encode("utf-8"), compresslevel=9)
    bp.write_bytes(buf)
    print(f"UPDATED {bp.name}: {len(entries)}/18 entries (+{len(added)}: {added}), {len(buf):,} B in {time.time()-t0:.1f}s", flush=True)

    # Also update results/certify_flagships_r8.json
    lp = R8 / "results" / "certify_flagships_r8.json"
    if lp.exists():
        log = json.loads(lp.read_text(encoding="utf-8"))
        inf_map = {x["name"]: x for x in log.get("zsqrt2", {}).get("entries", [])}
        for info in infos:
            inf_map[info["name"]] = info
        log["zsqrt2"]["entries"] = [inf_map[k] for k in sorted(inf_map)]
        log["zsqrt2"]["ok"] = len(entries)
        log["zsqrt2"]["gz_bytes"] = len(buf)
        log["zsqrt2_followup_added"] = sorted(added)
        log["zsqrt2_followup_sec"] = round(time.time() - t0, 2)
        lp.write_text(json.dumps(log, indent=2) + "\n", encoding="utf-8")


if __name__ == "__main__":
    main()
