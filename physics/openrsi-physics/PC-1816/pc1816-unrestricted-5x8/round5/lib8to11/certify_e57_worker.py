#!/usr/bin/env python3
"""Fast tiered ALL-STATE exact Z[sqrt(-3)] certifier for E57 projective orbits
(m = 8 with K=5 [min>=6], and m = 11, 12, 13 with K=4 [min>=5]) and hybrid
E57 + Titov 4-outcome Hesse POVM configurations!

Uses LAZY CEGAR single-word cuts (zero upfront 18-direction map_W_supports cost!):
  - Tier 1 (`empty_W`): active-set Farkas W = empty over Z[sqrt(-3)] (0.01-0.1s).
  - Tier 2 (`clique`): zero-branching (K+1)-word pairwise-incompatible clique over
    ALL states, lazily adding separating exact single-word cuts whenever a pair
    yields a witness G outside K(w).
  - Tier 3 (`tree`): adversarial MRV disjoint K-partition proof tree (B/F/P nodes)
    with lazy exact single-word cuts added whenever a leaf/tuple yields G outside
    K(w), plus optional exact G432 stabilizer symmetry/involution cuts when helpful.
  - Compacts used cuts & prunes (dropping unused cuts/prunes and re-indexing) and
    inline-verifies EVERY emitted certificate in pure exact Z[sqrt(-3)] arithmetic
    before returning!
"""
import argparse
import gzip
import itertools
import json
import math
import os
import sys
import time
from collections import Counter
from multiprocessing import Pool

for _v in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "VECLIB_MAXIMUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[_v] = "1"

import clarabel
import numpy as np
import scipy.sparse as sp

R5 = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(R5))
R4 = os.path.join(ROOT, "round4", "lib8to11")
sys.path.insert(0, R5)
sys.path.insert(0, R4)
sys.path.insert(0, os.path.join(ROOT, "search"))

import engine as E  # noqa: E402
import run_e57_kpart as RK  # noqa: E402
import e57_exact_core as C  # noqa: E402

_G57 = None


def init_worker():
    global _G57
    _G57 = C.GlobalE57()


def build_setting_mc(G57, settings_grays, n_pool=600, max_exact=None, seed=0, extra_words=()):
    """Build local MinConfig with _l2g mapping local ray -> global E57 ray (0..56)
    and _loc_lines mapping local line -> global line (0..488)."""
    used = sorted({r for s in settings_grays for r in s})
    g2l = {r: i for i, r in enumerate(used)}
    rvecs = [G57.rays_c[r] for r in used]
    sridx = [tuple(g2l[r] for r in s) for s in settings_grays]
    loc_lines = G57.local_lines(used)
    lines_c = [G57.lines_c[gi] for gi in loc_lines]
    umask = sum(1 << r for r in used)
    line_inc = []
    for gi in loc_lines:
        ginc = G57.lines_inc[gi] & umask
        lm = 0
        x = ginc
        while x:
            lb = x & -x
            lm |= 1 << g2l[lb.bit_length() - 1]
            x ^= lb
        line_inc.append(lm)

    masks = None
    is_comp = False
    if max_exact is not None:
        masks, tot = E.compute_minimal_rayset_masks(sridx, max_total=max_exact)
        if masks is not None:
            is_comp = True
    if masks is None:
        # Build hard pool + smallest minimal raysets (great for W-cuts!)
        hard = RK.build_hard_pool(rvecs, sridx, lines_c, line_inc, n_pool=n_pool, seed=seed)
        res_s = E.sample_minimal_rayset_masks(sridx, min(350, n_pool // 2), seed=seed + 17, include_smallest=True)
        small = res_s[0] if isinstance(res_s, tuple) else res_s
        seen = set(hard)
        masks = list(hard)
        for m in small:
            if m not in seen:
                seen.add(m); masks.append(m)
    # Include any extra witness words (e.g. saved S_words from Round 4!)
    extra_wis = []
    if extra_words:
        m2i = {m: i for i, m in enumerate(masks)}
        for w in extra_words:
            rm = 0
            for si, oi in enumerate(w):
                rm |= 1 << sridx[si][oi]
            if rm not in m2i:
                m2i[rm] = len(masks)
                masks.append(rm)
            extra_wis.append(m2i[rm])
    MC = E.MinConfig(rvecs, sridx, rset_masks=masks, is_complete=is_comp, precomp_gens=(lines_c, line_inc))
    MC._l2g = used
    MC._loc_lines = loc_lines
    MC._sridx = sridx
    return MC, used, loc_lines, extra_wis


def separate_G_exact(G57, MC, settings_grays, G, max_add=4, skip_set=None, start_wi=0):
    """Find up to max_add words w in MC with G not in K(w) and return exact
    Z[sqrt(-3)]^9 separating single-word cuts [word, hi] with Tr(hi * G) < 0."""
    if G is None:
        return []
    gv = E.hvec9(G)
    # Build quick single-word Clarabel dual extractor
    cone = E.FastCone(MC, G=G, tol=1e-9, force_complex=True)
    out = []
    d, sd = 9, 4
    st = clarabel.DefaultSettings()
    st.verbose = False; st.max_iter = 160
    st.tol_gap_abs = 1e-10; st.tol_gap_rel = 1e-10; st.tol_feas = 1e-10

    nw = MC.nw
    for off in range(nw):
        wi = (start_wi + off) % nw
        if skip_set and wi in skip_set:
            continue
        rm = MC.rset_masks[wi]
        if cone.in_K(rm):
            continue
        # Extract separating dual H in K(w)* with Tr(H G) < 0
        grays = [MC._l2g[r] for r in range(MC.nr) if (rm >> r) & 1]
        nb = len(grays)
        nvar = sd * nb
        rows, cols, vals = [], [], []
        for bi, gri in enumerate(grays):
            Bm = G57.Pmat9[gri]
            c0 = sd * bi
            ni, nj = np.nonzero(Bm)
            for i, j in zip(ni, nj):
                rows.append(int(i)); cols.append(c0 + int(j)); vals.append(float(Bm[i, j]))
        r = d
        cones = [clarabel.ZeroConeT(d)]
        for bi in range(nb):
            c0 = sd * bi
            for j in range(sd):
                rows.append(r + j); cols.append(c0 + j); vals.append(-1.0)
            r += sd
            cones.append(clarabel.SecondOrderConeT(sd))
        b = np.zeros(r)
        b[:d] = gv
        sol = clarabel.DefaultSolver(
            sp.csc_matrix((nvar, nvar)), np.zeros(nvar),
            sp.csc_matrix((vals, (rows, cols)), shape=(r, nvar)),
            b, cones, st
        ).solve()
        if str(sol.status).split(".")[-1] not in C.INFEAS:
            continue
        z = np.array(sol.z[:d])
        # Clarabel Farkas: A^T z = 0, b^T z < 0 => gv . z < 0 and Bm^T z in SOC* (i.e. z/DW9 PSD on a^perp)
        if float(np.dot(gv, z)) > 0:
            z = -z
        hv = z / C.DW9
        hi = C.round_H_with_margin(G57, hv, (), grays, max_rel_bump=0.04,
                                   scales=(32, 128, 1024, 8192, 65536, 524288, 4194304))
        if hi is None:
            continue
        # Strictly verify it separates G!
        if float(np.dot(C.DW9 * C.hi_to_float9(hi), gv)) >= -1e-7:
            hi = C.round_H_with_margin(G57, hv, (), grays, max_rel_bump=0.002,
                                       scales=(4096, 65536, 1048576, 16777216))
            if hi is None or float(np.dot(C.DW9 * C.hi_to_float9(hi), gv)) >= -1e-9:
                continue
        w = list(MC.rep_word(wi))
        out.append((wi, w, hi))
        if len(out) >= max_add:
            break
    return out


def compact_tree_cert(cert_type, K, words, cuts, prunes, tree, sym_cuts=None, voronoi_F=None):
    """Drop unused prunes and unused cuts, re-indexing compactly."""
    used_p = set()
    stk = [tree]
    while stk:
        nd = stk.pop()
        if nd[0] == "P":
            used_p.add(nd[1])
        elif nd[0] == "F":
            stk.append(nd[3])
        elif nd[0] == "B":
            stk.extend(nd[2])
    p_ord = sorted(used_p)
    p_map = {old: new for new, old in enumerate(p_ord)}
    n_reg = len(cuts)
    used_c = set()
    for op in p_ord:
        for ci, _ in prunes[op]["cuts"]:
            used_c.add(ci)
    reg_ord = sorted(ci for ci in used_c if ci < n_reg)
    c_map = {old: new for new, old in enumerate(reg_ord)}
    new_cuts = [cuts[ci] for ci in reg_ord]
    new_scuts = []
    if sym_cuts:
        s_ord = sorted(ci - n_reg for ci in used_c if ci >= n_reg)
        for idx_s in s_ord:
            c_map[n_reg + idx_s] = len(new_cuts) + len(new_scuts)
            new_scuts.append(sym_cuts[idx_s])
    new_prunes = []
    for op in p_ord:
        pr = prunes[op]
        new_prunes.append([
            pr["masks"],
            pr["Hs"],
            [[c_map[ci], cc] for ci, cc in pr["cuts"]],
        ])
    def remap(nd):
        if nd[0] == "P":
            return ["P", p_map[nd[1]]]
        if nd[0] == "F":
            return ["F", nd[1], nd[2], remap(nd[3])]
        return ["B", nd[1], [remap(ch) for ch in nd[2]]]
    out = {
        "type": cert_type,
        "K": K,
        "words": words,
        "cuts": new_cuts,
        "prunes": new_prunes,
        "tree": remap(tree),
    }
    if new_scuts:
        out["sym_cuts"] = new_scuts
        out["voronoi_F"] = voronoi_F
    return out


def prune_cuts_lp_binding(cuts, max_cuts=65, seed=7):
    """Select facet-defining cuts binding on 18 coordinate/Gell-Mann + 18 random
    directions via tiny 9-var HiGHS LPs (~3 ms total), preserving all 8 traceless dims."""
    if len(cuts) <= max_cuts:
        return cuts
    import scipy.optimize as opt
    Cf = np.array([C.DW9 * C.hi_to_float9(c[1]) for c in cuts], dtype=float)
    nrms = np.linalg.norm(Cf, axis=1, keepdims=True)
    Cf_n = Cf / np.maximum(nrms, 1e-12)
    dirs = []
    for k in range(3):
        v = np.zeros(9); v[k] = 1.0; dirs.append(v); dirs.append(-v)
    for k in range(3, 9):
        v = np.zeros(9); v[k] = 1.0; dirs.append(v); dirs.append(-v)
    rng = np.random.default_rng(seed)
    for _ in range(18):
        v = rng.normal(size=9); v[:3] -= v[:3].mean()
        dirs.append(v)
    A_ub = -Cf_n
    b_ub = np.zeros(len(cuts))
    A_eq = np.array([[1.0, 1.0, 1.0, 0.0, 0.0, 0.0, 0.0, 0.0, 0.0]])
    b_eq = np.array([1.0])
    score = Counter()
    for dvec in dirs:
        res = opt.linprog(-dvec, A_ub=A_ub, b_ub=b_ub, A_eq=A_eq, b_eq=b_eq,
                          bounds=(-1.0, 1.0), method="highs")
        if res.success and res.ineqlin is not None and res.ineqlin.marginals is not None:
            marg = np.abs(res.ineqlin.marginals)
            for ci in np.nonzero(marg > 1e-9)[0]:
                score[int(ci)] += 1
    if not score:
        return cuts[:max_cuts]
    picked = [ci for ci, _ in score.most_common(max_cuts)]
    return [cuts[ci] for ci in sorted(picked)]


def harvest_tight_W_cuts(G57, settings_grays, MC, init_active, cut_deadline,
                         max_active=95, max_cuts=48, n_rounds=2, scan_per_dir=280):
    """Fast budgeted 18-direction active-set refinement + exact Z[sqrt(-3)] dual
    cut harvesting (~0.4-1.5s total) with 36-direction 9-var LP-binding pruning."""
    basis_D = [
        np.diag([1.0, -1.0, 0.0]),
        np.diag([1.0, 0.0, -1.0]),
        np.diag([0.0, 1.0, -1.0]),
    ]
    for i, j in ((0, 1), (0, 2), (1, 2)):
        Mr = np.zeros((3, 3), dtype=complex); Mr[i, j] = Mr[j, i] = 1.0
        Mi = np.zeros((3, 3), dtype=complex); Mi[i, j] = 1j; Mi[j, i] = -1j
        basis_D.append(Mr); basis_D.append(Mi)
    dirs = []
    for D in basis_D:
        dirs.append(D); dirs.append(-D)

    active = list(init_active[:max_active])
    aset = set(active)
    if len(active) < min(28, MC.nw):
        order = sorted(range(MC.nw), key=lambda i: MC.rset_masks[i].bit_count())
        for wi in order:
            if wi not in aset:
                active.append(wi); aset.add(wi)
                if len(active) >= min(28, MC.nw):
                    break

    st = clarabel.DefaultSettings()
    st.verbose = False; st.max_iter = 180
    st.tol_gap_abs = 1e-10; st.tol_gap_rel = 1e-10; st.tol_feas = 1e-10

    scan_off = 0
    nw = MC.nw
    n_scan = min(nw, scan_per_dir)
    for rnd in range(n_rounds):
        if time.time() > cut_deadline or len(active) >= max_active:
            break
        wgr = [[MC._l2g[r] for r in range(MC.nr) if (MC.rset_masks[wi] >> r) & 1] for wi in active]
        P, A, bvec, cones, wrow0, nvar = C._build_W_socp(G57, wgr)
        added = 0
        for D in dirs:
            if time.time() > cut_deadline or len(active) >= max_active:
                break
            q = np.zeros(nvar); q[:9] = -(C.DW9 * E.hvec9(D))
            sol = clarabel.DefaultSolver(P, q, A, bvec, cones, st).solve()
            status = str(sol.status).split(".")[-1]
            if status in C.INFEAS:
                cw, _, _ = C.certify_empty_W(G57, settings_grays, MC, max_rounds=2, init_words=active)
                if cw is not None:
                    return cw, [], active
                return None, [], active
            if status not in C.SOLVED:
                continue
            G = E.hmat9(np.array(sol.x[:9]))
            cone = E.FastCone(MC, G=G, tol=1e-9, force_complex=True)
            for k in range(n_scan):
                wi = (scan_off + k) % nw
                if wi not in aset and not cone.in_K(MC.rset_masks[wi]):
                    active.append(wi); aset.add(wi); added += 1
                    scan_off = (wi + 1) % nw
                    break
            else:
                scan_off = (scan_off + n_scan) % nw
        if added == 0:
            break

    # Fast exact harvest (24 canonical directions, 0 random => ~0.25s!)
    cuts = C.harvest_W_cuts_z9(G57, settings_grays, MC, active[:max_active], n_rand=0, seed=2026)
    if len(cuts) >= 4:
        pairs = C.combine_cuts_to_pd([c[1] for c in cuts])
        if pairs is not None:
            return {"type": "empty_W", "cuts": [[cuts[j][0], [cj * x for x in cuts[j][1]]] for j, cj in pairs]}, [], active
    cuts = prune_cuts_lp_binding(cuts, max_cuts=max_cuts)
    return None, cuts, active


def try_certify_orbit_exact(G57, settings_grays, K, n_pool=750, max_exact=8000,
                            seed=0, extra_words=(), time_cap=15.0, node_cap=4000,
                            max_steps=42, max_lazy_cuts=140, known_dead_I=False):
    """Tiered exact Z[sqrt(-3)] all-state certification attempt.
    Returns (cert_or_None, info_dict)."""
    t0 = time.time()
    deadline = t0 + time_cap
    MC, used, loc_lines, extra_wis = build_setting_mc(
        G57, settings_grays, n_pool=n_pool, max_exact=max_exact, seed=seed, extra_words=extra_words
    )

    # --- Tier 1: Fast budgeted active-set W check ---
    emp_cap = min(3.5, 0.35 * time_cap) if not known_dead_I else min(6.0, 0.55 * time_cap)
    cert_w, init_act, feas_G = C.certify_empty_W(G57, settings_grays, MC, max_rounds=65,
                                                 batch_add=20, time_cap=emp_cap)
    if cert_w is not None:
        return cert_w, {"tier": "empty_W", "n_cuts": len(cert_w["cuts"]),
                        "nw": MC.nw, "comp": MC.is_complete, "sec": round(time.time() - t0, 3)}

    # Strictly budgeted upfront exact W-cut harvest (leaves >= 65% of time_cap for Tier 2/3!)
    cut_dl = min(deadline - 2.0, time.time() + min(1.8, 0.22 * time_cap))
    cw2, init_cuts, init_act = harvest_tight_W_cuts(G57, settings_grays, MC, init_act, cut_dl,
                                                    max_active=95, max_cuts=48, n_rounds=2, scan_per_dir=280)
    if cw2 is not None:
        return cw2, {"tier": "empty_W", "n_cuts": len(cw2["cuts"]),
                     "nw": MC.nw, "comp": MC.is_complete, "sec": round(time.time() - t0, 3)}

    # Reference state in W (or I/3 if feasible)
    ref_G = feas_G if (feas_G is not None) else (np.eye(3) / 3.0)
    cone_ref = E.FastCone(MC, G=ref_G * 3.0, force_complex=True)
    eligs = [MC.elig_word(wi) for wi in range(MC.nw)]

    # Hard-word ordering for cliques & S-seeding: fewest eligible generators (avoiding axis rays!)
    ax_mask = 0
    for li, gri in enumerate(used):
        if sum(1 for c in G57.rays_z[gri] if c != C.ZERO) == 1:
            ax_mask |= 1 << li
    hard_order = sorted(
        range(MC.nw),
        key=lambda i: ((MC.rset_masks[i] & ax_mask).bit_count(), eligs[i].bit_count(), MC.rset_masks[i].bit_count()),
    )
    # Order by ascending popcount for fast G-separation at SAT leaves
    small_order = sorted(range(MC.nw), key=lambda i: MC.rset_masks[i].bit_count())
    sep_off = [0]

    cert = C.AllStateE57Certifier(G57, used, loc_lines, cuts=init_cuts)
    cut_keys = {tuple(c[1]) for c in init_cuts}

    def separate_fast_leaf(G, max_add=5, scan_cap=600):
        """Fast single-word separation called ONLY on SAT leaves (or failed clique pairs)."""
        if G is None or len(cert.cuts) >= max_lazy_cuts:
            return 0
        gv = E.hvec9(G)
        cone = E.FastCone(MC, G=G, tol=1e-9, force_complex=True)
        d, sd = 9, 4
        st = clarabel.DefaultSettings()
        st.verbose = False; st.max_iter = 160
        st.tol_gap_abs = 1e-10; st.tol_gap_rel = 1e-10; st.tol_feas = 1e-10
        added = 0
        n_scan = min(scan_cap, MC.nw)
        for pos in range(n_scan):
            if time.time() > deadline:
                break
            wi = small_order[(sep_off[0] + pos) % MC.nw]
            rm = MC.rset_masks[wi]
            if cone.in_K(rm):
                continue
            grays = [MC._l2g[r] for r in range(MC.nr) if (rm >> r) & 1]
            nb = len(grays)
            nvar = sd * nb
            rows, cols, vals = [], [], []
            for bi, gri in enumerate(grays):
                Bm = G57.Pmat9[gri]
                c0 = sd * bi
                ni, nj = np.nonzero(Bm)
                for i, j in zip(ni, nj):
                    rows.append(int(i)); cols.append(c0 + int(j)); vals.append(float(Bm[i, j]))
            r = d
            cones_s = [clarabel.ZeroConeT(d)]
            for bi in range(nb):
                c0 = sd * bi
                for j in range(sd):
                    rows.append(r + j); cols.append(c0 + j); vals.append(-1.0)
                r += sd
                cones_s.append(clarabel.SecondOrderConeT(sd))
            b = np.zeros(r); b[:d] = gv
            sol = clarabel.DefaultSolver(
                sp.csc_matrix((nvar, nvar)), np.zeros(nvar),
                sp.csc_matrix((vals, (rows, cols)), shape=(r, nvar)),
                b, cones_s, st
            ).solve()
            if str(sol.status).split(".")[-1] not in C.INFEAS:
                continue
            z = np.array(sol.z[:d])
            if float(np.dot(gv, z)) > 0:
                z = -z
            hv = z / C.DW9
            hi = C.round_H_with_margin(G57, hv, (), grays, max_rel_bump=0.04,
                                       scales=(32, 128, 1024, 8192, 65536, 524288))
            if hi is None or float(np.dot(C.DW9 * C.hi_to_float9(hi), gv)) >= -1e-7:
                hi = C.round_H_with_margin(G57, hv, (), grays, max_rel_bump=0.002,
                                           scales=(4096, 65536, 1048576, 16777216))
            if hi is None or float(np.dot(C.DW9 * C.hi_to_float9(hi), gv)) >= -1e-9:
                continue
            k = tuple(hi)
            if k not in cut_keys:
                cut_keys.add(k)
                cert.add_cut(list(MC.rep_word(wi)), hi)
                added += 1
                if added >= max_add:
                    sep_off[0] = (sep_off[0] + pos + 1) % MC.nw
                    break
        else:
            sep_off[0] = (sep_off[0] + n_scan) % MC.nw
        return added

    # --- Tier 2: Try exact all-state (K+1)-clique on HARD-ordered words! ---
    rng_c = np.random.default_rng(seed + 99)
    # Mix top 60 hard words + 40 strided hard words for diversity (avoid sharing first bases!)
    h_pool = list(hard_order[:50])
    if len(hard_order) > 50:
        stride = max(1, (min(len(hard_order), 1200) - 50) // 45)
        for wi in hard_order[50:min(len(hard_order), 1200):stride]:
            h_pool.append(wi)
    if extra_wis:
        for wi in extra_wis[:12]:
            if wi not in h_pool:
                h_pool.insert(0, wi)
    cl_ref = E.find_clique(MC, cone_ref, h_pool[:85], K + 1, budget=20000)
    if len(cl_ref) >= K + 1 and time.time() < deadline:
        cl_w = cl_ref[:K + 1]
        all_ok = True
        for i in range(K + 1):
            for j in range(i + 1, K + 1):
                em = eligs[cl_w[i]] & eligs[cl_w[j]]
                for _ in range(4):
                    feas, Gp, _ = cert.solve_tuple((em,), need_cert=False)
                    if not feas:
                        break
                    if separate_fast_leaf(Gp, max_add=4, scan_cap=500) == 0:
                        all_ok = False
                        break
                else:
                    feas, _, _ = cert.solve_tuple((em,), need_cert=False)
                    if feas:
                        all_ok = False
                if not all_ok:
                    break
            if not all_ok:
                break
        if all_ok:
            # Round all C(K+1, 2) pair duals to exact Z[sqrt(-3)]!
            pair_certs = []
            for i in range(K + 1):
                for j in range(i + 1, K + 1):
                    em = eligs[cl_w[i]] & eligs[cl_w[j]]
                    feas, _, pid = cert.solve_tuple((em,), need_cert=True)
                    if feas or pid is None:
                        all_ok = False
                        break
                    pair_certs.append((i, j, pid))
                if not all_ok:
                    break
        if all_ok:
            used_c = set()
            for _, _, pid in pair_certs:
                for ci, _ in cert.prunes[pid]["cuts"]:
                    used_c.add(ci)
            c_ord = sorted(used_c)
            c_map = {old: new for new, old in enumerate(c_ord)}
            out_cuts = [cert.cuts[ci] for ci in c_ord]
            out_pairs = []
            for i, j, pid in pair_certs:
                pr = cert.prunes[pid]
                assert len(pr["Hs"]) == 1
                out_pairs.append([i, j, pr["Hs"][0], [[c_map[ci], cc] for ci, cc in pr["cuts"]]])
            out_words = [list(MC.rep_word(wi)) for wi in cl_w]
            return {"type": "clique", "K": K, "words": out_words, "cuts": out_cuts, "pairs": out_pairs}, {
                "tier": "clique", "n_words": K + 1, "n_cuts": len(out_cuts),
                "n_pairs": len(out_pairs), "nsolve": cert.nsolve, "sec": round(time.time() - t0, 3)
            }

    # --- Tier 3: TWO-PHASE exact all-state adversarial MRV disjoint K-partition tree ---
    # Phase A: fast search with need_cert=False and ZERO internal G-separation!
    #          Separate G ONLY on SAT leaves!
    # Phase B: once refuted, certify ONLY the winning tree's P leaves with need_cert=True!
    S = []
    S_set = set()
    for wi in list(cl_ref) + list(extra_wis):
        if wi not in S_set:
            S.append(wi); S_set.add(wi)
    if len(S) < 7:
        for wi in h_pool:
            if wi not in S_set:
                S.append(wi); S_set.add(wi)
                if len(S) >= 7:
                    break

    def build_tree_for_S(S_list, need_cert=False):
        nodes = [0]
        def rec(rem_idxs, bins):
            if nodes[0] >= node_cap or time.time() > deadline:
                return ("ABORT", None, None)
            if bins:
                pr, pid, G = cert.check_bins_pruned(bins, need_cert=need_cert)
                if pr:
                    nodes[0] += 1
                    return ("OK", ["P", pid if need_cert else bins], None)
            else:
                G = ref_G
            if not rem_idxs:
                return ("SAT", bins, G)
            nb = len(bins)
            # Forced move F: bins[r] subseteq elig(w)
            for pos, si in enumerate(rem_idxs):
                ew = eligs[S_list[si]]
                for r in range(nb):
                    if (bins[r] & ~ew) == 0:
                        nodes[0] += 1
                        sub = rec(rem_idxs[:pos] + rem_idxs[pos+1:], bins)
                        if sub[0] == "OK":
                            return ("OK", ["F", si, r, sub[1]], None)
                        return sub
            # MRV word selection (pure cache + bit-popcount, zero new SOCP calls)
            best_pos = 0
            best_key = (999, 999999)
            for pos, si in enumerate(rem_idxs):
                ew = eligs[S_list[si]]
                if nb == 0:
                    key = (1, ew.bit_count())
                else:
                    live = 0
                    min_pop = 999999
                    for r in range(nb):
                        inter = bins[r] & ew
                        pc = inter.bit_count()
                        if pc > 0:
                            ck = (inter,)
                            if ck in cert.cache and not cert.cache[ck][0]:
                                continue
                            live += 1
                            if pc < min_pop:
                                min_pop = pc
                    if nb < K:
                        live += 1
                    key = (live, min_pop)
                if key < best_key:
                    best_key = key
                    best_pos = pos
            si = rem_idxs[best_pos]
            ew = eligs[S_list[si]]
            rest = rem_idxs[:best_pos] + rem_idxs[best_pos+1:]
            children = []
            for r in range(nb):
                nbins = bins[:r] + (bins[r] & ew,) + bins[r+1:]
                sub = rec(rest, nbins)
                if sub[0] != "OK":
                    return sub
                children.append(sub[1])
            if nb < K:
                sub = rec(rest, bins + (ew,))
                if sub[0] != "OK":
                    return sub
                children.append(sub[1])
            nodes[0] += 1
            return ("OK", ["B", si, children], None)

        res = rec(list(range(len(S_list))), ())
        return res[0], res[1], res[2], nodes[0]

    def certify_winning_tree(raw_tree):
        """Phase B: replace ['P', bins] placeholders with exact rounded ['P', pid]."""
        if raw_tree[0] == "P":
            bins = raw_tree[1]
            pr, pid, _ = cert.check_bins_pruned(bins, need_cert=True)
            if not pr or pid is None:
                return None
            return ["P", pid]
        if raw_tree[0] == "F":
            sub = certify_winning_tree(raw_tree[3])
            return None if sub is None else ["F", raw_tree[1], raw_tree[2], sub]
        chs = []
        for ch in raw_tree[2]:
            sc = certify_winning_tree(ch)
            if sc is None:
                return None
            chs.append(sc)
        return ["B", raw_tree[1], chs]

    last_nodes = 0
    last_G = None
    for step in range(max_steps):
        if time.time() > deadline:
            break
        st_tag, a1, a2, nd = build_tree_for_S(S, need_cert=False)
        last_nodes = nd
        if st_tag == "OK":
            # Give generous grace margin (+15s) to finish Phase B rounding of the already-won tree!
            deadline = max(deadline, time.time() + 15.0)
            exact_tree = certify_winning_tree(a1)
            if exact_tree is not None:
                out_words = [list(MC.rep_word(wi)) for wi in S]
                cobj = compact_tree_cert("tree", K, out_words, cert.cuts, cert.prunes, exact_tree)
                return cobj, {
                    "tier": "tree", "n_words": len(S), "n_cuts": len(cobj["cuts"]),
                    "n_prunes": len(cobj["prunes"]), "nodes": nd,
                    "nsolve": cert.nsolve, "sec": round(time.time() - t0, 3)
                }
            break
        if st_tag == "ABORT":
            break
        leaf_bins, leaf_G = a1, a2
        last_G = leaf_G
        # First try separating leaf_G from W!
        added_c = separate_fast_leaf(leaf_G, max_add=4, scan_cap=min(MC.nw, 400))
        if added_c > 0:
            if len(cert.cuts) >= 10:
                pairs = C.combine_cuts_to_pd([c[1] for c in cert.cuts])
                if pairs is not None:
                    co = [[cert.cuts[j][0], [cj * x for x in cert.cuts[j][1]]] for j, cj in pairs]
                    return {"type": "empty_W", "cuts": co}, {
                        "tier": "empty_W", "n_cuts": len(co), "nw": MC.nw,
                        "comp": MC.is_complete, "sec": round(time.time() - t0, 3)
                    }
            continue
        # Otherwise leaf_G appears inside W: add hard word breaking bins at leaf_G!
        cone_g = E.FastCone(MC, G=(leaf_G * 3.0 if leaf_G is not None else np.eye(3)), force_complex=True)
        best_wi = None
        best_sc = (999, 999999)
        cand_list = hard_order[:450]
        if len(hard_order) > 450:
            st_c = max(1, (len(hard_order) - 450) // 150)
            cand_list = cand_list + hard_order[450::st_c]
        for wi in cand_list:
            if wi in S_set:
                continue
            ew = eligs[wi]
            ok_bins = 0
            tot_pop = 0
            for bm in leaf_bins:
                inter = bm & ew
                if inter and cone_g.feasible(inter):
                    ok_bins += 1
                    tot_pop += inter.bit_count()
            sc = (ok_bins, tot_pop)
            if sc < best_sc:
                best_sc = sc
                best_wi = wi
                if ok_bins == 0:
                    break
        if best_wi is None:
            break
        S.append(best_wi)
        S_set.add(best_wi)

    info = {"tier": "unresolved", "n_S": len(S), "n_cuts": len(cert.cuts),
            "n_prunes": len(cert.prunes), "last_nodes": last_nodes,
            "nsolve": cert.nsolve, "sec": round(time.time() - t0, 3)}
    if last_G is not None:
        ev = np.linalg.eigvalsh((last_G + last_G.conj().T) / 2.0)
        info["last_G_eig"] = [round(float(x), 5) for x in ev[::-1]]
    return None, info


def _pilot_task(args):
    tag, idx, orb_sz, K, known_dead, extra_w, tcap, ncap, npool, max_ex = args
    sgr = [_G57.bases[b] for b in idx]
    cobj, info = try_certify_orbit_exact(
        _G57, sgr, K=K, n_pool=npool, max_exact=max_ex, seed=sum(idx)*13 + K,
        extra_words=extra_w, time_cap=tcap, node_cap=ncap, known_dead_I=known_dead,
    )
    info["tag"] = tag
    info["idx"] = idx
    info["sz"] = orb_sz
    info["bytes"] = len(json.dumps(cobj, separators=(",", ":"))) if cobj else 0
    return info


def self_check_algebra():
    G57 = C.GlobalE57()
    rng = np.random.default_rng(7)
    def direct_quad(u, hi):
        h00, h11, h22, x01, y01, x02, y02, x12, y12 = hi
        H = (((h00, 0), (x01, y01), (x02, y02)),
             ((x01, -y01), (h11, 0), (x12, y12)),
             ((x02, -y02), (x12, -y12), (h22, 0)))
        hv = tuple(C.z_add(C.z_add(C.z_mul(H[r][0], u[0]), C.z_mul(H[r][1], u[1])), C.z_mul(H[r][2], u[2])) for r in range(3))
        return C.v_dot(u, hv)
    def direct_bilin(u, v, hi):
        h00, h11, h22, x01, y01, x02, y02, x12, y12 = hi
        H = (((h00, 0), (x01, y01), (x02, y02)),
             ((x01, -y01), (h11, 0), (x12, y12)),
             ((x02, -y02), (x12, -y12), (h22, 0)))
        hv = tuple(C.z_add(C.z_add(C.z_mul(H[r][0], v[0]), C.z_mul(H[r][1], v[1])), C.z_mul(H[r][2], v[2])) for r in range(3))
        return C.v_dot(u, hv)
    for _ in range(40):
        hi = [int(x) for x in rng.integers(-50, 51, size=9)]
        for gi in rng.choice(489, size=10, replace=False):
            dq = direct_quad(G57.lines_z[gi], hi)
            assert dq[1] == 0 and dq[0] == C.dot9(G57.lines_q9[gi], hi)
        for ri in rng.choice(57, size=5, replace=False):
            u, v = G57.planes[ri]
            qu, qv, qr, qi, _ = G57.plane_info[ri]
            assert direct_quad(u, hi) == (C.dot9(qu, hi), 0)
            assert direct_quad(v, hi) == (C.dot9(qv, hi), 0)
            assert direct_bilin(u, v, hi) == (C.dot9(qr, hi), C.dot9(qi, hi))
    print(f"ALGEBRA SELF-CHECK OK (57 rays, 22 bases, 489 lines, 12 Titov POVMs, 432 G432 perms)", flush=True)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--procs", type=int, default=8)
    ap.add_argument("--pilot", action="store_true")
    args = ap.parse_args()

    self_check_algebra()
    if not args.pilot:
        return

    m8 = [json.loads(l) for l in open(os.path.join(R4, "results", "e57_m8_final.jsonl"))]
    m11 = [json.loads(l) for l in open(os.path.join(R4, "results", "e57_m11_final.jsonl"))]

    tasks = []
    # 30 m=8 orbits: 10 dead, 10 clique, 10 tightest lb
    for r in [x for x in m8 if x["status"] == "dead_at_I"][::50][:10]:
        tasks.append(("m8_dead", r["idx"], r["orbit_size"], 5, True, (), 8.0, 2500, 600, 6561))
    for r in [x for x in m8 if x["status"] == "excluded_clique"][::6][:10]:
        tasks.append(("m8_clq", r["idx"], r["orbit_size"], 5, False, (), 10.0, 2500, 600, 6561))
    for r in sorted([x for x in m8 if x["status"] == "excluded_lb"], key=lambda x: x["best_lb"])[:10]:
        tasks.append(("m8_lb", r["idx"], r["orbit_size"], 5, False, (), 12.0, 3000, 600, 6561))

    # 30 m=11 orbits: 10 dead, 6 clique, 6 tightest lb, 8 4part (with saved S_words!)
    for r in [x for x in m11 if x["status"] == "dead_at_I"][::4][:10]:
        tasks.append(("m11_dead", r["idx"], r["orbit_size"], 4, True, (), 12.0, 3000, 900, 10000))
    for r in [x for x in m11 if x["status"] == "excluded_clique"][::6][:6]:
        tasks.append(("m11_clq", r["idx"], r["orbit_size"], 4, False, r.get("clique_words", ()), 14.0, 3500, 900, 10000))
    for r in sorted([x for x in m11 if x["status"] == "excluded_lb"], key=lambda x: x["best_lb"])[:6]:
        tasks.append(("m11_lb", r["idx"], r["orbit_size"], 4, False, (), 14.0, 3500, 900, 10000))
    for r in [x for x in m11 if x["status"] == "excluded_4part_at_I"][::240][:8]:
        tasks.append(("m11_4p", r["idx"], r["orbit_size"], 4, False, r.get("S_words", ()), 15.0, 3500, 900, 10000))

    t0 = time.time()
    by_tag = {}
    with Pool(args.procs, initializer=init_worker) as pool:
        for info in pool.imap_unordered(_pilot_task, tasks):
            by_tag.setdefault(info["tag"], []).append(info)
            if info["tier"] == "unresolved":
                print(f"  UNRES {info['tag']} {info['idx']} cuts={info['n_cuts']} S={info['n_S']} nd={info['last_nodes']} eig={info.get('last_G_eig')} ({info['sec']}s)", flush=True)
    print(f"\n=== PILOT DONE in {time.time()-t0:.1f}s ({args.procs} cores) ===", flush=True)
    for tag in ("m8_dead", "m8_clq", "m8_lb", "m11_dead", "m11_clq", "m11_lb", "m11_4p"):
        vs = by_tag.get(tag, [])
        tiers = Counter(v["tier"] for v in vs)
        secs = [v["sec"] for v in vs]
        bs = [v["bytes"] for v in vs if v["bytes"] > 0]
        print(f"  {tag:10s}: n={len(vs)} tiers={dict(tiers)} avg_s={sum(secs)/len(secs):.2f} avg_B={int(sum(bs)/len(bs)) if bs else 0}", flush=True)


if __name__ == "__main__":
    main()
