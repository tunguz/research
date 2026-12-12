#!/usr/bin/env python3
"""Fast exact all-state Z[sqrt(-3)] Tier 2 (clique) + Tier 3 (F/B/P tree)
certifier for:
  - Remaining live E57 m = 8 orbits (target K = 5, min >= 6)
  - E57 m = 11 orbits (target K = 4, min >= 5) + monotonicity to m = 9, 10
  - E57 + Titov 4-outcome Hesse POVM hybrid orbits (exact Z[sqrt(-3)]!)

Key speedup over pilot:
  1. Shared-active-set tight W-cut computation across canonical directions
     (carrying `active` forward so directions 5..18 finish in 0-1 rounds!).
  2. 42-direction 9-var HiGHS LP dual-binding cut selection (<= 50 facet cuts).
  3. Optional exact G432 stabilizer Voronoi fundamental-domain cuts
     `4*F - 4*g^{-1}.F` (exact integer in Z[sqrt(-3)], shrinking W by |Stab|!).
  4. Multiple diverse hard-word (K+1)-clique attempts (zero branching!).
  5. Pure fast two-phase MRV disjoint-K-partition DFS with bitcount-prefiltered
     candidate selection (top 40) and Phase-B-only exact integer dual rounding!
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
import scipy.optimize as opt
import scipy.sparse as sp

R5 = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(R5))
R4 = os.path.join(ROOT, "round4", "lib8to11")
sys.path.insert(0, R5)
sys.path.insert(0, R4)
sys.path.insert(0, os.path.join(ROOT, "search"))

import engine as E  # noqa: E402
import run_e57 as R57  # noqa: E402
import run_e57_kpart as RK  # noqa: E402
import e57_exact_core as C  # noqa: E402
import certify_e57_worker as W  # noqa: E402

# Default asymmetric integer Hermitian matrix F in Z[sqrt(-3)]^9 for Voronoi cuts
DEFAULT_VORONOI_F = [7, 3, -10, 2, 1, 5, -2, -3, 1]


def h9_to_zmat(hi):
    h00, h11, h22, x01, y01, x02, y02, x12, y12 = hi
    return (
        ((h00, 0), (x01, y01), (x02, y02)),
        ((x01, -y01), (h11, 0), (x12, y12)),
        ((x02, -y02), (x12, -y12), (h22, 0)),
    )


def zmat_to_h9(M):
    for i in range(3):
        assert M[i][i][1] == 0
    return [
        M[0][0][0], M[1][1][0], M[2][2][0],
        M[0][1][0], M[0][1][1],
        M[0][2][0], M[0][2][1],
        M[1][2][0], M[1][2][1],
    ]


def voronoi_cut_z9(F_hi, spec):
    """For G432 element spec = (perm, ai, bi, cjf) acting on rays as
      (2U r)_j = diag[perm[j]] * (r[perm[j]]* if cjf else r[perm[j]]),
    where diag = (2, 2*zeta^ai, 2*zeta^bi) in TWO_ZETA,
    compute exact integer diff = 4*F - (2U)^dag F (2U) [conjugated if cjf],
    gcd-reduced with exact positive divisor `div`.
    Satisfies Tr((diff) G*) >= 0 whenever G* maximizes Tr(F g(G*)) over g in Stab."""
    perm, ai, bi, cjf = spec
    diag = ((2, 0), C.TWO_ZETA[ai], C.TWO_ZETA[bi])
    # (2U)_{r, c} = diag[c] if c == perm[r] else 0
    invp = [0, 0, 0]
    for r in range(3):
        invp[perm[r]] = r
    Fm = h9_to_zmat(F_hi)
    # A_{p, q} = ((2U)^dag F (2U))_{p, q} = conj(diag[p]) * F_{invp[p], invp[q]} * diag[q]
    A = [[None]*3 for _ in range(3)]
    for p in range(3):
        cp = C.z_cj(diag[p])
        ip = invp[p]
        for q in range(3):
            v = C.z_mul(C.z_mul(cp, Fm[ip][invp[q]]), diag[q])
            if cjf:
                v = C.z_cj(v)
            A[p][q] = v
    A9 = zmat_to_h9(A)
    diff = [4 * F_hi[k] - A9[k] for k in range(9)]
    if all(x == 0 for x in diff):
        return None
    g = 0
    for x in diff:
        g = math.gcd(g, abs(x))
    return [x // g for x in diff], g


def compute_stabilizer_voronoi(G57, settings_grays, F_hi=DEFAULT_VORONOI_F, max_sym=24):
    """Find all G432 elements preserving the set of settings (as sets of rays)
    and return list of [g_idx, div, H9] Voronoi cuts."""
    sset = {frozenset(s) for s in settings_grays}
    scuts = []
    seen = set()
    stab_sz = 0
    for gi, (spec, rp) in enumerate(zip(G57.g432_specs, G57.g432_rperms)):
        if all(frozenset(rp[r] for r in s) in sset for s in settings_grays):
            stab_sz += 1
            res = voronoi_cut_z9(F_hi, spec)
            if res is None:
                continue
            hi, div = res
            k = tuple(hi)
            if k not in seen:
                seen.add(k)
                scuts.append([gi, div, hi])
    if len(scuts) > max_sym:
        # Keep sharpest / LP-binding sym cuts using 36-dir LP
        sc_fake = [[None, s[2]] for s in scuts]
        Cf = np.array([C.DW9 * C.hi_to_float9(s[2]) for s in scuts], dtype=float)
        nrms = np.linalg.norm(Cf, axis=1, keepdims=True)
        Cf_n = Cf / np.maximum(nrms, 1e-12)
        score = Counter()
        rng = np.random.default_rng(13)
        for k in range(9):
            for sgn in (1.0, -1.0):
                dv = np.zeros(9); dv[k] = sgn
                r = opt.linprog(-dv, A_ub=-Cf_n, b_ub=np.zeros(len(scuts)),
                                A_eq=[[1,1,1,0,0,0,0,0,0]], b_eq=[1.0], bounds=(-1,1), method="highs")
                if r.success and r.ineqlin is not None and r.ineqlin.marginals is not None:
                    for ci in np.nonzero(np.abs(r.ineqlin.marginals) > 1e-9)[0]:
                        score[int(ci)] += 1
        for _ in range(18):
            dv = rng.normal(size=9); dv[:3] -= dv[:3].mean()
            r = opt.linprog(-dv, A_ub=-Cf_n, b_ub=np.zeros(len(scuts)),
                            A_eq=[[1,1,1,0,0,0,0,0,0]], b_eq=[1.0], bounds=(-1,1), method="highs")
            if r.success and r.ineqlin is not None and r.ineqlin.marginals is not None:
                for ci in np.nonzero(np.abs(r.ineqlin.marginals) > 1e-9)[0]:
                    score[int(ci)] += 1
        if score:
            scuts = [scuts[ci] for ci, _ in score.most_common(max_sym)]
        else:
            scuts = scuts[:max_sym]
    return stab_sz, scuts


def verify_voronoi_identity():
    """Sanity-check exact Tr(F g(G)) == Tr((g^-1.F) G) on random Hermitian G."""
    G57 = C.GlobalE57()
    rng = np.random.default_rng(123)
    F_hi = DEFAULT_VORONOI_F
    Fm = E.hmat9(C.hi_to_float9(F_hi))
    for gi in rng.choice(432, size=30, replace=False):
        spec = G57.g432_specs[gi]
        perm, ai, bi, cjf = spec
        z_c = [np.exp(1j * np.pi * k / 3.0) for k in range(6)]
        diag = [1.0 + 0j, z_c[ai], z_c[bi]]
        U = np.zeros((3, 3), dtype=complex)
        for r in range(3):
            U[r, perm[r]] = diag[perm[r]]
        res = voronoi_cut_z9(F_hi, spec)
        for _ in range(5):
            X = rng.normal(size=(3,3)) + 1j * rng.normal(size=(3,3))
            G = X @ X.conj().T; G /= np.trace(G)
            Gg = U @ (G.conj() if cjf else G) @ U.conj().T
            lhs = 4.0 * np.trace(Fm @ (G - Gg)).real
            if res is None:
                assert abs(lhs) < 1e-10
            else:
                hi, div = res
                Hm = E.hmat9(C.hi_to_float9(hi))
                rhs = div * np.trace(Hm @ G).real
                assert abs(lhs - rhs) < 1e-9, f"mismatch {lhs} vs {rhs}"


def build_tight_W_cuts_shared(G57, settings_grays, MC, w_budget=5.5, max_cuts=56, max_active=190):
    """ROUND-ROBIN shared-active-set W support solver across all 18 canonical
    traceless directions: builds ONE sparse Clarabel SOCP per round and sweeps
    ALL 18 directions (so off-diagonals are NEVER starved on nw=6,561 orbits!).
    Returns (empty_W_cert_or_None, cuts, active, ref_G, max_span)."""
    t0 = time.time()
    dl = t0 + w_budget
    dirs = [
        np.diag([1.0, -1.0, 0.0]), np.diag([-1.0, 1.0, 0.0]),
        np.diag([1.0, 0.0, -1.0]), np.diag([-1.0, 0.0, 1.0]),
        np.diag([0.0, 1.0, -1.0]), np.diag([0.0, -1.0, 1.0]),
    ]
    for i, j in ((0, 1), (0, 2), (1, 2)):
        Mr = np.zeros((3, 3), dtype=complex); Mr[i, j] = Mr[j, i] = 1.0
        Mi = np.zeros((3, 3), dtype=complex); Mi[i, j] = 1j; Mi[j, i] = -1j
        dirs.extend([Mr, -Mr, Mi, -Mi])
    dvs = [-(C.DW9 * E.hvec9(D)) for D in dirs]

    ord_s = sorted(range(MC.nw), key=lambda i: MC.rset_masks[i].bit_count())
    # Mix smallest words + strided diverse words so active doesn't start all axis-heavy!
    active = list(ord_s[:min(16, MC.nw)])
    if MC.nw > 16:
        st0 = max(1, MC.nw // 16)
        for wi in ord_s[16::st0]:
            active.append(wi)
            if len(active) >= min(32, MC.nw):
                break
    active = list(dict.fromkeys(active))
    aset = set(active)

    st = clarabel.DefaultSettings()
    st.verbose = False; st.max_iter = 180
    st.tol_gap_abs = 1e-10; st.tol_gap_rel = 1e-10; st.tol_feas = 1e-10

    ref_G = None
    nw = MC.nw
    scan_off = 0
    vals_d = [1.0] * len(dirs)

    for rnd in range(8):
        if time.time() > dl or len(active) >= max_active:
            break
        wgr = [[MC._l2g[r] for r in range(MC.nr) if (MC.rset_masks[wi] >> r) & 1] for wi in active]
        P, A, bvec, cones, wrow0, nvar = C._build_W_socp(G57, wgr)
        added = 0
        # Adaptive scan cap: smaller when nw=6561 so ALL 18 dirs complete every round!
        per_dir_cap = nw if nw <= 900 else (500 if rnd < 2 else (900 if rnd < 4 else nw))
        per_dir_add = 2 if rnd < 2 else 3
        for di, dv in enumerate(dvs):
            if time.time() > dl or len(active) >= max_active:
                break
            q = np.zeros(nvar); q[:9] = dv
            sol = clarabel.DefaultSolver(P, q, A, bvec, cones, st).solve()
            status = str(sol.status).split(".")[-1]
            if status in C.INFEAS:
                cw, _, _ = C.certify_empty_W(G57, settings_grays, MC, max_rounds=3, init_words=active)
                if cw is not None:
                    return cw, [], active, None, 0.0
                return None, [], active, None, 0.0
            if status not in C.SOLVED:
                continue
            vals_d[di] = float(-sol.obj_val)
            G = E.hmat9(np.array(sol.x[:9]))
            cone = E.FastCone(MC, G=G, tol=1e-9, force_complex=True)
            found = 0
            for off in range(min(nw, per_dir_cap)):
                wi = ord_s[(scan_off + off) % nw]
                if wi not in aset and not cone.in_K(MC.rset_masks[wi]):
                    active.append(wi); aset.add(wi); added += 1; found += 1
                    if found >= per_dir_add or len(active) >= max_active:
                        scan_off = (scan_off + off + 1) % nw
                        break
            else:
                scan_off = (scan_off + min(nw, per_dir_cap)) % nw
                if ref_G is None and per_dir_cap >= nw:
                    ref_G = G
        if added == 0 and per_dir_cap >= nw:
            break

    # Solve once on final active set across all 18 dirs + 6 diag triples to harvest exact cuts!
    cuts_raw = C.harvest_W_cuts_z9(G57, settings_grays, MC, active, n_rand=4, seed=2026)
    if len(cuts_raw) >= 4:
        pairs = C.combine_cuts_to_pd([c[1] for c in cuts_raw])
        if pairs is not None:
            return {"type": "empty_W", "cuts": [[cuts_raw[j][0], [cj * x for x in cuts_raw[j][1]]] for j, cj in pairs]}, [], active, None, 0.0
    cuts = W.prune_cuts_lp_binding(cuts_raw, max_cuts=max_cuts)
    max_span = max((abs(v) for v in vals_d), default=1.0)
    return None, cuts, active, ref_G, max_span


def certify_orbit_v2(G57, settings_grays, K, max_exact=8000, n_pool=900,
                     extra_words=(), w_budget=4.0, tree_budget=10.0,
                     node_cap=2500, use_voronoi=True, seed=0, ref_G_hint=None):
    """Full Tier 1 + Tier 2 (clique) + Tier 3 (F/B/P tree) all-state Z[sqrt(-3)] certifier."""
    t0 = time.time()
    MC, used, loc_lines, extra_wis = W.build_setting_mc(
        G57, settings_grays, n_pool=n_pool, max_exact=max_exact, seed=seed, extra_words=extra_words
    )

    cw, cuts, active, ref_G, max_span = build_tight_W_cuts_shared(
        G57, settings_grays, MC, w_budget=w_budget, max_cuts=52, max_active=210
    )
    if cw is not None:
        return cw, {"tier": "empty_W", "n_cuts": len(cw["cuts"]), "sec": round(time.time()-t0, 3)}

    if ref_G_hint is not None:
        ref_G = ref_G_hint
    elif ref_G is None:
        ref_G = np.eye(3) / 3.0

    # Optional exact G432 stabilizer Voronoi cuts (only if |Stab| >= 2!)
    stab_sz = 1
    raw_scuts = []
    if use_voronoi:
        stab_sz, raw_scuts = compute_stabilizer_voronoi(G57, settings_grays, DEFAULT_VORONOI_F, max_sym=20)
    sym_for_cert = [(s[0], s[2]) for s in raw_scuts]

    # Check if cuts + sym_cuts alone already give PD (W = empty!)
    if len(cuts) >= 4:
        all_h = [c[1] for c in cuts] + [s[2] for s in raw_scuts]
        # Only plain cuts for empty_W (so empty_W stays symmetry-free!)
        p_emp = C.combine_cuts_to_pd([c[1] for c in cuts])
        if p_emp is not None:
            return {"type": "empty_W", "cuts": [[cuts[j][0], [cj * x for x in cuts[j][1]]] for j, cj in p_emp]}, {
                "tier": "empty_W", "n_cuts": len(p_emp), "sec": round(time.time()-t0, 3)
            }

    cert = C.AllStateE57Certifier(G57, used, loc_lines, cuts=cuts, sym_cuts=sym_for_cert)
    eligs = [MC.elig_word(i) for i in range(MC.nw)]

    # Build diverse hard-word ordering
    ax_mask = 0
    for li, gri in enumerate(used):
        if sum(1 for c in G57.rays_z[gri] if c != C.ZERO) == 1:
            ax_mask |= 1 << li
    hard_order = sorted(
        range(MC.nw),
        key=lambda i: ((MC.rset_masks[i] & ax_mask).bit_count(), eligs[i].bit_count(), MC.rset_masks[i].bit_count()),
    )

    # Shift ref_G into the Voronoi fundamental domain if using Voronoi cuts!
    if stab_sz > 1 and raw_scuts:
        Fm = E.hmat9(C.hi_to_float9(DEFAULT_VORONOI_F))
        z_c = [np.exp(1j * np.pi * k / 3.0) for k in range(6)]
        best_G = ref_G; best_v = -1e18
        sset = {frozenset(s) for s in settings_grays}
        for spec, rp in zip(G57.g432_specs, G57.g432_rperms):
            if all(frozenset(rp[r] for r in s) in sset for s in settings_grays):
                perm, ai, bi, cjf = spec
                diag = [1.0+0j, z_c[ai], z_c[bi]]
                U = np.zeros((3, 3), dtype=complex)
                for r in range(3): U[r, perm[r]] = diag[perm[r]]
                Gg = U @ (ref_G.conj() if cjf else ref_G) @ U.conj().T
                v = np.trace(Fm @ Gg).real
                if v > best_v:
                    best_v = v; best_G = Gg
        ref_G = best_G

    cone_ref = E.FastCone(MC, G=ref_G * 3.0, force_complex=True)
    deadline = time.time() + tree_budget

    # --- Tier 2: Try up to 4 diverse (K+1)-cliques ---
    rng = np.random.default_rng(seed + 77)
    best_cl = []
    best_cl_ok = -1
    cand_pools = []
    if len(extra_wis) == K + 1:
        cand_pools.append(list(extra_wis))
    top_n = min(MC.nw, 1000)
    stride = max(1, top_n // 55)
    hp0 = list(dict.fromkeys(hard_order[:40] + hard_order[40:top_n:stride]))[:85]
    cand_pools.append(hp0)
    if top_n > 90:
        for _ in range(2):
            sub = [int(hard_order[i]) for i in rng.choice(top_n, size=min(85, top_n), replace=False)]
            cand_pools.append(sub)

    for cp in cand_pools:
        if time.time() > deadline:
            break
        if len(cp) == K + 1:
            cl = cp
        else:
            cl = E.find_clique(MC, cone_ref, cp, K + 1, budget=18000)
        if len(cl) < K + 1:
            if len(cl) > len(best_cl):
                best_cl = list(cl)
            continue
        cl = cl[:K + 1]
        ok_p = 0
        for i in range(K + 1):
            for j in range(i + 1, K + 1):
                f, _, _ = cert.solve_tuple((eligs[cl[i]] & eligs[cl[j]],), need_cert=False)
                if not f:
                    ok_p += 1
        if ok_p > best_cl_ok:
            best_cl_ok = ok_p; best_cl = list(cl)
        if ok_p == (K + 1) * K // 2:
            # Round all pairs to exact Z[sqrt(-3)]!
            pair_pids = []
            all_r = True
            for i in range(K + 1):
                for j in range(i + 1, K + 1):
                    f, _, pid = cert.solve_tuple((eligs[cl[i]] & eligs[cl[j]],), need_cert=True)
                    if f or pid is None:
                        all_r = False; break
                    pair_pids.append((i, j, pid))
                if not all_r:
                    break
            if all_r:
                n_reg = len(cert.cuts)
                used_c = set()
                for _, _, pid in pair_pids:
                    for ci, _ in cert.prunes[pid]["cuts"]:
                        used_c.add(ci)
                reg_ord = sorted(ci for ci in used_c if ci < n_reg)
                sym_ord = sorted(ci - n_reg for ci in used_c if ci >= n_reg)
                cmap = {old: new for new, old in enumerate(reg_ord)}
                out_cuts = [cert.cuts[ci] for ci in reg_ord]
                out_scuts = []
                for si in sym_ord:
                    cmap[n_reg + si] = len(out_cuts) + len(out_scuts)
                    out_scuts.append(raw_scuts[si])  # [g_idx, div, H9]
                out_pairs = [[i, j, cert.prunes[pid]["Hs"][0],
                              [[cmap[ci], cc] for ci, cc in cert.prunes[pid]["cuts"]]]
                             for i, j, pid in pair_pids]
                cobj = {"type": "clique", "K": K,
                        "words": [list(MC.rep_word(w)) for w in cl],
                        "cuts": out_cuts, "pairs": out_pairs}
                if out_scuts:
                    cobj["voronoi_F"] = list(DEFAULT_VORONOI_F)
                    cobj["sym_cuts"] = out_scuts
                return cobj, {"tier": "clique", "n_cuts": len(out_cuts), "n_sym": len(out_scuts),
                              "stab": stab_sz, "sec": round(time.time()-t0, 3)}

    # --- Tier 3: Fast pure two-phase MRV disjoint K-partition DFS ---
    S = []
    Sset = set()
    # Seed with best clique (often already 12..14/15 pairs pruned!) + extra_wis (if <= 22) + hard words
    for w in best_cl:
        if w not in Sset:
            S.append(w); Sset.add(w)
    for w in extra_wis[:18]:
        if w not in Sset:
            S.append(w); Sset.add(w)
    for w in hp0:
        if len(S) >= max(8, K + 3):
            break
        if w not in Sset:
            S.append(w); Sset.add(w)

    ckeys = {tuple(c[1]) for c in cert.cuts}
    n_sep = 0
    max_sep = 8
    last_nd = 0
    last_G = None
    cand_pool_all = hard_order[:min(MC.nw, 900)]

    def run_dfs(S_list):
        nodes = [0]
        def rec(rem, bins):
            if nodes[0] >= node_cap or time.time() > deadline:
                return ("AB", None, None)
            if bins:
                pr, _, G = cert.check_bins_pruned(bins, need_cert=False)
                if pr:
                    nodes[0] += 1
                    return ("OK", ["P", bins], None)
            else:
                G = ref_G
            if not rem:
                return ("SAT", bins, G)
            nb = len(bins)
            for pos, si in enumerate(rem):
                ew = eligs[S_list[si]]
                for r in range(nb):
                    if (bins[r] & ~ew) == 0:
                        nodes[0] += 1
                        sub = rec(rem[:pos] + rem[pos+1:], bins)
                        if sub[0] == "OK":
                            return ("OK", ["F", si, r, sub[1]], None)
                        return sub
            # MRV ordering via cache + min intersection popcount
            bp = 0; bk = (999, 999999)
            for pos, si in enumerate(rem):
                ew = eligs[S_list[si]]
                if nb == 0:
                    key = (1, ew.bit_count())
                else:
                    live = 0; mp = 999999
                    for r in range(nb):
                        it = bins[r] & ew
                        if it:
                            ck = (it,)
                            if ck in cert.cache and not cert.cache[ck][0]:
                                continue
                            live += 1
                            pc = it.bit_count()
                            if pc < mp:
                                mp = pc
                    if nb < K:
                        live += 1
                    key = (live, mp)
                if key < bk:
                    bk = key; bp = pos
            si = rem[bp]; ew = eligs[S_list[si]]
            rest = rem[:bp] + rem[bp+1:]
            chs = []
            for r in range(nb):
                sub = rec(rest, bins[:r] + (bins[r] & ew,) + bins[r+1:])
                if sub[0] != "OK":
                    return sub
                chs.append(sub[1])
            if nb < K:
                sub = rec(rest, bins + (ew,))
                if sub[0] != "OK":
                    return sub
                chs.append(sub[1])
            nodes[0] += 1
            return ("OK", ["B", si, chs], None)
        res = rec(list(range(len(S_list))), ())
        return res[0], res[1], res[2], nodes[0]

    def round_tree(raw_t):
        if raw_t[0] == "P":
            pr, pid, _ = cert.check_bins_pruned(raw_t[1], need_cert=True)
            return ["P", pid] if (pr and pid is not None) else None
        if raw_t[0] == "F":
            s = round_tree(raw_t[3])
            return ["F", raw_t[1], raw_t[2], s] if s is not None else None
        out = []
        for ch in raw_t[2]:
            s = round_tree(ch)
            if s is None:
                return None
            out.append(s)
        return ["B", raw_t[1], out]

    while time.time() < deadline and len(S) < 62:
        tag, a1, a2, nd = run_dfs(S)
        last_nd = nd
        if tag == "OK":
            et = round_tree(a1)
            if et is not None:
                cobj = W.compact_tree_cert(
                    "tree", K, [list(MC.rep_word(w)) for w in S],
                    cert.cuts, cert.prunes, et,
                    sym_cuts=raw_scuts if raw_scuts else None,
                    voronoi_F=list(DEFAULT_VORONOI_F) if raw_scuts else None,
                )
                return cobj, {
                    "tier": "tree", "n_words": len(S), "n_cuts": len(cobj["cuts"]),
                    "n_sym": len(cobj.get("sym_cuts", [])), "n_prunes": len(cobj["prunes"]),
                    "nodes": nd, "stab": stab_sz, "sec": round(time.time()-t0, 3),
                }
            break
        if tag == "AB":
            break
        lbins, lG = a1, a2
        last_G = lG
        # Only separate if lG violates a small word (capped at max_sep)
        if lG is not None and n_sep < max_sep and len(cert.cuts) < 85:
            acs = W.separate_G_exact(G57, MC, settings_grays, lG, max_add=3, start_wi=(n_sep * 131) % MC.nw)
            got = 0
            for _, ww, hh in acs:
                kk = tuple(hh)
                if kk not in ckeys:
                    ckeys.add(kk); cert.add_cut(ww, hh); got += 1
            if got > 0:
                n_sep += 1
                continue
        # Instant bitcount prefilter -> top 38 words -> exact cone_g check!
        cands = sorted(
            (wi for wi in cand_pool_all if wi not in Sset),
            key=lambda wi: (max((b & eligs[wi]).bit_count() for b in lbins),
                            sum((b & eligs[wi]).bit_count() for b in lbins)),
        )[:38]
        cg = E.FastCone(MC, G=(lG * 3.0 if lG is not None else np.eye(3)), force_complex=True)
        bwi = None; bsc = (999, 999999)
        for wi in cands:
            ew = eligs[wi]
            okb = 0; tp = 0
            for b in lbins:
                it = b & ew
                if it and cg.feasible(it):
                    okb += 1; tp += it.bit_count()
            if (okb, tp) < bsc:
                bsc = (okb, tp); bwi = wi
                if okb == 0:
                    break
        if bwi is None:
            break
        S.append(bwi); Sset.add(bwi)

    info = {"tier": "unresolved", "n_S": len(S), "n_cuts": len(cert.cuts),
            "last_nodes": last_nd, "best_cl": len(best_cl), "best_cl_ok": best_cl_ok,
            "stab": stab_sz, "max_span": round(max_span, 4), "sec": round(time.time()-t0, 3)}
    if last_G is not None:
        ev = np.linalg.eigvalsh((last_G + last_G.conj().T) / 2.0)[::-1]
        info["last_G_eig"] = [round(float(x), 5) for x in ev]
    return None, info


_G57 = None
def _init_w():
    global _G57
    _G57 = C.GlobalE57()


def _run_m8_item(args):
    idx, sz, w_class, g_hint, w_bud, t_bud, ncap = args
    sgr = [_G57.bases[b] for b in idx]
    gh = E.hmat9(np.array(g_hint)) if g_hint is not None else None
    cobj, info = certify_orbit_v2(
        _G57, sgr, K=5, max_exact=6561, n_pool=1200,
        w_budget=w_bud, tree_budget=t_bud, node_cap=ncap,
        use_voronoi=True, seed=sum(idx)*19 + 5, ref_G_hint=gh,
    )
    info["idx"] = idx; info["orbit_size"] = sz; info["w_class"] = w_class
    return info, ({"idx": idx, "orbit_size": sz, "proof": cobj} if cobj else None)


def _run_m11_item(args):
    idx, sz, extra_w, w_bud, t_bud, ncap = args
    sgr = [_G57.bases[b] for b in idx]
    cobj, info = certify_orbit_v2(
        _G57, sgr, K=4, max_exact=10000, n_pool=1000, extra_words=extra_w,
        w_budget=w_bud, tree_budget=t_bud, node_cap=ncap,
        use_voronoi=True, seed=sum(idx)*23 + 4,
    )
    info["idx"] = idx; info["orbit_size"] = sz
    return info, ({"idx": idx, "orbit_size": sz, "proof": cobj} if cobj else None)


def _run_hybrid_item(args):
    tag, bt, tt, sz, K, extra_w, w_bud, t_bud, ncap = args
    sgr = [_G57.bases[b] for b in bt] + [_G57.titov_povms[t] for t in tt]
    cobj, info = certify_orbit_v2(
        _G57, sgr, K=K, max_exact=12000, n_pool=900, extra_words=extra_w,
        w_budget=w_bud, tree_budget=t_bud, node_cap=ncap,
        use_voronoi=True, seed=sum(bt)*17 + sum(tt)*31 + K,
    )
    info["tag"] = tag; info["bases"] = bt; info["titov"] = tt; info["orbit_size"] = sz; info["K"] = K
    return info, ({"tag": tag, "bases": bt, "titov": tt, "orbit_size": sz, "K": K, "proof": cobj} if cobj else None)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--mode", choices=("m8", "m11", "hybrid_et"), required=True)
    ap.add_argument("--procs", type=int, default=8)
    ap.add_argument("--w-budget", type=float, default=4.5)
    ap.add_argument("--t-budget", type=float, default=12.0)
    ap.add_argument("--node-cap", type=int, default=2500)
    ap.add_argument("--limit", type=int, default=0)
    ap.add_argument("--pass2", action="store_true")
    args = ap.parse_args()

    verify_voronoi_identity()
    print(f"Voronoi exact identity self-check OK! Starting mode={args.mode} procs={args.procs}", flush=True)
    t0 = time.time()

    if args.mode == "m8":
        t1_rows = [json.loads(l) for l in open(os.path.join(R5, "results", "e57_m8_tier1_class.jsonl"))]
        live = [r for r in t1_rows if r["w_class"] != "exact_empty_W"]
        already = {}
        out_gz = os.path.join(R5, "certs", "e57_m8_live_exact.json.gz")
        if args.pass2 and os.path.exists(out_gz):
            prev = json.loads(gzip.open(out_gz, "rt").read())
            for e in prev["entries"]:
                already[tuple(e["idx"])] = e
            live = [r for r in live if tuple(r["idx"]) not in already]
        # Order smallest nw first (fastest wins first!)
        live.sort(key=lambda r: (r["nw"], r["orbit_size"]))
        if args.limit:
            live = live[:args.limit]
        tasks = [(r["idx"], r["orbit_size"], r["w_class"], r.get("witness_G_hvec9"),
                  args.w_budget, args.t_budget, args.node_cap) for r in live]
        print(f"E57 m=8 live to certify: {len(tasks)} (already={len(already)})", flush=True)
        entries = dict(already)
        infos = []
        hc = Counter(); cc = Counter()
        with Pool(args.procs, initializer=_init_w) as pool:
            for i, (info, ent) in enumerate(pool.imap_unordered(_run_m8_item, tasks), 1):
                infos.append(info)
                hc[info["tier"]] += 1; cc[info["tier"]] += info["orbit_size"]
                if ent is not None:
                    entries[tuple(ent["idx"])] = ent
                if i % 25 == 0 or i == len(tasks):
                    print(f"  [m8_t23] {i}/{len(tasks)} ({time.time()-t0:.1f}s) {dict(hc)} cfgs={dict(cc)}", flush=True)
                if i % 75 == 0:
                    tmp_p = out_gz + ".tmp"
                    with gzip.open(tmp_p, "wt", encoding="utf-8", compresslevel=6) as f:
                        json.dump({"kind": "e57_all_state_bundle_zsqrt3", "m": 8, "K": 5,
                                   "tier": "live_clique_tree", "entries": [entries[k] for k in sorted(entries)]},
                                  f, separators=(",", ":"))
                    os.replace(tmp_p, out_gz)
        out_list = [entries[k] for k in sorted(entries)]
        with gzip.open(out_gz, "wt", encoding="utf-8", compresslevel=9) as f:
            json.dump({"kind": "e57_all_state_bundle_zsqrt3", "m": 8, "K": 5,
                       "tier": "live_clique_tree", "entries": out_list}, f, separators=(",", ":"))
        suffix = "p2" if args.pass2 else "p1"
        with open(os.path.join(R5, "results", f"e57_m8_tier23_{suffix}.jsonl"), "w") as f:
            for info in sorted(infos, key=lambda x: x["idx"]):
                f.write(json.dumps(info) + "\n")
        print(f"SAVED {len(out_list)} live m=8 exact certs ({os.path.getsize(out_gz):,} B gz) in {time.time()-t0:.1f}s", flush=True)

    elif args.mode == "m11":
        t1_p = os.path.join(R5, "results", "e57_m11_tier1_class.jsonl")
        emp_set = set()
        if os.path.exists(t1_p):
            for l in open(t1_p):
                r = json.loads(l)
                if r["w_class"] == "exact_empty_W":
                    emp_set.add(tuple(r["idx"]))
        r4_rows = [json.loads(l) for l in open(os.path.join(R4, "results", "e57_m11_final.jsonl"))]
        live = [r for r in r4_rows if tuple(r["idx"]) not in emp_set]
        already = {}
        out_gz = os.path.join(R5, "certs", "e57_m11_live_exact.json.gz")
        if args.pass2 and os.path.exists(out_gz):
            prev = json.loads(gzip.open(out_gz, "rt").read())
            for e in prev["entries"]:
                already[tuple(e["idx"])] = e
            live = [r for r in live if tuple(r["idx"]) not in already]
        # Prioritize: (1) dead_at_I (non-maximal W!), (2) excluded_clique, (3) tightest excluded_lb,
        # (4) smallest n_S excluded_4part_at_I (fastest exact trees!)
        def prio(r):
            st = r["status"]
            has0 = 0 if 0 in r["idx"] else 1
            if st == "dead_at_I": return (0, has0, r["orbit_size"])
            if st == "excluded_clique": return (1, has0, r["orbit_size"])
            if st == "excluded_lb": return (2, r.get("best_lb", 9.0), has0)
            return (3, has0, r.get("n_S", 99), -r["orbit_size"])
        live.sort(key=prio)
        if args.limit:
            live = live[:args.limit]
        tasks = []
        for r in live:
            ew = r.get("clique_words") or r.get("S_words") or ()
            tasks.append((r["idx"], r["orbit_size"], ew, args.w_budget, args.t_budget, args.node_cap))
        print(f"E57 m=11 live to certify: {len(tasks)} (emptyW={len(emp_set)}, already={len(already)})", flush=True)
        entries = dict(already)
        infos = []
        hc = Counter(); cc = Counter()
        with Pool(args.procs, initializer=_init_w) as pool:
            for i, (info, ent) in enumerate(pool.imap_unordered(_run_m11_item, tasks), 1):
                infos.append(info)
                hc[info["tier"]] += 1; cc[info["tier"]] += info["orbit_size"]
                if ent is not None:
                    entries[tuple(ent["idx"])] = ent
                if i % 40 == 0 or i == len(tasks):
                    print(f"  [m11_t23] {i}/{len(tasks)} ({time.time()-t0:.1f}s) {dict(hc)} cfgs={dict(cc)}", flush=True)
                if i % 120 == 0:
                    tmp_p = out_gz + ".tmp"
                    with gzip.open(tmp_p, "wt", encoding="utf-8", compresslevel=6) as f:
                        json.dump({"kind": "e57_all_state_bundle_zsqrt3", "m": 11, "K": 4,
                                   "tier": "live_clique_tree", "entries": [entries[k] for k in sorted(entries)]},
                                  f, separators=(",", ":"))
                    os.replace(tmp_p, out_gz)
        out_list = [entries[k] for k in sorted(entries)]
        with gzip.open(out_gz, "wt", encoding="utf-8", compresslevel=9) as f:
            json.dump({"kind": "e57_all_state_bundle_zsqrt3", "m": 11, "K": 4,
                       "tier": "live_clique_tree", "entries": out_list}, f, separators=(",", ":"))
        suffix = "p2" if args.pass2 else "p1"
        with open(os.path.join(R5, "results", f"e57_m11_tier23_{suffix}.jsonl"), "w") as f:
            for info in sorted(infos, key=lambda x: x["idx"]):
                f.write(json.dumps(info) + "\n")
        print(f"SAVED {len(out_list)} live m=11 exact certs ({os.path.getsize(out_gz):,} B gz) in {time.time()-t0:.1f}s", flush=True)

    elif args.mode == "hybrid_et":
        rows = [json.loads(l) for l in open(os.path.join(R5, "results", "hybrid_e57_titov.jsonl"))]
        # Certify ALL orbits of flagship families: nine_plus_1T, nine_plus_2T, 10T_plus_1E, 9T_plus_1E, 8of9_plus_1T!
        want = {"nine_plus_1T", "nine_plus_2T", "10T_plus_1E", "9T_plus_1E", "8of9_plus_1T"}
        sel = [r for r in rows if r["tag"] in want]
        already = {}
        out_gz = os.path.join(R5, "certs", "hybrid_e57_titov_exact.json.gz")
        if args.pass2 and os.path.exists(out_gz):
            prev = json.loads(gzip.open(out_gz, "rt").read())
            for e in prev["entries"]:
                already[(e["tag"], tuple(e["bases"]), tuple(e["titov"]))] = e
            sel = [r for r in sel if (r["tag"], tuple(r["bases"]), tuple(r["titov"])) not in already]
        tasks = [(r["tag"], r["bases"], r["titov"], r["orbit_size"], r["target"],
                  r.get("clique_words") or r.get("S_words") or (),
                  args.w_budget, args.t_budget, args.node_cap) for r in sel]
        print(f"Hybrid E57+Titov to certify exact all-state: {len(tasks)} (already={len(already)})", flush=True)
        entries = dict(already)
        infos = []
        hc = Counter()
        with Pool(args.procs, initializer=_init_w) as pool:
            for i, (info, ent) in enumerate(pool.imap_unordered(_run_hybrid_item, tasks), 1):
                infos.append(info)
                hc[(info["tag"], info["tier"])] += 1
                if ent is not None:
                    entries[(ent["tag"], tuple(ent["bases"]), tuple(ent["titov"]))] = ent
                if i % 20 == 0 or i == len(tasks):
                    print(f"  [hyb_ex] {i}/{len(tasks)} ({time.time()-t0:.1f}s) {dict(Counter(x['tier'] for x in infos))}", flush=True)
        out_list = [entries[k] for k in sorted(entries)]
        with gzip.open(out_gz, "wt", encoding="utf-8", compresslevel=9) as f:
            json.dump({"kind": "e57_titov_hybrid_bundle_zsqrt3", "entries": out_list}, f, separators=(",", ":"))
        suffix = "p2" if args.pass2 else "p1"
        with open(os.path.join(R5, "results", f"hybrid_et_exact_{suffix}.jsonl"), "w") as f:
            for info in sorted(infos, key=lambda x: (x["tag"], x["bases"], x["titov"])):
                f.write(json.dumps(info) + "\n")
        print(f"SAVED {len(out_list)} hybrid exact certs ({os.path.getsize(out_gz):,} B gz):", flush=True)
        for k, v in sorted(hc.items()):
            print(f"  {k}: {v}", flush=True)


if __name__ == "__main__":
    main()
