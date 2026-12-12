#!/usr/bin/env python3
"""Round 8 general-POVM screening core (untrusted numerical solver helper).

Screens arbitrary fixed rank-one Alice setting sets S_0, ..., S_{m-1} (projective
bases AND/OR non-projective k-outcome POVMs) against ARBITRARY finite complex
non-projective Bob POVMs {E_{y,b}} at G = I_3/3 and at non-maximal G in W(MC).

Key soundness invariants:
  - Uses ALL special lines (conj(a x b)) + single-ray planes (a^perp) of the full
    ray configuration (never restricted to 3-outcome ONBs).
  - Real configurations with real symmetric G automatically use exact 6-dim real
    symmetric mode via R_{y,b} = (F_{y,b} + overline{F_{y,b}})/2 = Re(F_{y,b}).
  - `run_cg_rigorous` applies `mu = np.where(mu_raw > mu_cut, mu_raw, 0.0)`
    strictly BEFORE computing `msum = float(mu.sum())`, and `price_best_first_r8`
    prices over the exact positive support `mu > 0.0` (zero truncation gap).
  - Away from G = I_3/3, ALWAYS verifies `check_in_W(MC, G)` first and filters
    seed columns with `filter_seeds=True`.
  - Records `comp` (`True` iff ALL inclusion-minimal raysets are included).
"""
import heapq
import itertools
import math
import os
import random
import sys
import time
import warnings

for _v in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "VECLIB_MAXIMUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[_v] = "1"
warnings.filterwarnings("ignore")

import clarabel
import numpy as np
import scipy.sparse as sp

R8 = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(R8))
for _p in (
    os.path.join(ROOT, "round4", "lib8to11"),
    os.path.join(ROOT, "round5", "lib8to11"),
    os.path.join(ROOT, "search"),
):
    if _p not in sys.path:
        sys.path.insert(0, _p)

import engine as E  # noqa: E402
import run_e57_kpart as RK  # noqa: E402
from cover import maximal_masks, milp_min_cover  # noqa: E402

SOLVED = ("Solved", "AlmostSolved")


def dedup_setting_rays(settings_vecs, tol=1e-9):
    """Deduplicate raw rank-one ray vectors across m settings.
    Returns (distinct_unit_vecs, settings_ridx)."""
    distinct = []
    s_ridx = []
    for s in settings_vecs:
        cur = []
        for raw in s:
            v = np.asarray(raw, dtype=complex)
            nm = float(np.linalg.norm(v))
            assert nm > 1e-12, "zero ray vector"
            v = v / nm
            hit = None
            for idx, u in enumerate(distinct):
                if abs(abs(np.vdot(u, v)) - 1.0) < tol:
                    hit = idx
                    break
            if hit is None:
                hit = len(distinct)
                distinct.append(v)
            cur.append(hit)
        s_ridx.append(tuple(cur))
    return distinct, s_ridx


def build_mc_r8(distinct_vecs, settings_ridx, max_exact=8500, n_sample=2600, seed=0, tol=1e-9):
    """Build MinConfig using exact complete minimal raysets whenever total <= max_exact."""
    masks, total = E.compute_minimal_rayset_masks(settings_ridx, max_total=max_exact)
    if masks is not None:
        MC = E.MinConfig(distinct_vecs, settings_ridx, rset_masks=masks, is_complete=True, tol=tol)
        MC.total_min_raysets = total
        return MC
    masks, total, is_comp = E.sample_minimal_rayset_masks(
        settings_ridx, n_sample=n_sample, seed=seed, include_smallest=True,
    )
    MC = E.MinConfig(distinct_vecs, settings_ridx, rset_masks=masks, is_complete=is_comp, tol=tol)
    MC.total_min_raysets = total
    return MC


def line_inc_stats(MC):
    """Return (max_inc, n_ge3, hist_dict) for special-line ray incidences."""
    hist = {}
    mx = 0
    ge3 = 0
    for inc in MC.line_inc:
        c = inc.bit_count()
        hist[c] = hist.get(c, 0) + 1
        if c > mx:
            mx = c
        if c >= 3:
            ge3 += 1
    return mx, ge3, {str(k): hist[k] for k in sorted(hist)}


def extract_povm_effects(cone, E_mask):
    """Solve Clarabel feasibility for generator mask E_mask and return explicit
    steered operators F_b >= 0 (plus normalized rank-1/rank-2 vectors) summing to
    G = cone.Gfix / 3.0, or None if infeasible."""
    nl = cone.nl
    Ls = [g for g in range(nl) if (E_mask >> g) & 1]
    Ps = [p for p in range(cone.nr) if (E_mask >> (nl + p)) & 1]
    nL, nP = len(Ls), len(Ps)
    if nL == 0 and nP == 0:
        return None
    d, sd = cone.dim, cone.soc_d
    nvar = nL + sd * nP
    rows, cols, vals = [], [], []
    for q, g in enumerate(Ls):
        lv = cone.Lvec[g]
        for i in range(d):
            if lv[i] != 0.0:
                rows.append(i); cols.append(q); vals.append(lv[i])
    for q, p in enumerate(Ps):
        Bm = cone.Pmat[p]
        c0 = nL + sd * q
        for i in range(d):
            for j in range(sd):
                v = Bm[i, j]
                if v != 0.0:
                    rows.append(i); cols.append(c0 + j); vals.append(v)
    b = list(cone.gvec)
    r = d
    cones = [clarabel.ZeroConeT(d)]
    if nL:
        for q in range(nL):
            rows.append(r + q); cols.append(q); vals.append(-1.0); b.append(0.0)
        r += nL
        cones.append(clarabel.NonnegativeConeT(nL))
    for q in range(nP):
        c0 = nL + sd * q
        for j in range(sd):
            rows.append(r + j); cols.append(c0 + j); vals.append(-1.0); b.append(0.0)
        r += sd
        cones.append(clarabel.SecondOrderConeT(sd))
    A = sp.csc_matrix((vals, (rows, cols)), shape=(r, nvar))
    st = clarabel.DefaultSettings()
    st.verbose = False
    st.max_iter = 200
    st.tol_gap_abs = 1e-11
    st.tol_gap_rel = 1e-11
    st.tol_feas = 1e-11
    sol = clarabel.DefaultSolver(sp.csc_matrix((nvar, nvar)), np.zeros(nvar), A, np.array(b), cones, st).solve()
    status = str(sol.status).split(".")[-1]
    if status not in SOLVED:
        return None
    x = np.array(sol.x, dtype=float)
    effects = []
    for q, g in enumerate(Ls):
        w = float(x[q]) / 3.0
        if w > 1e-9:
            v = np.asarray(cone.MC.lines[g], dtype=complex)
            effects.append((w, v, "line", g))
    for q, p in enumerate(Ps):
        y = x[nL + sd * q : nL + sd * (q + 1)]
        if cone.real_mode:
            Y = np.array([[y[0] + y[1], y[2]], [y[2], y[0] - y[1]]], dtype=float) / 6.0
        else:
            Y = np.array([[y[0] + y[1], y[2] + 1j * y[3]], [y[2] - 1j * y[3], y[0] - y[1]]], dtype=complex) / 6.0
        U = np.asarray(cone.planes[p], dtype=complex)
        ev, ec = np.linalg.eigh(Y)
        for lam, vec in zip(ev, ec.T):
            if lam > 1e-9:
                v = U @ vec
                v = v / np.linalg.norm(v)
                effects.append((float(lam), v, "plane", p))
    tot = sum(w * np.outer(v, v.conj()) for w, v, _, _ in effects)
    G_target = cone.Gfix / 3.0
    comp_err = float(np.max(np.abs(tot - G_target)))
    return {"effects": effects, "n_outcomes": len(effects), "comp_err": comp_err}


def greedy_nonproj_cols(MC, cone, n_cols=20, seed=0, deadline=None):
    """Generate genuine feasible (often non-projective!) word-cover columns by
    starting from high-incidence line subsets and greedily intersecting words."""
    rng = random.Random(seed)
    nw = MC.nw
    eligs = [MC.elig_word(w) for w in range(nw)]
    cols = []
    seen = set()

    # 1. Pure high-incidence special-line cones (catches trine+e_2, Titov 4-outcome, real 8-outcome!)
    by_inc = sorted(range(MC.nl), key=lambda g: -MC.line_inc[g].bit_count())
    for k_top in (4, 6, 8, 12, 16, 24, 36):
        if k_top <= MC.nl:
            E0 = 0
            for g in by_inc[:k_top]:
                E0 |= 1 << g
            if cone.feasible(E0):
                cm = E.closure_mask(MC, E0)
                if cm and cm not in seen:
                    seen.add(cm); cols.append(cm)

    # 2. High-incidence line unions + single axis line or plane (catches trine+e_2, Titov 4-outcome, etc.!)
    inc_vals = [MC.line_inc[g].bit_count() for g in range(MC.nl)]
    max_inc = max(inc_vals, default=0)
    for thr in sorted({max_inc, max(3, max_inc - 1), max(3, MC.m - 2)}, reverse=True):
        if thr < 3:
            continue
        hi_lines = [g for g in range(MC.nl) if inc_vals[g] >= thr]
        if not (2 <= len(hi_lines) <= 24):
            continue
        E_hi = 0
        for g in hi_lines:
            E_hi |= 1 << g
        if cone.feasible(E_hi):
            cm = E.closure_mask(MC, E_hi)
            if cm and cm not in seen:
                seen.add(cm); cols.append(cm)
        if len(hi_lines) <= 12:
            # Try adding any single special line g' (finds trine + e_2, k-gon + axis!)
            for g2 in by_inc[:min(MC.nl, 60)]:
                if (E_hi >> g2) & 1:
                    continue
                E1 = E_hi | (1 << g2)
                if cone.feasible(E1):
                    cm = E.closure_mask(MC, E1)
                    if cm and cm not in seen:
                        seen.add(cm); cols.append(cm)
            # Also try adding any single ray plane r^perp
            for r in range(min(MC.nr, 24)):
                E1 = E_hi | (1 << (MC.nl + r))
                if cone.feasible(E1):
                    cm = E.closure_mask(MC, E1)
                    if cm and cm not in seen:
                        seen.add(cm); cols.append(cm)

    # 2b. Planar k-outcome splits: for each distinct ray r with >= 3 special lines in r^perp,
    # test (high-incidence lines perp r) union (any special line parallel to r, i.e. ray r itself)!
    if MC.nl <= 260:
        L_arr = np.asarray(MC.lines, dtype=complex) if MC.nl else np.zeros((0, 3), dtype=complex)
        for r in range(MC.nr):
            rv = MC.distinct[r]
            if MC.nl == 0:
                break
            ov_r = np.abs(L_arr @ rv.conj())
            par_idx = np.nonzero(ov_r > 1.0 - MC.tol)[0]
            if len(par_idx) == 0:
                continue
            g_axis = int(par_idx[0])
            perp_ls = [g for g in range(MC.nl) if (MC.line_inc[g] >> r) & 1]
            if len(perp_ls) < 3:
                continue
            # All lines in r^perp, and top-incidence subset in r^perp
            for sub_thr in sorted({max(inc_vals[g] for g in perp_ls), 3, 2}, reverse=True):
                sub_l = [g for g in perp_ls if inc_vals[g] >= sub_thr]
                if len(sub_l) >= 3:
                    Ep = 1 << g_axis
                    for g in sub_l:
                        Ep |= 1 << g
                    if cone.feasible(Ep):
                        cm = E.closure_mask(MC, Ep)
                        if cm and cm not in seen:
                            seen.add(cm); cols.append(cm)

    # 3. Randomized greedy feasible word intersections (discovers arbitrary multi-outcome POVMs)
    order_base = list(range(nw))
    for _ in range(n_cols):
        if deadline is not None and time.time() > deadline:
            break
        w0 = rng.randrange(nw)
        curE = eligs[w0]
        if not cone.feasible(curE):
            continue
        # Add compatible words prioritizing highest overlap with curE
        sample_w = rng.sample(order_base, min(nw, 48))
        sample_w.sort(key=lambda w: -(curE & eligs[w]).bit_count())
        for w in sample_w:
            E2 = curE & eligs[w]
            if E2 == curE:
                continue
            if E2 and cone.feasible(E2):
                curE = E2
        cm = E.closure_mask(MC, curE)
        if cm and cm not in seen:
            seen.add(cm); cols.append(cm)
    return cols


def price_best_first_r8(MC, mu, cone, node_budget=30000, deadline=None, max_collect=0, stop_w=None):
    """Best-first branch-and-bound for max mu(T) over cone-feasible word sets T.
    IMPORTANT: expects `mu` ALREADY truncated via `mu = np.where(mu_raw > mu_cut, mu_raw, 0.0)`
    and iterates over ALL `mu[i] > 0.0` so `sum(mu) / U` has ZERO truncation gap!"""
    words = [int(i) for i in np.argsort(-mu) if mu[i] > 0.0]
    if not words:
        return 0.0, None, 0.0, 0, True, []
    elig = [MC.elig_word(w) for w in words]
    wmu = [float(mu[w]) for w in words]
    n = len(words)
    allE = (1 << MC.ng) - 1
    best = 0.0
    bestT = None
    collected = []
    heap = [(-sum(wmu), 0.0, 0, (), allE)]
    nodes = 0
    while heap:
        negb, wT, pos, T, Ecur = heapq.heappop(heap)
        b = -negb
        if b <= best + 1e-12:
            return best, bestT, best, nodes, True, collected
        if stop_w is not None and b < stop_w and best < stop_w:
            return best, bestT, b, nodes, False, collected
        nodes += 1
        if nodes > node_budget or (deadline is not None and time.time() > deadline):
            return best, bestT, max(best, b), nodes, False, collected
        # Fast column-harvest exit on early unseeded iterations with huge dual violation:
        # `max(best, b)` remains a 100% valid upper bound on max mu(T).
        if nodes >= 250 and best > 1.5 and (stop_w is None or b > stop_w * 1.25) and (max_collect == 0 or len(collected) >= min(max_collect, 4)):
            return best, bestT, max(best, b), nodes, False, collected
        for q in range(pos, n):
            E2 = Ecur & elig[q]
            if E2 == 0 or not cone.feasible(E2):
                continue
            wT2 = wT + wmu[q]
            T2 = T + (words[q],)
            if max_collect and wT2 > 1.0 + 1e-6 and len(collected) < max_collect:
                collected.append((wT2, E2))
            if wT2 > best:
                best = wT2
                bestT = (T2, E2)
            rest = 0.0
            for q2 in range(q + 1, n):
                if E2 & elig[q2]:
                    rest += wmu[q2]
            b2 = wT2 + rest
            if b2 > best + 1e-12:
                heapq.heappush(heap, (-b2, wT2, q + 1, T2, E2))
    return best, bestT, best, nodes, True, collected


def run_cg_rigorous(MC, cone, init_cols=None, seed_proj=False, filter_seeds=False,
                    seed_greedy=0, stop_lb=None, seconds=30.0, max_iter=150,
                    node_budget=30000, multi_col=4, use_ipm=False,
                    check_singletons=True, mu_cut=1e-9, return_cols=False):
    """Rigorous general-POVM column generation with Farley lower bounds.
    Applies `mu = np.where(mu_raw > mu_cut, mu_raw, 0.0)` strictly BEFORE
    forming `msum = float(mu.sum())`, eliminating any tiny-dual truncation gap."""
    nb = MC.nw
    t0 = time.time()
    deadline = t0 + seconds
    seeds = list(init_cols or [])
    if seed_proj:
        seeds += MC.proj_masks(include_type_iii=(MC.nl <= 160))
    nseed0 = len(seeds)
    if filter_seeds:
        seeds = [c for c in seeds if cone.feasible(E.col_elig(MC, c))]
    if seed_greedy > 0:
        seeds += greedy_nonproj_cols(MC, cone, n_cols=seed_greedy, seed=13,
                                     deadline=min(deadline, t0 + seconds * 0.25))
    cols = maximal_masks([1 << i for i in range(nb)] + seeds)

    best_lb = 0.0
    best_mu_info = None
    best_mu_vec = None
    val = None
    complete = False
    iters = 0

    for it in range(max_iter):
        if time.time() > deadline:
            break
        iters = it + 1
        val, mu_raw = E.lp_dual_highs(cols, nb, ipm=(use_ipm and it < max_iter - 1))
        # Apply strict nonneg truncation before summing dual weights:
        mu = np.where(mu_raw > mu_cut, mu_raw, 0.0)
        msum = float(mu.sum())
        if check_singletons:
            for wi in np.nonzero(mu > 0.0)[0]:
                if not cone.in_K(MC.rset_masks[int(wi)]):
                    res = {
                        "status": "dead", "dead_word_idx": int(wi),
                        "dead_word": list(MC.rep_word(int(wi))),
                        "best_lb": float("inf"), "lp_restricted": None,
                        "complete": True, "iters": iters, "nsolve": cone.nsolve,
                        "time": round(time.time() - t0, 3),
                        "n_seeds": nseed0, "n_seeds_feasible": len(seeds),
                        "n_cols": len(cols),
                    }
                    if return_cols:
                        res["cols"] = cols
                    return res
        stop_w = (msum / (stop_lb + 1e-5)) if (stop_lb is not None and msum > stop_lb + 1e-5) else None
        best, bestT, U, nodes, exact, collected = price_best_first_r8(
            MC, mu, cone, node_budget=node_budget, deadline=deadline,
            max_collect=max(0, multi_col * 2), stop_w=stop_w,
        )
        if U > 0.0:
            lb = msum / U
            if lb > best_lb:
                best_lb = lb
                nz = np.nonzero(mu > 0.0)[0]
                best_mu_info = {
                    "sum": round(msum, 9), "U": round(U, 9),
                    "lb": round(lb, 9), "n_supp": int(len(nz)),
                }
                best_mu_vec = mu.copy()
        if stop_lb is not None and best_lb > stop_lb + 1e-5:
            res = {
                "status": "stopped_lb", "lp_restricted": float(val),
                "best_lb": float(best_lb), "complete": False,
                "iters": iters, "nsolve": cone.nsolve,
                "time": round(time.time() - t0, 3), "best_mu": best_mu_info,
                "n_seeds": nseed0, "n_seeds_feasible": len(seeds),
                "n_cols": len(cols),
            }
            if return_cols:
                res["cols"] = cols
                res["best_mu_vec"] = best_mu_vec
            return res
        if exact and best <= 1.0 + 1e-6:
            if use_ipm:
                val, mu_raw = E.lp_dual_highs(cols, nb, ipm=False)
                mu = np.where(mu_raw > mu_cut, mu_raw, 0.0)
                msum = float(mu.sum())
                best2, bestT2, U2, _, exact2, _ = price_best_first_r8(
                    MC, mu, cone, node_budget=node_budget, deadline=deadline,
                )
                if U2 > 0.0 and (msum / U2) > best_lb:
                    best_lb = msum / U2
                    nz = np.nonzero(mu > 0.0)[0]
                    best_mu_info = {
                        "sum": round(msum, 9), "U": round(U2, 9),
                        "lb": round(best_lb, 9), "n_supp": int(len(nz)),
                    }
                    best_mu_vec = mu.copy()
                if exact2 and best2 <= 1.0 + 1e-6:
                    complete = True
                    break
                best, bestT = best2, bestT2
            else:
                complete = True
                break
        new_cols = []
        seen_E = set()
        if bestT is not None and best > 1.0 + 1e-6:
            new_cols.append(E.closure_mask(MC, bestT[1]))
            seen_E.add(bestT[1])
        if multi_col > 1 and collected:
            collected.sort(key=lambda t: -t[0])
            for _, E2 in collected:
                if E2 not in seen_E:
                    new_cols.append(E.closure_mask(MC, E2))
                    seen_E.add(E2)
                    if len(new_cols) >= multi_col:
                        break
        cset = set(cols)
        added = False
        for nc_m in new_cols:
            if nc_m not in cset:
                cols.append(nc_m); cset.add(nc_m); added = True
        if not added:
            break
        cols = maximal_masks(cols)

    res = {
        "status": "complete" if complete else "incomplete",
        "lp_restricted": float(val) if val is not None else None,
        "best_lb": float(best_lb), "complete": bool(complete),
        "iters": iters, "nsolve": cone.nsolve,
        "time": round(time.time() - t0, 3), "best_mu": best_mu_info,
        "n_seeds": nseed0, "n_seeds_feasible": len(seeds),
        "n_cols": len(cols),
    }
    if return_cols:
        res["cols"] = cols
        res["best_mu_vec"] = best_mu_vec
    return res


def check_proj_only_uncovered(MC):
    """Count words NOT covered by 3-outcome projective ONBs from special lines/planes."""
    pm = MC.proj_masks(include_type_iii=(MC.nl <= 160))
    cov = 0
    for c in pm:
        cov |= c
    return MC.nw - (cov & MC.ALL).bit_count(), len(pm)


def make_cone_safe(MC, G=None, tol=1e-9, force_complex=False):
    """Create FastCone guarding against rank-deficient G (min_eig < 1e-8)."""
    cone = E.FastCone(MC, G=G, tol=tol, force_complex=force_complex)
    ev = np.linalg.eigvalsh((cone.Gfix + cone.Gfix.conj().T) / 2.0)
    if float(ev[0]) < 1e-7:
        # Override rank-3 shortcut conservatively if G is near rank-deficient
        orig_solve = cone._solve
        def _feas_rd(Em):
            r = cone.cache.get(Em)
            if r is not None:
                return r
            if Em == 0:
                cone.cache[Em] = False
                return False
            nl = cone.nl
            Ls = [g for g in range(nl) if (Em >> g) & 1]
            Ps = [p for p in range(cone.nr) if (Em >> (nl + p)) & 1]
            ok = orig_solve(Ls, Ps)
            cone.cache[Em] = ok
            return ok
        cone.feasible = _feas_rd
    return cone


def screen_state_povm(MC, target_T, G=None, cg_sec=6.0, clique_pool=36,
                      always_cg=False, exact_lp=False, seed=0,
                      escalate_sec=25.0, do_kpart=True, seed_proj=True):
    """Screen MC at fixed marginal state G (default I_3/3) against arbitrary finite
    complex Bob POVMs for target K = target_T (beating product 45 requires <= target_T).

    Returns clean JSON-serializable dict with explicit `excluded`, `alarm`, `method`,
    `best_lb`, `lp_restricted`, `milp_val`, `kpart_refuted`, `comp`."""
    t0 = time.time()
    is_nonmax = (G is not None and float(np.linalg.norm(G - np.eye(3) / 3.0, "fro")) > 1e-7)
    G_use = (np.eye(3, dtype=complex) / 3.0) if G is None else np.asarray(G, dtype=complex)
    cone = make_cone_safe(MC, G=G_use, tol=1e-9)

    # 1. Exact membership check G in W(MC)
    for wi, rm in enumerate(MC.rset_masks):
        if not cone.in_K(rm):
            return {
                "in_W": False, "dead_word_idx": int(wi), "method": "dead_word",
                "excluded": True, "alarm": False, "best_lb": None,
                "lp_restricted": None, "milp_val": None, "clique_size": 0,
                "kpart_refuted": False, "escalated": False,
                "sec": round(time.time() - t0, 3),
            }

    # 2. Fast (target_T + 1)-clique check on smallest-eligibility words
    eligs = [MC.elig_word(w) for w in range(MC.nw)]
    hard_ord = sorted(range(MC.nw), key=lambda w: (eligs[w].bit_count(), MC.rset_masks[w].bit_count(), w))
    rng = random.Random(seed)
    top_k = min(MC.nw, clique_pool)
    pool = list(hard_ord[:top_k // 2])
    if MC.nw > top_k // 2:
        rem = hard_ord[top_k // 2 : min(MC.nw, max(top_k * 4, 240))]
        pool += rng.sample(rem, min(len(rem), top_k - len(pool)))
    clq = E.find_clique(MC, cone, pool, target_T + 1, budget=8000)
    if len(clq) >= target_T + 1 and not always_cg and not exact_lp:
        return {
            "in_W": True, "method": "clique", "excluded": True, "alarm": False,
            "best_lb": float(len(clq)), "lp_restricted": None, "milp_val": None,
            "clique_size": len(clq), "kpart_refuted": False, "escalated": False,
            "sec": round(time.time() - t0, 3),
        }

    # 3. Rigorous general-POVM column generation (mu_cut applied strictly BEFORE sum!)
    stop_lb = None if exact_lp else (target_T + 0.05)
    rc = run_cg_rigorous(
        MC, cone, seed_proj=seed_proj, filter_seeds=is_nonmax,
        seed_greedy=(16 if (exact_lp or always_cg) else 8),
        stop_lb=stop_lb, seconds=cg_sec, max_iter=(160 if exact_lp else 80),
        node_budget=(40000 if exact_lp else 18000), multi_col=4,
        check_singletons=True, mu_cut=1e-9, return_cols=True,
    )
    blb = max(float(len(clq)), float(rc["best_lb"])) if rc["status"] != "dead" else float("inf")
    if rc["status"] == "dead":
        return {
            "in_W": False, "dead_word_idx": rc["dead_word_idx"], "method": "dead_word_cg",
            "excluded": True, "alarm": False, "best_lb": None,
            "lp_restricted": None, "milp_val": None, "clique_size": len(clq),
            "kpart_refuted": False, "escalated": False,
            "sec": round(time.time() - t0, 3),
        }
    if not exact_lp and blb > target_T + 0.05:
        return {
            "in_W": True, "method": ("clique+cg" if len(clq) >= target_T + 1 else "cg_lb"),
            "excluded": True, "alarm": False, "best_lb": round(blb, 6),
            "lp_restricted": (None if rc["lp_restricted"] is None else round(rc["lp_restricted"], 6)),
            "cg_status": rc["status"], "cg_complete": rc["complete"],
            "n_cols": rc["n_cols"], "milp_val": None,
            "clique_size": len(clq), "kpart_refuted": False, "escalated": False,
            "sec": round(time.time() - t0, 3),
        }

    # 4. Escalation: tight or incomplete! Try MILP on generated columns + deeper CG + exact kpart!
    escalated = (not exact_lp) or (blb <= target_T + 0.05)
    milp_val = None
    cols = rc.get("cols", [])
    if rc["lp_restricted"] is not None and rc["lp_restricted"] <= target_T + 0.5 and len(cols) <= 2500:
        kv, _ = milp_min_cover(cols, MC.nw, time_limit=8.0)
        if kv is not None:
            milp_val = int(kv)
    if milp_val is not None and milp_val <= target_T:
        return {
            "in_W": True, "method": "MILP_HIT", "excluded": False, "alarm": True,
            "best_lb": round(blb, 6), "lp_restricted": round(rc["lp_restricted"], 6),
            "cg_status": rc["status"], "cg_complete": rc["complete"],
            "n_cols": len(cols), "milp_val": milp_val,
            "clique_size": len(clq), "kpart_refuted": False, "escalated": True,
            "sec": round(time.time() - t0, 3),
        }

    # Try fast exact K-partition refutation FIRST (typically ~0.08s vs 22s CG!)
    kpart_ok = False; kpart_S = 0; kpart_nd = 0
    if do_kpart and (not exact_lp) and blb <= target_T + 0.05:
        supp_w0 = []
        bmv0 = rc.get("best_mu_vec")
        if bmv0 is not None:
            supp_w0 = [int(i) for i in np.argsort(-bmv0) if bmv0[i] > 1e-6][:target_T + 8]
        for rtry in range(2):
            sw = (list(dict.fromkeys(list(clq) + supp_w0 + hard_ord[:target_T + 4]))[:target_T + 8]
                  if rtry == 0 else rng.sample(hard_ord[:min(MC.nw, 400)], min(MC.nw, target_T + 6)))
            ok, S_ref, nd = RK.refute_kpart(MC, cone, K=target_T, seed_wis=sw,
                                            max_steps=38, node_cap=12000, time_cap=2.5)
            if ok:
                kpart_ok = True; kpart_S = len(S_ref); kpart_nd = int(nd)
                return {
                    "in_W": True, "method": "kpart_refute", "excluded": True, "alarm": False,
                    "best_lb": round(blb, 6),
                    "lp_restricted": (None if rc["lp_restricted"] is None else round(rc["lp_restricted"], 6)),
                    "cg_status": rc["status"], "cg_complete": rc["complete"],
                    "n_cols": len(cols), "milp_val": milp_val,
                    "clique_size": len(clq), "kpart_refuted": True,
                    "kpart_S_len": kpart_S, "kpart_nodes": kpart_nd,
                    "escalated": True, "sec": round(time.time() - t0, 3),
                }
        # Only if fast kpart did NOT refute K = target_T, run heavy CG + MILP + deep kpart escalation!
        clq2 = E.find_clique(MC, cone, hard_ord[:min(MC.nw, 72)], target_T + 1, budget=20000)
        if len(clq2) >= target_T + 1:
            blb = max(blb, float(len(clq2)))
            return {
                "in_W": True, "method": "clique_esc", "excluded": True, "alarm": False,
                "best_lb": round(blb, 6),
                "lp_restricted": (None if rc["lp_restricted"] is None else round(rc["lp_restricted"], 6)),
                "cg_status": rc["status"], "cg_complete": rc["complete"],
                "n_cols": len(cols), "milp_val": milp_val,
                "clique_size": len(clq2), "kpart_refuted": False, "escalated": True,
                "sec": round(time.time() - t0, 3),
            }
        rc2 = run_cg_rigorous(
            MC, cone, init_cols=cols, seed_proj=False, filter_seeds=False,
            seed_greedy=16, stop_lb=(None if exact_lp else target_T + 0.02),
            seconds=escalate_sec, max_iter=150, node_budget=60000,
            multi_col=5, check_singletons=True, mu_cut=1e-9, return_cols=True,
        )
        cols = rc2.get("cols", cols)
        blb = max(blb, float(rc2["best_lb"]))
        rc = rc2
        if rc2["lp_restricted"] is not None and rc2["lp_restricted"] <= target_T + 0.25:
            kv, _ = milp_min_cover(cols, MC.nw, time_limit=10.0)
            if kv is not None:
                milp_val = int(kv)
                if milp_val <= target_T:
                    return {
                        "in_W": True, "method": "MILP_HIT_ESC", "excluded": False, "alarm": True,
                        "best_lb": round(blb, 6), "lp_restricted": round(rc2["lp_restricted"], 6),
                        "cg_status": rc2["status"], "cg_complete": rc2["complete"],
                        "n_cols": len(cols), "milp_val": milp_val,
                        "clique_size": len(clq2), "kpart_refuted": False, "escalated": True,
                        "sec": round(time.time() - t0, 3),
                    }
        if blb <= target_T + 0.01:
            supp_w = []
            bmv = rc2.get("best_mu_vec")
            if bmv is not None:
                supp_w = [int(i) for i in np.argsort(-bmv) if bmv[i] > 1e-6][:target_T + 8]
            for rtry in range(4):
                sw = (list(dict.fromkeys(list(clq2) + supp_w + hard_ord[:target_T + 4]))[:target_T + 8]
                      if rtry == 0 else rng.sample(hard_ord[:min(MC.nw, 450)], min(MC.nw, target_T + 6)))
                ok, S_ref, nd = RK.refute_kpart(MC, cone, K=target_T, seed_wis=sw,
                                                max_steps=46, node_cap=24000, time_cap=5.0)
                if ok:
                    kpart_ok = True; kpart_S = len(S_ref); kpart_nd = int(nd)
                    break

    excl = (blb > target_T + 1e-5) or kpart_ok
    alarm = (not excl) or (milp_val is not None and milp_val <= target_T)
    meth = ("kpart_refute" if kpart_ok else ("cg_lb_esc" if blb > target_T + 1e-5 else "UNRESOLVED_TIGHT"))
    return {
        "in_W": True, "method": meth, "excluded": bool(excl), "alarm": bool(alarm),
        "best_lb": round(blb, 6),
        "lp_restricted": (None if rc["lp_restricted"] is None else round(rc["lp_restricted"], 6)),
        "cg_status": rc["status"], "cg_complete": rc["complete"],
        "n_cols": len(cols), "milp_val": milp_val,
        "clique_size": len(clq), "kpart_refuted": bool(kpart_ok),
        "kpart_S_len": kpart_S, "kpart_nodes": kpart_nd,
        "escalated": bool(escalated), "sec": round(time.time() - t0, 3),
    }


def sample_extreme_W(MC, n_dirs=10, seed=0, force_complex=False):
    """Find distinct verified extreme non-maximal states G in W(MC) via solve_W_active."""
    rng = np.random.default_rng(seed)
    real_mode = (not force_complex) and MC.is_real
    dirs = []
    # Axis diagonal + off-diagonal + random traceless Hermitian/symmetric
    for i in range(3):
        D = np.zeros((3, 3), dtype=complex); D[i, i] = 1.0
        dirs.append(D); dirs.append(-D)
    for _ in range(max(0, n_dirs * 2)):
        A = rng.normal(size=(3, 3))
        if not real_mode:
            A = A + 1j * rng.normal(size=(3, 3))
        D = (A + A.conj().T) / 2.0
        D -= np.trace(D).real * np.eye(3) / 3.0
        nm = float(np.linalg.norm(D, "fro"))
        if nm > 1e-6:
            dirs.append(D / nm)

    out = []
    shared_act = None
    i3 = np.eye(3, dtype=complex) / 3.0
    for D in dirs:
        if len(out) >= n_dirs:
            break
        r = E.solve_W_active(MC, objective_D=D, init_words=shared_act, max_rounds=35,
                             batch_add=14, tol=1e-9, force_complex=force_complex)
        if r["feasible"] is False:
            return "W_empty", []
        if r["feasible"] is not True:
            continue
        shared_act = r["active"]
        G = r["G"]
        G = (G + G.conj().T) / 2.0
        G = G / np.trace(G).real
        if float(np.linalg.norm(G - i3, "fro")) < 5e-4:
            continue
        if any(float(np.linalg.norm(G - prev, "fro")) < 5e-3 for prev in out):
            continue
        # Strictly verify G in W(MC)
        ok_w, _ = E.check_in_W(MC, G, tol=1e-9)
        if not ok_w:
            # Tiny inward pullback toward I/3 if on numerical boundary
            for eps in (1e-6, 1e-5, 1e-4):
                Gt = (1.0 - eps) * G + eps * i3
                if E.check_in_W(MC, Gt, tol=1e-9)[0]:
                    G = Gt; ok_w = True; break
        if ok_w:
            out.append(G)
    return "live_W", out


def screen_config_full(distinct_vecs, settings_ridx, target_T, max_exact=8500,
                       cg_sec=5.0, always_cg=False, exact_lp=False,
                       probe_nonmax=0, seed=0, escalate_sec=20.0):
    """Screen a configuration at I_3/3 (checking W_empty if I_3/3 is dead!) plus
    optional extreme non-maximal states G in W(MC)."""
    MC = build_mc_r8(distinct_vecs, settings_ridx, max_exact=max_exact, seed=seed)
    max_inc, n_ge3, inc_hist = line_inc_stats(MC)
    res_I = screen_state_povm(
        MC, target_T, G=None, cg_sec=cg_sec, always_cg=always_cg,
        exact_lp=exact_lp, seed=seed, escalate_sec=escalate_sec,
    )
    w_status = "live_at_I" if res_I["in_W"] else "unknown"
    nm_results = []
    if not res_I["in_W"]:
        rw = E.solve_W_active(MC, objective_D=None, max_rounds=35, batch_add=14, tol=1e-9)
        if rw["feasible"] is False:
            w_status = "W_empty"
        elif rw["feasible"] is True:
            w_status = "dead_at_I_live_W"
            G0 = rw["G"]
            G0 = (G0 + G0.conj().T) / 2.0
            G0 /= np.trace(G0).real
            ok0, _ = E.check_in_W(MC, G0, tol=1e-9)
            if ok0:
                sr = screen_state_povm(MC, target_T, G=G0, cg_sec=max(cg_sec, 6.0),
                                       always_cg=always_cg, seed=seed + 501, escalate_sec=escalate_sec)
                sr["dist_I"] = round(float(np.linalg.norm(G0 - np.eye(3) / 3.0, "fro")), 6)
                sr["eig"] = [round(float(x), 6) for x in np.linalg.eigvalsh(G0)]
                nm_results.append(sr)
        else:
            w_status = "W_undetermined"

    if probe_nonmax > 0 and w_status in ("live_at_I", "dead_at_I_live_W"):
        wst, gs = sample_extreme_W(MC, n_dirs=probe_nonmax, seed=seed + 909)
        if wst == "W_empty":
            w_status = "W_empty"
        else:
            for gi, Gv in enumerate(gs):
                sr = screen_state_povm(MC, target_T, G=Gv, cg_sec=max(cg_sec, 5.0),
                                       always_cg=False, seed=seed + 1000 + gi, escalate_sec=escalate_sec)
                sr["dist_I"] = round(float(np.linalg.norm(Gv - np.eye(3) / 3.0, "fro")), 6)
                sr["eig"] = [round(float(x), 6) for x in np.linalg.eigvalsh(Gv)]
                nm_results.append(sr)

    any_alarm = bool(res_I["alarm"] or any(x["alarm"] for x in nm_results))
    return {
        "m": MC.m, "target_T": target_T, "is_real": bool(MC.is_real),
        "nr": MC.nr, "nl": MC.nl, "nw": MC.nw,
        "total_min_raysets": MC.total_min_raysets, "comp": bool(MC.is_complete),
        "max_inc": max_inc, "n_inc_ge3": n_ge3, "inc_hist": inc_hist,
        "w_status": w_status, "at_I": res_I,
        "nonmax_probed": len(nm_results),
        "nonmax_all_excluded": all(x["excluded"] for x in nm_results),
        "nonmax_min_lb": (min((x["best_lb"] for x in nm_results if x["best_lb"] is not None), default=None)),
        "nonmax_max_dist_I": (max((x["dist_I"] for x in nm_results), default=0.0)),
        "nonmax_details": nm_results,
        "alarm": any_alarm,
    }
