#!/usr/bin/env python3
"""Track F3, task 2b: fractional cover (all Bob POVMs) at an arbitrary point G
of W, by column generation with best-first pricing and Farley lower bounds.

  * G is any Hermitian PSD matrix (rescaled to trace 3, the Cone convention);
  * every word must be excludable at G (checked first by the SOCP model of
    wsoc.py at G fixed, then per word by Cone SDPs during pricing);
  * the pool is seeded with greedy maximal feasible word sets (random word
    orders) and closed under the configuration symmetries that fix G;
  * at every iteration mu/max(1,U) is dual feasible for the full LP, where U
    is the best-first upper bound on max_T mu(T) over POVM-feasible sets T,
    so sum(mu)/max(1,U) is a valid lower bound on the fractional cover;
  * at the end a HiGHS MILP over the generated columns gives an integer
    cover (constructive upper bound, numerical).
Label: numerical (Clarabel SDP, HiGHS LP/MILP).
"""
import json
import os
import sys
import time
import warnings

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, 'lib'))
sys.path.insert(0, HERE)
import fam_common as FC  # noqa: E402
import run_eval as RE  # noqa: E402
import cg_farley as CF  # noqa: E402
import cg_sym as CS  # noqa: E402

warnings.filterwarnings('ignore')


def elig_table(C, cone):
    nb = len(C.words)
    el = [0] * nb
    for g, mk in enumerate(cone.masks):
        x = mk
        while x:
            low = x & -x
            el[low.bit_length() - 1] |= 1 << g
            x ^= low
    return el


def greedy_columns(cone, nb, el, orders):
    allE = (1 << len(cone.masks)) - 1
    out = []
    for order in orders:
        E = allE
        T = 0
        for w in order:
            E2 = E & el[w]
            if E2 == 0:
                continue
            if E2 == E or cone.feasible(E2):
                E = E2
                T |= 1 << w
        if T:
            out.append(RE.closure_of(cone, nb, E))
    return out


def indep_bound(cone, el, nb, rng, tries=20, tmax=60.0, start_sets=()):
    """Greedy sets S of words that are pairwise NOT jointly excludable at G
    (for each pair the generator set el[w] & el[s] is empty or its cone misses
    G).  No POVM setting excludes two words of S, so every cover needs at
    least |S| settings (numerical: Cone SDP verdicts)."""
    t0 = time.time()
    best = []
    for t in range(tries):
        order = [int(i) for i in rng.permutation(nb)]
        S = []
        for w in order:
            ok = True
            for s in S:
                E = el[w] & el[s]
                if E and cone.feasible(E):
                    ok = False
                    break
            if ok:
                S.append(w)
        if len(S) > len(best):
            best = S
        if time.time() - t0 > tmax:
            break
    return best, t + 1


def run_point(C, G, minutes=5.0, budget=3000, ndives=12, seed=0, log=None, extra_cols=(),
              indep_tries=20, indep_tmax=60.0, skip_cg_above=None, feasible_icols=False):
    import povm_check as PC
    nb = len(C.words)
    G = np.asarray(G, dtype=complex)
    G = (G + G.conj().T) / 2
    G = 3 * G / np.trace(G).real
    t0 = time.time()
    perms = CS.symmetry_word_perms(C, G)
    cone = PC.Cone(C, G)
    el = elig_table(C, cone)
    rng = np.random.default_rng(seed)
    # every word excludable at G?  SOCP model of W with G fixed (wsoc.py); the
    # per-word Cone SDPs are run lazily by the pricing step
    import wsoc
    import cvxpy as cp
    Wm = wsoc.WModel(C)
    prob = cp.Problem(cp.Minimize(0), Wm.cons + [Wm.g == wsoc.hvec(G / 3)])
    prob.solve(solver=cp.CLARABEL)
    bad = [] if prob.status in ('optimal', 'optimal_inaccurate') else ['socp:' + prob.status]
    out = {'symmetries': len(perms), 'unexcludable_at_G': len(bad), 'G_in_W_socp': prob.status}
    if bad:
        out['verdict'] = 'some word not excludable at this G (Cone SDP)'
        out['time'] = round(time.time() - t0, 1)
        return out
    t1 = time.time()
    S, ntries = indep_bound(cone, el, nb, rng, tries=indep_tries, tmax=indep_tmax)
    out['indep_lb'] = len(S)
    out['indep_set'] = S
    out['indep_tries'] = ntries
    if skip_cg_above is not None and len(S) > skip_cg_above:
        out.update({'best_lb': float(len(S)), 'complete': False, 'cg_skipped': True,
                    'time': round(time.time() - t0, 1)})
        return out
    orders = [list(rng.permutation(nb)) for _ in range(ndives)]
    # projected I-columns: greedy dives that first run through the words of a
    # good column at G = I (projective special-line bases), then through all words
    if np.allclose(G, np.eye(3), atol=1e-9):
        icols = list(C.candidate_masks(include_free=False))
    else:
        icols = list(C.candidate_masks(include_free=False))
        icols = sorted(icols, key=FC.popcount, reverse=True)
        if feasible_icols:
            # every candidate projective mask at I that is still feasible at G (its
            # generators still decompose G), taken whole with its closure at G
            keep = []
            for c in icols:
                E = RE.elig_of_set(cone, c)
                if E and cone.feasible(E):
                    keep.append(RE.closure_of(cone, nb, E))
            out['feasible_I_masks'] = len(keep)
            orders_extra = keep
        else:
            orders_extra = []
        icols = icols[:40]
        for c in icols:
            ws = [i for i in range(nb) if (c >> i) & 1]
            rest = [i for i in range(nb) if not (c >> i) & 1]
            orders.append(list(rng.permutation(ws)) + list(rng.permutation(rest)))
        icols = list(orders_extra)
    seeds = greedy_columns(cone, nb, el, orders) + icols
    out['seed_time'] = round(time.time() - t1, 1)
    for c in extra_cols:
        E = RE.elig_of_set(cone, c)
        if E and cone.feasible(E):
            seeds.append(RE.closure_of(cone, nb, E))
    cols = FC.maximal_masks(seeds + [1 << i for i in range(nb)])
    cols = FC.maximal_masks(cols + [CS.apply_perm(c, wp) for c in cols for wp in perms])
    out['seed_sizes'] = sorted({FC.popcount(c) for c in cols}, reverse=True)[:12]
    best_lb, best_U = 0.0, None
    hist = []
    res = None
    it = -1
    val = None
    for it in range(100000):
        val, mu = PC.lp_dual(cols, nb)
        best, bestT, U, nodes, exact = CF.price_best_first(C, mu, cone, budget)
        lb = float(mu.sum() / max(1.0, U))
        if lb > best_lb:
            best_lb, best_U = lb, float(U)
        rec = {'iter': it, 'restricted_lp': float(val), 'price_best': float(best), 'price_upper': float(U),
               'exact': exact, 'nodes': nodes, 'farley_lb': lb, 'best_lb': best_lb, 'ncols': len(cols),
               'sdps': len(cone.cache), 'time': round(time.time() - t0, 1)}
        hist.append(rec)
        if log:
            print(json.dumps(rec), file=log, flush=True)
        if exact and best <= 1 + 1e-7:
            res = {'lp': float(val), 'complete': True, 'best_lb': max(best_lb, float(val))}
            break
        if bestT is not None and best > 1 + 1e-7:
            c = RE.closure_of(cone, nb, bestT[1])
            cols = FC.maximal_masks(cols + [c] + [CS.apply_perm(c, wp) for wp in perms])
        else:
            # pricing found nothing above 1 but was not exact: diversify with dives guided by mu
            order = [int(i) for i in np.argsort(-mu + 1e-6 * rng.random(nb))]
            cols = FC.maximal_masks(cols + greedy_columns(cone, nb, el, [order]))
        if time.time() - t0 > minutes * 60:
            res = {'lp_restricted': float(val), 'complete': False, 'best_lb': best_lb}
            break
    k, sol = FC.milp_min_cover(cols, nb, time_limit=90)
    res['best_lb'] = max(res['best_lb'], float(out.get('indep_lb', 0)))
    out.update(res)
    out.update({'iters': it + 1, 'ncols': len(cols), 'int_upper': k, 'best_farley_U': best_U,
                'int_sizes': None if sol is None else sorted((FC.popcount(x) for x in sol), reverse=True),
                'int_cover_hex': None if sol is None else [hex(x) for x in sol],
                'time': round(time.time() - t0, 1)})
    return out
