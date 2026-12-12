#!/usr/bin/env python3
"""Deeper analysis of one configuration at a fixed G (default I):
  1. column generation (larger node limit)                -> LP lower bound
  2. extra POVM columns from randomised pricing           -> richer pool
  3. integer cover over exact projective masks + columns  -> upper bound
  4. survivor completion: for the best (k - j) projective/POVM settings,
     test whether the surviving words can be excluded by j more POVMs
     (j = 1: one cone test; j = 2: search over maximal feasible subsets).
Numerical (Clarabel SDP, HiGHS MILP).
"""
import argparse
import json
import math
import os
import sys
import time
import warnings

import numpy as np

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import fam_common as FC  # noqa: E402
import run_eval as RE  # noqa: E402

warnings.filterwarnings('ignore')


def max_cover_k(pool, nb, k, time_limit=60, forbid=()):
    """Choose k masks maximising the number of covered words (MILP)."""
    from scipy.optimize import milp, LinearConstraint, Bounds
    from scipy.sparse import lil_matrix
    n = len(pool)
    # variables: x_j (n), y_w (nb) ; max sum y ; y_w <= sum_{j: w in j} x_j ; sum x = k
    A = lil_matrix((nb + 1 + len(forbid), n + nb))
    for j, m in enumerate(pool):
        x = m
        while x:
            low = x & -x
            A[low.bit_length() - 1, j] = -1
            x ^= low
    for w in range(nb):
        A[w, n + w] = 1
    A[nb, :n] = 1
    lb = [-np.inf] * nb + [k]
    ub = [0] * nb + [k]
    for r, sol in enumerate(forbid):
        for j in sol:
            A[nb + 1 + r, j] = 1
        lb.append(-np.inf)
        ub.append(len(sol) - 1)
    c = np.concatenate([np.zeros(n), -np.ones(nb)])
    res = milp(c=c, constraints=LinearConstraint(A.tocsr(), lb, ub), integrality=np.concatenate([np.ones(n), np.zeros(nb)]),
               bounds=Bounds(0, 1), options={'time_limit': time_limit})
    if res.x is None:
        return None, None
    chosen = [j for j in range(n) if res.x[j] > 0.5]
    cov = 0
    for j in chosen:
        cov |= pool[j]
    return chosen, cov


def all_maximal_feasible(C, cone, U_words, node_limit=200000):
    """All maximal feasible subsets of the word list U_words (DFS)."""
    nb = len(C.words)
    elig = {}
    for w in U_words:
        e = 0
        for g, m in enumerate(cone.masks):
            if (m >> w) & 1:
                e |= 1 << g
        elig[w] = e
    allE = (1 << len(cone.masks)) - 1
    found = []
    nodes = [0]

    def rec(pos, T, E):
        nodes[0] += 1
        if nodes[0] > node_limit:
            raise RuntimeError('node limit')
        extended = False
        for q in range(pos, len(U_words)):
            w = U_words[q]
            E2 = E & elig[w]
            if E2 and cone.feasible(E2):
                extended = True
                rec(q + 1, T + [w], E2)
        if not extended:
            # maximal w.r.t. later words; check earlier words too
            for w in U_words:
                if w not in T and (E & elig[w]) and cone.feasible(E & elig[w]):
                    return
            found.append(sum(1 << w for w in T))

    rec(0, [], allE)
    return found


def analyse(al, G=None, node_limit=2_000_000, n_random=60, seed=0, verbose=True):
    import povm_check as PC
    C = FC.Config(al)
    nb = len(C.words)
    m = C.m
    tgt = RE.target_for(m)
    out = {'m': m, 'target': tgt}
    ms = C.candidate_masks(include_free=True)
    nonfree = [mk for mk, (kind, v) in ms.items() if kind != 'v'] if G is None else []
    cone = PC.Cone(C, None if G is None else G)
    t = time.time()
    tstar, done, cols = PC.column_generation(al, G=G, verbose=False, node_limit=node_limit, return_cols=True)
    out['povm_lp'] = tstar
    out['povm_lp_complete'] = done
    out['cg_time'] = time.time() - t
    if verbose:
        print('CG LP %.4f complete %s (%.0fs)' % (tstar, done, time.time() - t), flush=True)
    good = []
    for c in cols:
        if FC.popcount(c) <= 1:
            continue
        E = RE.elig_of_set(cone, c)
        if cone.feasible(E):
            good.append(RE.closure_of(cone, nb, E))
    # randomised pricing for extra columns
    rng = np.random.default_rng(seed)
    t = time.time()
    for it in range(n_random):
        mu = rng.exponential(size=nb)
        if it % 2 == 0:
            # emphasise words covered by few current columns
            cnt = np.zeros(nb)
            for c in good + nonfree:
                x = c
                while x:
                    low = x & -x
                    cnt[low.bit_length() - 1] += 1
                    x ^= low
            mu = mu / (1 + cnt)
        try:
            found, wbest, nodes = PC.max_weight_feasible(C, mu, cone, 0.0, node_limit=200_000)
        except RuntimeError:
            continue
        if found is None:
            continue
        T, E = found
        good.append(RE.closure_of(cone, nb, E))
    good = FC.maximal_masks(good)
    out['n_povm_cols'] = len(good)
    pool = FC.maximal_masks(nonfree + good)
    k_up, sol = FC.milp_min_cover(pool, nb, time_limit=120)
    out['int_upper'] = k_up
    out['int_sizes'] = None if sol is None else sorted((FC.popcount(x) for x in sol), reverse=True)
    if verbose:
        print('pool %d (POVM cols %d), integer cover %s %s (%.0fs)' % (len(pool), len(good), k_up, out['int_sizes'], time.time() - t), flush=True)
    # survivor completion with j = 1, 2 final POVMs after k - j chosen settings
    comp = []
    for j in (1, 2):
        k = tgt - j
        if k < 1:
            continue
        forbid = []
        for trial in range(5):
            chosen, cov = max_cover_k(pool, nb, k, forbid=forbid)
            if chosen is None:
                break
            forbid.append(chosen)
            U = [w for w in range(nb) if not (cov >> w) & 1]
            rec = {'j': j, 'k_first': k, 'survivors': len(U)}
            if len(U) == 0:
                rec['complete'] = True
            elif j == 1:
                E = RE.elig_of_set(cone, sum(1 << w for w in U))
                rec['complete'] = bool(E and cone.feasible(E))
            else:
                try:
                    mf = all_maximal_feasible(C, cone, U)
                    full = sum(1 << w for w in U)
                    rec['n_maximal'] = len(mf)
                    rec['complete'] = any((a | b) == full for a in mf for b in mf)
                except RuntimeError:
                    rec['complete'] = None
            comp.append(rec)
            if verbose:
                print('completion', rec, flush=True)
            if rec.get('complete'):
                break
    out['completion'] = comp
    return out


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('cfgfile')
    ap.add_argument('names', nargs='+')
    ap.add_argument('--node-limit', type=int, default=2_000_000)
    ap.add_argument('--random', type=int, default=60)
    ap.add_argument('--out', default=None)
    args = ap.parse_args()
    cfgs = {c['name']: c for c in json.load(open(args.cfgfile))}
    res = {}
    for nm in args.names:
        al = FC.distinct_bases(RE.to_alice(cfgs[nm]['alice']))
        print('==', nm, 'm', len(al), flush=True)
        res[nm] = analyse(al, node_limit=args.node_limit, n_random=args.random)
        if args.out:
            json.dump(res, open(args.out, 'w'), indent=1, default=str)


if __name__ == '__main__':
    main()
