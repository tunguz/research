"""Column generation for the fractional cover over all Bob POVMs, with a
pluggable feasibility oracle (fixed G, or a region of states), best-first
branch-and-bound pricing and Farley bounds (valid at every iteration).

feas.feasible(E) -> bool : is C(E) feasible (at G / somewhere in the region)?
The LP master is over word masks (Python ints).  Numerical (HiGHS, Clarabel).
"""
import heapq
import json
import time

import numpy as np
import scipy.sparse as sp
from scipy.optimize import linprog

from geom import popcount, perm_mask


def maximal_masks(masks):
    ms = sorted(set(m for m in masks if m), key=popcount, reverse=True)
    out = []
    for m in ms:
        if not any((m | o) == o for o in out):
            out.append(m)
    return out


def mask_bits(m):
    out = []
    x = m
    while x:
        low = x & -x
        out.append(low.bit_length() - 1)
        x ^= low
    return out


def lp_dual(cols, nw):
    rows, cs = [], []
    for j, m in enumerate(cols):
        b = mask_bits(m)
        rows += b
        cs += [j] * len(b)
    A = sp.csr_matrix((np.ones(len(rows)), (rows, cs)), shape=(nw, len(cols)))
    res = linprog(np.ones(len(cols)), A_ub=-A, b_ub=-np.ones(nw), bounds=(0, None), method='highs')
    assert res.status == 0, res.message
    mu = np.maximum(-res.ineqlin.marginals, 0)
    return float(res.fun), mu, res.x


def price_best_first(geo, mu, feas, node_budget, words_subset=None, eps=1e-9):
    """max mu(T) over feasible word sets T.  Returns (best, bestE, U, nodes, exact)
    with U >= max_T mu(T) valid even when stopped early."""
    words = [int(i) for i in np.argsort(-mu) if mu[i] > eps]
    if words_subset is not None:
        ws = set(words_subset)
        words = [w for w in words if w in ws]
    elig = {w: geo.elig[w] for w in words}
    allE = geo.ALLG
    best, bestE = 0.0, None
    heap = [(-float(sum(mu[w] for w in words)), 0.0, 0, allE)]
    nodes = 0
    while heap:
        negb, wT, pos, E = heapq.heappop(heap)
        b = -negb
        if b <= best + 1e-12:
            return best, bestE, best, nodes, True
        nodes += 1
        if nodes > node_budget:
            return best, bestE, max(best, b), nodes, False
        for q in range(pos, len(words)):
            w = words[q]
            E2 = E & elig[w]
            if E2 == 0 or not feas.feasible(E2):
                continue
            wT2 = wT + mu[w]
            if wT2 > best:
                best, bestE = wT2, E2
            rest = 0.0
            for w2 in words[q + 1:]:
                if E2 & elig[w2]:
                    rest += mu[w2]
            b2 = wT2 + rest
            if b2 > best + 1e-12:
                heapq.heappush(heap, (-b2, wT2, q + 1, E2))
    return best, bestE, best, nodes, True


def colgen(geo, feas, init_cols, syms=None, node_budget=20000, max_iter=1000, minutes=30,
           log=None, target=None, verbose=True):
    nw = geo.nw
    cols = maximal_masks(list(init_cols) + [1 << i for i in range(nw)])
    if syms:
        cols = maximal_masks([perm_mask(c, s['word_perm']) for c in cols for s in syms])
    t0 = time.time()
    best_lb = 0.0
    hist = []
    res = None
    mu = None
    best_mu, best_cap = None, None
    for it in range(max_iter):
        val, mu, x = lp_dual(cols, nw)
        best, bestE, U, nodes, exact = price_best_first(geo, mu, feas, node_budget)
        lb = float(mu.sum() / max(1.0, U))
        if lb > best_lb:
            best_mu, best_cap = mu.copy(), float(max(1.0, U))
        best_lb = max(best_lb, lb)
        rec = {'iter': it, 'restricted_lp': val, 'price_best': float(best), 'price_upper': float(U),
               'exact': exact, 'farley_lb': lb, 'best_lb': best_lb, 'ncols': len(cols),
               'nodes': nodes, 'oracle_calls': len(feas.cache), 'time': round(time.time() - t0, 1)}
        hist.append(rec)
        if log:
            print(json.dumps(rec), file=log, flush=True)
        if verbose:
            print(json.dumps(rec), flush=True)
        if exact and best <= 1 + 1e-7:
            res = {'lp': val, 'complete': True, 'best_lb': max(best_lb, val)}
            break
        if target is not None and best_lb > target + 1e-9:
            res = {'lp_restricted': val, 'complete': False, 'best_lb': best_lb, 'stopped': 'target reached'}
            break
        if bestE is not None and best > 1 + 1e-7:
            c = geo.closure(bestE)
            new = [c] if not syms else [perm_mask(c, s['word_perm']) for s in syms]
            cols = maximal_masks(cols + new)
        if time.time() - t0 > minutes * 60:
            res = {'lp_restricted': val, 'complete': False, 'best_lb': best_lb, 'stopped': 'time'}
            break
    if res is None:
        res = {'lp_restricted': val, 'complete': False, 'best_lb': best_lb, 'stopped': 'max_iter'}
    res['iters'] = len(hist)
    res['ncols'] = len(cols)
    res['best_cap'] = best_cap
    if res.get('complete'):
        best_mu, res['best_cap'] = mu, 1.0
    return res, cols, (best_mu if best_mu is not None else mu), hist


def price_multi(geo, mu, feas, node_budget, keep=40, eps=1e-9):
    """Best-first pricing that also returns up to `keep` distinct eligible sets
    with mu-weight > 1 found during the search (for multi-column generation)."""
    words = [int(i) for i in np.argsort(-mu) if mu[i] > eps]
    elig = {w: geo.elig[w] for w in words}
    best, bestE = 0.0, None
    good = {}
    heap = [(-float(sum(mu[w] for w in words)), 0.0, 0, geo.ALLG)]
    nodes = 0
    exact = True
    U = None
    while heap:
        negb, wT, pos, E = heapq.heappop(heap)
        b = -negb
        if b <= best + 1e-12:
            U = best
            break
        nodes += 1
        if nodes > node_budget:
            exact = False
            U = max(best, b)
            break
        for q in range(pos, len(words)):
            w = words[q]
            E2 = E & elig[w]
            if E2 == 0 or not feas.feasible(E2):
                continue
            wT2 = wT + mu[w]
            if wT2 > 1 + 1e-7:
                if len(good) < keep or wT2 > min(good.values()):
                    good[E2] = max(good.get(E2, 0), wT2)
                    if len(good) > keep:
                        good.pop(min(good, key=good.get))
            if wT2 > best:
                best, bestE = wT2, E2
            rest = 0.0
            for w2 in words[q + 1:]:
                if E2 & elig[w2]:
                    rest += mu[w2]
            b2 = wT2 + rest
            if b2 > best + 1e-12:
                heapq.heappush(heap, (-b2, wT2, q + 1, E2))
    if U is None:
        U = best
    return best, bestE, U, nodes, exact, list(good)


def colgen_multi(geo, feas, init_cols, syms=None, node_budget=20000, max_iter=1000, minutes=30,
                 log=None, target=None, keep=40, ckpt=None):
    nw = geo.nw
    cols = maximal_masks(list(init_cols) + [1 << i for i in range(nw)])
    if syms:
        cols = maximal_masks([perm_mask(c, s['word_perm']) for c in cols for s in syms])
    t0 = time.time()
    best_lb = 0.0
    hist = []
    res = None
    best_mu, best_cap = None, None
    for it in range(max_iter):
        val, mu, x = lp_dual(cols, nw)
        best, bestE, U, nodes, exact, good = price_multi(geo, mu, feas, node_budget, keep=keep)
        lb = float(mu.sum() / max(1.0, U))
        if lb > best_lb:
            best_mu, best_cap = mu.copy(), float(max(1.0, U))
        best_lb = max(best_lb, lb)
        rec = {'iter': it, 'restricted_lp': val, 'price_best': float(best), 'price_upper': float(U),
               'exact': exact, 'farley_lb': lb, 'best_lb': best_lb, 'ncols': len(cols), 'new': len(good),
               'nodes': nodes, 'oracle_calls': len(feas.cache), 'time': round(time.time() - t0, 1)}
        hist.append(rec)
        if log:
            print(json.dumps(rec), file=log, flush=True)
        if exact and best <= 1 + 1e-7:
            res = {'lp': val, 'complete': True, 'best_lb': max(best_lb, val)}
            best_mu, best_cap = mu, 1.0
            break
        if target is not None and best_lb > target + 1e-9:
            res = {'lp_restricted': val, 'complete': False, 'best_lb': best_lb, 'stopped': 'target reached'}
            break
        new = []
        for E in good:
            c = geo.closure(E)
            new += [c] if not syms else [perm_mask(c, s['word_perm']) for s in syms]
        if new:
            cols = maximal_masks(cols + new)
        if ckpt:
            json.dump({'cols': [hex(c) for c in cols], 'best_lb': best_lb,
                       'mu': {str(i): float(v) for i, v in enumerate(best_mu) if v > 1e-12} if best_mu is not None else {},
                       'best_cap': best_cap}, open(ckpt, 'w'))
        if time.time() - t0 > minutes * 60:
            res = {'lp_restricted': val, 'complete': False, 'best_lb': best_lb, 'stopped': 'time'}
            break
    if res is None:
        res = {'lp_restricted': val, 'complete': False, 'best_lb': best_lb, 'stopped': 'max_iter'}
    res['iters'] = len(hist)
    res['ncols'] = len(cols)
    res['best_cap'] = best_cap
    return res, cols, (best_mu if best_mu is not None else mu), hist


def colgen_smooth(geo, feas, init_cols, syms=None, node_budget=20000, max_iter=1000, minutes=30,
                  log=None, target=None, keep=30, ckpt=None, alpha=0.7):
    """Multi-column generation with Wentges dual smoothing: price
    mu_s = alpha*mu_center + (1-alpha)*mu_LP; Farley bound sum(mu_s)/max(1,U(mu_s))
    is valid for any mu_s >= 0; the centre is the dual with the best bound."""
    nw = geo.nw
    cols = maximal_masks(list(init_cols) + [1 << i for i in range(nw)])
    if syms:
        cols = maximal_masks([perm_mask(c, s['word_perm']) for c in cols for s in syms])
    t0 = time.time()
    best_lb, best_mu, best_cap = 0.0, None, None
    hist = []
    res = None
    center = None
    for it in range(max_iter):
        val, mu, x = lp_dual(cols, nw)
        for mode in ('smooth', 'lp'):
            if mode == 'smooth':
                if center is None:
                    continue
                m = alpha * center + (1 - alpha) * mu
            else:
                m = mu
            best, bestE, U, nodes, exact, good = price_multi(geo, m, feas, node_budget, keep=keep)
            lb = float(m.sum() / max(1.0, U))
            if lb > best_lb:
                best_lb, best_mu, best_cap = lb, m.copy(), float(max(1.0, U))
                center = m.copy()
            rec = {'iter': it, 'mode': mode, 'restricted_lp': val, 'price_best': float(best), 'price_upper': float(U),
                   'exact': exact, 'farley_lb': lb, 'best_lb': best_lb, 'ncols': len(cols), 'new': len(good),
                   'nodes': nodes, 'oracle_calls': len(feas.cache), 'time': round(time.time() - t0, 1)}
            hist.append(rec)
            if log:
                print(json.dumps(rec), file=log, flush=True)
            new = []
            for E in good:
                c = geo.closure(E)
                new += [c] if not syms else [perm_mask(c, s['word_perm']) for s in syms]
            if new:
                cols = maximal_masks(cols + new)
            if exact and best <= 1 + 1e-7:
                break
            if mode == 'smooth' and good:
                break               # smoothed pricing produced columns: re-solve the LP
        if hist and hist[-1]['exact'] and hist[-1]['price_best'] <= 1 + 1e-7:
            res = {'lp': val, 'complete': hist[-1]['mode'] == 'lp', 'best_lb': best_lb}
            break
        if ckpt:
            json.dump({'cols': [hex(c) for c in cols], 'best_lb': best_lb,
                       'mu': {str(i): float(v) for i, v in enumerate(best_mu) if v > 1e-12} if best_mu is not None else {},
                       'best_cap': best_cap}, open(ckpt, 'w'))
        if target is not None and best_lb > target + 1e-9:
            res = {'lp_restricted': val, 'complete': False, 'best_lb': best_lb, 'stopped': 'target reached'}
            break
        if time.time() - t0 > minutes * 60:
            res = {'lp_restricted': val, 'complete': False, 'best_lb': best_lb, 'stopped': 'time'}
            break
    if res is None:
        res = {'lp_restricted': val, 'complete': False, 'best_lb': best_lb, 'stopped': 'max_iter'}
    res['iters'] = it + 1
    res['ncols'] = len(cols)
    res['best_cap'] = best_cap
    return res, cols, (best_mu if best_mu is not None else mu), hist
