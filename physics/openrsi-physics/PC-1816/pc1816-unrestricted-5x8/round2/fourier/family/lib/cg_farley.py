#!/usr/bin/env python3
"""Column generation over all Bob POVMs with BEST-FIRST pricing and Farley
lower bounds, for configurations where exact pricing does not finish.

At every iteration, with restricted-master duals mu (sum mu = LP value) and
an upper bound U >= max_T mu(T) over all POVM-feasible word sets T
(best-first branch and bound stopped after a node budget: U = max(incumbent,
largest open bound)), mu / max(1, U) is dual feasible for the full LP, so
    full fractional cover  >=  sum(mu) / max(1, U)      (Farley bound).
The best such value over iterations is a valid lower bound on the number of
Bob POVM settings at the given G.  Numerical (Clarabel SDP, HiGHS LP).
Usage: cg_farley.py CFGFILE NAME [node_budget] [max_iter] [minutes]
"""
import heapq
import json
import os
import sys
import time
import warnings

import numpy as np

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import fam_common as FC  # noqa: E402
import run_eval as RE  # noqa: E402

warnings.filterwarnings('ignore')


def price_best_first(C, mu, cone, node_budget):
    words = [int(i) for i in np.argsort(-mu) if mu[i] > 1e-9]
    elig = {}
    for w in words:
        e = 0
        for g, m in enumerate(cone.masks):
            if (m >> w) & 1:
                e |= 1 << g
        elig[w] = e
    allE = (1 << len(cone.masks)) - 1
    best, bestT = 0.0, None
    heap = [(-float(sum(mu[w] for w in words)), 0.0, 0, (), allE)]
    nodes = 0
    cnt = 0
    while heap:
        negb, wT, pos, T, E = heapq.heappop(heap)
        b = -negb
        if b <= best + 1e-12:
            return best, bestT, best, nodes, True
        nodes += 1
        if nodes > node_budget:
            return best, bestT, max(best, b), nodes, False
        for q in range(pos, len(words)):
            w = words[q]
            E2 = E & elig[w]
            if E2 == 0 or not cone.feasible(E2):
                continue
            wT2 = wT + mu[w]
            T2 = T + (w,)
            if wT2 > best:
                best, bestT = wT2, (T2, E2)
            rest = 0.0
            for w2 in words[q + 1:]:
                if E2 & elig[w2]:
                    rest += mu[w2]
            b2 = wT2 + rest
            if b2 > best + 1e-12:
                cnt += 1
                heapq.heappush(heap, (-b2, wT2, q + 1, T2, E2))
    return best, bestT, best, nodes, True


def run(al, G=None, node_budget=20000, max_iter=100, minutes=30, log=None):
    import povm_check as PC
    C = FC.Config(al)
    nb = len(C.words)
    cone = PC.Cone(C, G)
    ms = C.candidate_masks(include_free=False) if G is None else {}
    cols = FC.maximal_masks(list(ms) + [1 << i for i in range(nb)])
    best_lb = 0.0
    t0 = time.time()
    hist = []
    for it in range(max_iter):
        val, mu = PC.lp_dual(cols, nb)
        best, bestT, U, nodes, exact = price_best_first(C, mu, cone, node_budget)
        lb = float(mu.sum() / max(1.0, U))
        best_lb = max(best_lb, lb)
        rec = {'iter': it, 'restricted_lp': float(val), 'price_best': float(best), 'price_upper': float(U),
               'exact_pricing': exact, 'farley_lb': lb, 'best_lb': best_lb, 'nodes': nodes,
               'sdps': len(cone.cache), 'time': round(time.time() - t0, 1)}
        hist.append(rec)
        if log:
            print(json.dumps(rec), file=log, flush=True)
        if exact and best <= 1 + 1e-7:
            return {'lp': float(val), 'complete': True, 'best_lb': max(best_lb, float(val)), 'hist': hist, 'ncols': len(cols),
                    'int_cols': cols}
        if bestT is not None and best > 1 + 1e-7:
            cols = FC.maximal_masks(cols + [RE.closure_of(cone, nb, bestT[1])])
        if time.time() - t0 > minutes * 60:
            break
    return {'lp_restricted': float(val), 'complete': False, 'best_lb': best_lb, 'hist': hist, 'ncols': len(cols),
            'int_cols': cols}


def main():
    cfgfile, nm = sys.argv[1], sys.argv[2]
    budget = int(sys.argv[3]) if len(sys.argv) > 3 else 20000
    max_iter = int(sys.argv[4]) if len(sys.argv) > 4 else 100
    minutes = float(sys.argv[5]) if len(sys.argv) > 5 else 30
    cfgs = {c['name']: c for c in json.load(open(cfgfile))}
    al = FC.distinct_bases(RE.to_alice(cfgs[nm]['alice']))
    tag = nm.replace(':', '_').replace('|', '-')
    logp = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'logs', 'farley_%s.log' % tag)
    with open(logp, 'w') as log:
        res = run(al, None, budget, max_iter, minutes, log)
    cols = res.pop('int_cols', None)
    if cols is not None:
        k, sol = FC.milp_min_cover(cols, len(FC.Config(al).words), time_limit=60)
        res['int_upper_from_restricted_cols'] = k
    res['name'] = nm
    res['m'] = len(al)
    res['target'] = RE.target_for(len(al))
    outp = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'data', 'farley_%s.json' % tag)
    json.dump(res, open(outp, 'w'), indent=1)
    print(nm, 'best Farley LB %.3f' % res['best_lb'], 'complete', res['complete'], 'int upper', res.get('int_upper_from_restricted_cols'))


if __name__ == '__main__':
    main()
