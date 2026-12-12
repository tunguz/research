#!/usr/bin/env python3
"""Column generation for the fractional cover over all Bob POVMs (G = I)
with closed-set pricing (closed_bb.max_closed): every pricing round that
completes gives the Farley bound sum(mu)/max(1, W).  All improving columns
met during a pricing round are added.  For configurations where the
word-level pricing of povm_check blows up (large POVM columns).
Usage: cg_closed.py lib idx(comma) out.json [total_time_s] [pricing_time_s]"""
import json
import sys
import time
import warnings

import numpy as np

warnings.filterwarnings('ignore')
from common import *   # noqa
import closed_bb as CB


def run(lib, idx, total_tl=1500, price_tl=300, verbose=True, greedy_tl=400):
    C = Config(alice_from(lib, idx))
    cone = PC.Cone(C, None)
    nb = len(C.words)
    cols = maximal_masks(list(C.candidate_masks(include_free=False)) + [1 << i for i in range(nb)])
    t0 = time.time()
    # greedy column pool: from every word, grow a POVM-excludable closed set
    # greedily (largest closure first among feasible extensions)
    elig = [0] * nb
    for g, m in enumerate(cone.masks):
        for w in bits(m):
            elig[w] |= 1 << g

    def T_of(E):
        clo = (1 << nb) - 1
        for g in bits(E):
            clo &= cone.masks[g]
        return clo
    pool = []
    for root in range(nb):
        if time.time() - t0 > greedy_tl:
            break
        E = elig[root]
        if not cone.feasible(E):
            continue
        while True:
            T = T_of(E)
            cand = {}
            for w in range(nb):
                if (T >> w) & 1:
                    continue
                E2 = E & elig[w]
                if E2 and E2 not in cand:
                    cand[E2] = popcount(T_of(E2))
            nxt = None
            for E2, sz in sorted(cand.items(), key=lambda kv: -kv[1]):
                if cone.feasible(E2):
                    nxt = E2
                    break
            if nxt is None:
                break
            E = nxt
        pool.append(T_of(E))
    cols = maximal_masks(cols + pool)
    if verbose:
        print('greedy pool: %d columns, max size %d, %.0fs' % (len(pool), max(popcount(c) for c in pool) if pool else 0, time.time() - t0), flush=True)
    best_lb = 0.0
    hist = []
    status = 'time-limit'
    tstar = None
    while time.time() - t0 < total_tl:
        tstar, mu = PC.lp_dual(cols, nb)
        found_cols = []
        # wrap max_closed to collect incumbents
        W, bt, nodes, complete = CB.max_closed(C, cone, mu, time_limit=min(price_tl, total_tl - (time.time() - t0)),
                                               verbose=False)
        if complete:
            best_lb = max(best_lb, tstar / max(1.0, W))
        hist.append((len(hist), round(tstar, 6), round(W, 6), complete, nodes))
        if verbose:
            print('iter %d LP %.4f maxW %.4f complete %s nodes %d LB %.4f SDPs %d %.0fs'
                  % (len(hist) - 1, tstar, W, complete, nodes, best_lb, len(cone.cache), time.time() - t0), flush=True)
        if complete and W <= 1 + 1e-9:
            status = 'converged'
            best_lb = max(best_lb, tstar)
            break
        if bt is None or W <= 1 + 1e-9:
            status = 'no-improving-column-found (incomplete pricing)'
            break
        pool = [T for T in CB.ALLCOLS if sum(mu[w] for w in bits(T)) > 1 + 1e-9]
        CB.ALLCOLS.clear()
        cols = maximal_masks(cols + [bt[1]] + list(CB.INCUMBENTS) + pool)
    return {'lib': lib, 'idx': idx, 'lb': best_lb, 'lp_restricted': tstar, 'status': status,
            'iters': len(hist), 'hist': hist[-8:], 'time': time.time() - t0, 'sdps': len(cone.cache)}


if __name__ == '__main__':
    lib = sys.argv[1]
    idx = [int(t) for t in sys.argv[2].split(',')]
    out = sys.argv[3]
    total = float(sys.argv[4]) if len(sys.argv) > 4 else 1500
    ptl = float(sys.argv[5]) if len(sys.argv) > 5 else 300
    r = run(lib, idx, total, ptl)
    json.dump(r, open(out, 'w'), indent=1)
    print('RESULT', r['lib'], r['idx'], 'LB %.4f' % r['lb'], 'LP_restricted %.4f' % r['lp_restricted'], r['status'], '%.0fs' % r['time'])
