#!/usr/bin/env python3
"""Reproduce (independently) the phenomenon behind claim C8: column
generation whose restricted LP is seeded with the conservative projective
masks (including unrealizable free triples) yields Farley bounds
sum(mu)/max(1,W) that are capped by the restricted LP value (<= the
conservative LP), far below the true fractional POVM cover.
W is the exact max over TRUE POVM-excludable word sets (my pricing)."""
import json
import sys
import time

import numpy as np

from indep_cover import library, bases, Model, maximal, lp, price
from indep_conservative_lp import masks_conservative

if __name__ == '__main__':
    lib = sys.argv[1]
    idx = [int(t) for t in sys.argv[2].split(',')]
    out = sys.argv[3]
    max_iter = int(sys.argv[4]) if len(sys.argv) > 4 else 60
    rays = library(lib)
    B = bases(rays)
    alice = [[rays[i] for i in B[b]] for b in idx]
    M = Model(alice, solver='SCS')
    fixed, free = masks_conservative(M, alice)
    cols = maximal(list(fixed) + list(free) + [1 << w for w in range(M.nw)])
    hist = []
    best = 0.0
    t0 = time.time()
    status = 'iter-cap'
    for it in range(max_iter):
        v, mu, x = lp(cols, M.nw)
        W, found, nodes, complete = price(M, mu)
        lb = v / max(1.0, W)
        best = max(best, lb)
        hist.append([it, v, W, lb, best])
        print('iter %d restrictedLP %.6f W %.6f Farley %.6f best %.6f socp %d %.0fs' % (
            it, v, W, lb, best, M.nsocp, time.time() - t0), flush=True)
        if W <= 1 + 1e-7:
            status = 'restricted-converged'
            break
        cols = maximal(cols + [M.closure(E) for _, E in found])
    json.dump({'lib': lib, 'idx': idx, 'status': status, 'best_farley': best, 'hist': hist,
               'note': 'restricted LP contains unrealizable conservative masks, so it is not an upper bound; '
                       'Farley bound <= restricted LP value <= conservative LP'}, open(out, 'w'))
    print('RESULT', lib, idx, 'best Farley %.6f' % best, status, flush=True)
