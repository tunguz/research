#!/usr/bin/env python3
"""C7 audit, part 2: reproduce archived e57_seven bounds and capture the
Farley certificate (mu, W) of the iteration giving the bound; record every
Clarabel feasibility decision (cone.cache) so that it can be re-checked by an
independent oracle (re_oracle.py).  Mirrors e57_seven.job / hard_configs.sub_cg
exactly (same rng seed 7, same subset sizes, same limits)."""
import json, os, sys, time, random, pickle, warnings
warnings.filterwarnings('ignore')
SURV = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/attack/povm/survivors'
sys.path.insert(0, SURV)
import numpy as np
from common import Config, alice_from, PC, maximal_masks   # noqa
from cgx import max_weight_feasible_partial, closure_of

def sub_cg_cert(C, cone, U, nb, node_limit, max_iter, tl, stop_lb=None):
    Umask = 0
    for w in U:
        Umask |= 1 << w
    cols = maximal_masks([m & Umask for m in C.candidate_masks(include_free=False)] + [1 << w for w in U])
    pos = {w: i for i, w in enumerate(U)}
    def compress(m):
        out = 0; x = m & Umask
        while x:
            low = x & -x; out |= 1 << pos[low.bit_length() - 1]; x ^= low
        return out
    best_lb = 0.0; best_cert = None; t0 = time.time(); tstar = None
    for it in range(max_iter):
        cc = [compress(c) for c in cols]
        tstar, muU = PC.lp_dual(cc, len(U))
        mu = np.zeros(nb)
        for w, i in pos.items():
            mu[w] = muU[i]
        found, wbest, nodes, complete = max_weight_feasible_partial(C, mu, cone, 1.0, node_limit)
        if complete:
            lb = tstar / max(1.0, wbest)
            if lb > best_lb:
                best_lb = lb
                best_cert = {'mu': mu.copy(), 'tstar': tstar, 'W': wbest, 'it': it, 'nodes': nodes,
                             'bestT': (found[0] if found else None)}
        if stop_lb is not None and best_lb > stop_lb + 1e-6:
            break
        if found is None:
            break
        T, E = found
        cols = maximal_masks(cols + [closure_of(E, cone, nb) & Umask])
        if time.time() - t0 > tl:
            break
    return best_lb, tstar, best_cert

def run(idx, usizes=(250, 400, 700), thr=6.0):
    t = time.time()
    C = Config(alice_from('e57', idx))
    nb = len(C.words)
    cone = PC.Cone(C, None)
    rng = random.Random(7)
    tries = []; best = 0.0; cert = None
    for us in usizes:
        U = sorted(rng.sample(range(nb), us))
        lb, lp, c = sub_cg_cert(C, cone, U, nb, node_limit=200_000, max_iter=150, tl=240, stop_lb=thr)
        tries.append((us, round(lb, 4)))
        if lb > best:
            best = lb; cert = c; cert['U'] = U
        if best > thr + 1e-6:
            break
    return {'idx': list(idx), 'lb': best, 'subset_tries': tries, 'time': time.time() - t,
            'cert': cert, 'cache': dict(cone.cache), 'nmasks': len(cone.masks), 'nlines': cone.nl}

if __name__ == '__main__':
    idxs = json.loads(sys.argv[1])
    out = sys.argv[2]
    res = []
    for idx in idxs:
        r = run(tuple(idx))
        print(r['idx'], 'lb', r['lb'], r['subset_tries'], '%.0fs' % r['time'],
              'SDP decisions', len(r['cache']), 'feasible', sum(r['cache'].values()),
              'sum(mu)-tstar', float(r['cert']['mu'].sum() - r['cert']['tstar']), 'W', r['cert']['W'], flush=True)
        res.append(r)
        pickle.dump(res, open(out, 'wb'))
