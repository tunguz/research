#!/usr/bin/env python3
"""Search for a small integer POVM cover for one configuration at G = I:
generate many maximal POVM-feasible word sets by exact best-first pricing
with random weights (cg_farley.price_best_first), then solve min set cover
(HiGHS MILP).  Also reports the LP over the generated pool.
Usage: m7_cover.py CFGFILE NAME n_columns seed [minutes]"""
import json
import os
import sys
import time
import warnings

import numpy as np

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import fam_common as FC  # noqa: E402
import run_eval as RE  # noqa: E402
import cg_farley as CF  # noqa: E402

warnings.filterwarnings('ignore')


def main():
    import povm_check as PC
    cfgfile, nm, ncols, seed = sys.argv[1], sys.argv[2], int(sys.argv[3]), int(sys.argv[4])
    minutes = float(sys.argv[5]) if len(sys.argv) > 5 else 10
    cfgs = {c['name']: c for c in json.load(open(cfgfile))}
    al = FC.distinct_bases(RE.to_alice(cfgs[nm]['alice']))
    C = FC.Config(al)
    nb = len(C.words)
    cone = PC.Cone(C, None)
    rng = np.random.default_rng(seed)
    pool = list(C.candidate_masks(include_free=False))
    t0 = time.time()
    tag = nm.replace(':', '_').replace('|', '-')
    outp = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'data', 'cover_%s_s%d.json' % (tag, seed))
    best_k = None
    for it in range(ncols):
        # random weights on a random subset of words, emphasising rarely covered words
        cnt = np.zeros(nb)
        for c in pool:
            x = c
            while x:
                low = x & -x
                cnt[low.bit_length() - 1] += 1
                x ^= low
        mu = rng.exponential(size=nb) / (1 + cnt) ** rng.uniform(0, 2)
        mask = rng.random(nb) < rng.uniform(0.05, 1.0)
        mu = mu * mask
        if mu.sum() <= 0:
            continue
        best, bestT, U, nodes, exact = CF.price_best_first(C, mu, cone, 3000)
        if bestT is None:
            continue
        pool.append(RE.closure_of(cone, nb, bestT[1]))
        if (it + 1) % 50 == 0 or it == ncols - 1 or time.time() - t0 > minutes * 60:
            pool = FC.maximal_masks(pool)
            lp = FC.lp_cover_bound(pool, nb)
            k, sol = FC.milp_min_cover(pool, nb, time_limit=60)
            best_k = k if best_k is None or (k is not None and k < best_k) else best_k
            sizes = None if sol is None else sorted((FC.popcount(x) for x in sol), reverse=True)
            print('it', it + 1, 'pool', len(pool), 'pool LP %.4f' % lp, 'cover', k, sizes, '%.0fs' % (time.time() - t0), flush=True)
            json.dump({'name': nm, 'pool_size': len(pool), 'pool_lp': lp, 'min_cover': k, 'sizes': sizes,
                       'cover_masks': [str(x) for x in (sol or [])], 'time': time.time() - t0}, open(outp, 'w'))
            if time.time() - t0 > minutes * 60:
                break


if __name__ == '__main__':
    main()
