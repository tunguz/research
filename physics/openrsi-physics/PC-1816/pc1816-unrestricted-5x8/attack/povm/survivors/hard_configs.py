#!/usr/bin/env python3
"""Fallback lower bounds for configurations where full column generation
did not produce a bound (pricing too large):
 (1) unexcludable words: a word w with G = I outside the cone of its own
     eligible generators cannot be excluded by ANY Bob POVM -> no perfect game
     at G = I with this Alice configuration, for any number of Bob settings;
 (2) otherwise column generation restricted to a subset U of words (the
     fractional POVM cover of U is a lower bound for the full instance,
     since every cover of all words covers U); several random subsets.
Input JSON list of [lib, idx]; output JSONL."""
import argparse
import json
import os
import random
import time
import warnings
from multiprocessing import Pool

import numpy as np
warnings.filterwarnings('ignore')


def sub_cg(C, cone, U, nb, node_limit, max_iter, tl, stop_lb=None):
    from common import maximal_masks, popcount, PC
    from cgx import max_weight_feasible_partial, closure_of
    Umask = 0
    for w in U:
        Umask |= 1 << w
    # relabel: work on full word indices but restrict masks to U
    cols = maximal_masks([m & Umask for m in C.candidate_masks(include_free=False)] + [1 << w for w in U])
    # LP over rows U only: map bits
    pos = {w: i for i, w in enumerate(U)}

    def compress(m):
        out = 0
        x = m & Umask
        while x:
            low = x & -x
            out |= 1 << pos[low.bit_length() - 1]
            x ^= low
        return out
    best_lb = 0.0
    t0 = time.time()
    tstar = None
    for it in range(max_iter):
        cc = [compress(c) for c in cols]
        tstar, muU = PC.lp_dual(cc, len(U))
        mu = np.zeros(nb)
        for w, i in pos.items():
            mu[w] = muU[i]
        found, wbest, nodes, complete = max_weight_feasible_partial(C, mu, cone, 1.0, node_limit)
        if complete:
            best_lb = max(best_lb, tstar / max(1.0, wbest))
        if stop_lb is not None and best_lb > stop_lb + 1e-6:
            break
        if found is None:
            break
        T, E = found
        cols = maximal_masks(cols + [closure_of(E, cone, nb) & Umask])
        if time.time() - t0 > tl:
            break
    return best_lb, tstar


def job(arg):
    import warnings
    warnings.filterwarnings('ignore')
    lib, idx, nsub, usize, thr = arg
    from common import alice_from, Config, PC
    t = time.time()
    rec = {'lib': lib, 'idx': list(idx)}
    try:
        C = Config(alice_from(lib, idx))
        nb = len(C.words)
        cone = PC.Cone(C, None)
        elig = [0] * nb
        for g, m in enumerate(cone.masks):
            x = m
            while x:
                low = x & -x
                elig[low.bit_length() - 1] |= 1 << g
                x ^= low
        bad = [w for w in range(nb) if elig[w] == 0 or not cone.feasible(elig[w])]
        rec['unexcludable_words'] = len(bad)
        rec['unexcludable_examples'] = [list(C.words[w]) for w in bad[:5]]
        rec['single_word_sdps'] = len(cone.cache)
        if not bad:
            rng = random.Random(12345)
            lbs = []
            for s in range(nsub):
                U = sorted(rng.sample(range(nb), usize))
                lb, lp = sub_cg(C, cone, U, nb, node_limit=300_000, max_iter=200, tl=300)
                lbs.append((round(lb, 4), round(lp, 4) if lp is not None else None))
                if lb > thr + 1e-6:
                    break
            rec['subset_cg'] = {'usize': usize, 'results': lbs, 'best_lb': max(l for l, _ in lbs)}
        rec['err'] = None
    except Exception:
        import traceback
        rec['err'] = traceback.format_exc()[-600:]
    rec['time'] = time.time() - t
    return rec


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('infile')
    ap.add_argument('--out', required=True)
    ap.add_argument('--nsub', type=int, default=4)
    ap.add_argument('--usize', type=int, default=150)
    ap.add_argument('--thr', type=float, default=7.0)
    ap.add_argument('--procs', type=int, default=2)
    args = ap.parse_args()
    jobs = [(l, tuple(i), args.nsub, args.usize, args.thr) for l, i in json.load(open(args.infile))]
    t = time.time()
    with open(args.out, 'a') as f, Pool(args.procs) as P:
        for n, r in enumerate(P.imap_unordered(job, jobs)):
            f.write(json.dumps(r) + '\n'); f.flush()
            print(n, '%.0fs' % (time.time() - t), r['idx'], r.get('unexcludable_words'), r.get('subset_cg'), r.get('err'), flush=True)


if __name__ == '__main__':
    main()
