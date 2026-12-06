#!/usr/bin/env python3
"""Sweep Alice 5-subsets of a library's orthonormal bases.  For each Alice
choice compute the exact minimum number of projective Bob settings
(continuous orientations included, see evaluator.py) on the maximally
entangled state.  Parallel over processes.

Libraries:
  e57  : entries in {0} u 6th roots of unity
  u12  : entries in {0} u 12th roots of unity
  gauss: entries in {0, +-1, +-i}
  real2: real entries in {0, +-1, +-2}
  any JSON file with {"rays": [[[re,im],...],...]} (bases found automatically)
"""
import argparse
import itertools
import json
import os
import sys
import time
from collections import Counter
from multiprocessing import Pool

import numpy as np

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from evaluator import Config, same_ray, is_orth, normalize
from cover import maximal_masks, popcount, milp_min_cover, lp_cover_bound


def library(name):
    if name == 'e57':
        vals = [0] + [np.exp(2j * np.pi * k / 6) for k in range(6)]
    elif name == 'u12':
        vals = [0] + [np.exp(2j * np.pi * k / 12) for k in range(12)]
    elif name == 'gauss':
        vals = [0, 1, -1, 1j, -1j]
    elif name == 'gauss2':
        vals = [0, 1, -1, 1j, -1j, 1 + 1j, 1 - 1j, -1 + 1j, -1 - 1j]
    elif name == 'real2':
        vals = [0, 1, -1, 2, -2]
    elif name == 'u8':
        vals = [0] + [np.exp(2j * np.pi * k / 8) for k in range(8)]
    else:
        data = json.load(open(name))
        return [normalize([complex(*c) for c in r]) for r in data['rays']]
    rays = []
    for v in itertools.product(vals, repeat=3):
        v = np.array(v, dtype=complex)
        if np.linalg.norm(v) < 1e-9:
            continue
        v = normalize(v)
        if not any(same_ray(v, r) for r in rays):
            rays.append(v)
    return rays


def bases_of(rays):
    n = len(rays)
    G = np.abs(np.array(rays).conj() @ np.array(rays).T) < 1e-9
    out = []
    for i in range(n):
        for j in range(i + 1, n):
            if not G[i, j]:
                continue
            for k in range(j + 1, n):
                if G[i, k] and G[j, k]:
                    out.append((i, j, k))
    return out


RAYS = BASES = None


def init(lib):
    global RAYS, BASES
    RAYS = library(lib)
    BASES = bases_of(RAYS)


def evaluate(idx, free_check=True):
    """Return (idx, k, big, lp).  k is the exact minimum number of projective
    Bob settings if it is <= 9 (None otherwise).  The free family is first
    taken conservatively (all triples; a valid lower bound); if that allows a
    cover with <= 8 settings the free family is recomputed keeping only
    numerically realisable triples, and k is the realisable optimum."""
    alice = [[RAYS[i] for i in BASES[b]] for b in idx]
    C = Config(alice)
    ms = C.candidate_masks(include_free=True)
    allm = list(ms)
    big = max((popcount(m) for m, (k, v) in ms.items() if k != 'v'), default=0)
    if 8 * big < len(C.words):
        return idx, None, big, None
    lp = lp_cover_bound(allm, len(C.words))
    if lp > 9.5:
        return idx, None, big, lp
    k, _ = milp_min_cover(allm, len(C.words))
    if k is not None and k <= 9 and free_check:
        ms = C.candidate_masks(include_free='realizable')
        k, _ = milp_min_cover(list(ms), len(C.words))
        return idx, ('R', k), big, lp
    return idx, k, big, lp


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('lib')
    ap.add_argument('--procs', type=int, default=34)
    ap.add_argument('--out', default=None)
    ap.add_argument('--limit', type=int, default=0)
    args = ap.parse_args()
    init(args.lib)
    print('library', args.lib, 'rays', len(RAYS), 'bases', len(BASES), flush=True)
    combos = itertools.combinations(range(len(BASES)), 5)
    if args.limit:
        combos = itertools.islice(combos, args.limit)
    t = time.time()
    hist = Counter(); lphist = Counter(); good = []
    with Pool(args.procs, initializer=init, initargs=(args.lib,)) as P:
        for n, (idx, k, big, lp) in enumerate(P.imap_unordered(evaluate, combos, chunksize=64)):
            hist[str(k)] += 1
            if lp is not None:
                lphist[round(lp, 3)] += 1
            if k is not None and (isinstance(k, tuple) or k <= 9):
                good.append((k, idx, lp))
                print('FOUND', k, idx, lp, flush=True)
            if n % 20000 == 0:
                print(n, '%.0fs' % (time.time() - t), dict(hist), flush=True)
    print('done', '%.0fs' % (time.time() - t))
    print('min projective Bob settings histogram (None = LP bound > 9.5 or maxmask too small):', dict(hist))
    print('smallest LP bounds:', sorted(lphist.items())[:15])
    if args.out:
        json.dump({'lib': args.lib, 'rays': len(RAYS), 'bases': len(BASES),
                   'hist': {str(k): v for k, v in hist.items()},
                   'lp_hist': sorted(lphist.items()), 'good': good}, open(args.out, 'w'), indent=1)


if __name__ == '__main__':
    main()
