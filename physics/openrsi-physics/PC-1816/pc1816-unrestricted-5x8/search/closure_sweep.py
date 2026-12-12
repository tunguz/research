#!/usr/bin/env python3
"""Closure sweep: for every orbit representative of Alice 4-subsets of a
library, generate candidate fifth Alice bases from the closure set
   R = library rays  u  {perp(a,b) : a,b rays of the four bases}
(i.e. every orthonormal basis with at least two rays in R, completed by the
common perpendicular), and evaluate the 5-basis configuration with the exact
projective-Bob evaluator.  This reaches Alice configurations outside the
library whose extra orthogonalities are forced by the first four bases."""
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
import library_sweep as LS
import orbit_sweep as OS
from evaluator import Config, perp, same_ray, is_orth, dedupe
from cover import popcount, milp_min_cover, lp_cover_bound


def fifth_bases(alice4, lib_rays):
    rays4 = [v for B in alice4 for v in B]
    sp = [perp(a, b) for a, b in itertools.combinations(rays4, 2) if not same_ray(a, b)]
    R = dedupe(sp + list(lib_rays))
    n = len(R)
    M = np.abs(np.array(R).conj() @ np.array(R).T) < 1e-9
    out = []
    seen = []
    for i in range(n):
        for j in range(i + 1, n):
            if not M[i, j]:
                continue
            t = perp(R[i], R[j])
            B = [R[i], R[j], t]
            # skip bases equal to one of the four
            if any(all(any(same_ray(u, v) for v in A) for u in B) for A in alice4):
                continue
            key = sorted(tuple(np.round(np.abs(np.outer(u, u.conj())).ravel(), 6)) for u in B)
            if key in seen:
                continue
            seen.append(key)
            out.append(B)
    return out


def evaluate5(alice):
    C = Config(alice)
    ms = C.candidate_masks(include_free=True)
    allm = list(ms)
    big = max((popcount(m) for m, (k, v) in ms.items() if k != 'v'), default=0)
    if 8 * big < len(C.words):
        return None, big, None
    lp = lp_cover_bound(allm, len(C.words))
    if lp > 9.5:
        return None, big, lp
    k, _ = milp_min_cover(allm, len(C.words))
    if k is not None and k <= 9:
        ms = C.candidate_masks(include_free='realizable')
        k, _ = milp_min_cover(list(ms), len(C.words))
        return ('R', k), big, lp
    return k, big, lp


def work(idx4):
    alice4 = [[LS.RAYS[i] for i in LS.BASES[b]] for b in idx4]
    res = []
    for B in fifth_bases(alice4, LS.RAYS):
        k, big, lp = evaluate5(alice4 + [B])
        res.append((k, big, lp, [[(complex(c).real, complex(c).imag) for c in v] for v in B]))
    return idx4, res


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('lib')
    ap.add_argument('--procs', type=int, default=34)
    ap.add_argument('--out', default=None)
    args = ap.parse_args()
    LS.init(args.lib)
    perms = OS.group_perms(LS.RAYS, LS.BASES, OS.ROOTS[args.lib])
    reps = OS.representatives_fast(len(LS.BASES), perms, k=4)
    print('library', args.lib, 'bases', len(LS.BASES), '4-subset orbits', len(reps), flush=True)
    t = time.time()
    hist = Counter(); good = []; nconf = 0
    with Pool(args.procs, initializer=LS.init, initargs=(args.lib,)) as P:
        for n, (idx4, res) in enumerate(P.imap_unordered(work, reps, chunksize=1)):
            for k, big, lp, B in res:
                nconf += 1
                hist[str(k)] += 1
                if k is not None and (isinstance(k, tuple) or k <= 9):
                    good.append((str(k), idx4, lp, B))
                    print('FOUND', k, idx4, lp, flush=True)
            if n % 50 == 0:
                print(n, '/', len(reps), nconf, '%.0fs' % (time.time() - t), dict(hist), flush=True)
    print('done %.0fs configurations %d' % (time.time() - t, nconf))
    print('histogram:', dict(hist))
    if args.out:
        json.dump({'lib': args.lib, 'orbits4': len(reps), 'configs': nconf,
                   'hist': dict(hist), 'good': good}, open(args.out, 'w'), indent=1)


if __name__ == '__main__':
    main()
