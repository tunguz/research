#!/usr/bin/env python3
"""Symmetry-reduced version of library_sweep.py.

The libraries are invariant under monomial unitaries with phases from the
library's root group, and under complex conjugation.  These maps preserve
orthogonality and send bases to bases, so the minimum number of Bob settings
is constant on orbits of Alice 5-subsets.  We enumerate orbit representatives
(lexicographically smallest image) and evaluate each once.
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
import library_sweep as LS

ROOTS = {'e57': 6, 'u12': 12, 'gauss': 4, 'gauss2': 4, 'real2': 2, 'u8': 8}


def key(v):
    v = np.asarray(v, dtype=complex)
    k = next(i for i in range(3) if abs(v[i]) > 1e-9)
    v = v * (abs(v[k]) / v[k])
    v = v / np.linalg.norm(v)
    return tuple(np.round(np.concatenate([v.real, v.imag]), 6) + 0.0)


def group_perms(rays, bases, r):
    index = {key(v): i for i, v in enumerate(rays)}
    bidx = {tuple(sorted(b)): j for j, b in enumerate(bases)}
    zeta = np.exp(2j * np.pi / r)
    perms = []
    seen = set()
    for P in itertools.permutations(range(3)):
        for a in range(r):
            for b in range(r):
                for cj in (False, True):
                    D = np.array([1, zeta ** a, zeta ** b])
                    def g(v):
                        w = np.conj(v) if cj else v
                        return D * w[list(P)]
                    try:
                        rp = [index[key(g(v))] for v in rays]
                    except KeyError:
                        continue
                    bp = tuple(bidx[tuple(sorted(rp[i] for i in B))] for B in bases)
                    if bp not in seen:
                        seen.add(bp); perms.append(bp)
    return np.array(perms, dtype=np.int16)


def representatives(nb, perms, k=5):
    reps = []
    for c in itertools.combinations(range(nb), k):
        img = np.sort(perms[:, list(c)], axis=1)
        # c is canonical iff no image is lexicographically smaller
        cc = np.array(c)
        smaller = False
        for row in img:
            for u, v in zip(row, cc):
                if u < v:
                    smaller = True; break
                if u > v:
                    break
            if smaller:
                break
        if not smaller:
            reps.append(c)
    return reps


def representatives_fast(nb, perms, k=5):
    """Vectorised canonical test, chunked over combinations."""
    reps = []
    combos = itertools.combinations(range(nb), k)
    G = perms.shape[0]
    while True:
        chunk = list(itertools.islice(combos, 20000))
        if not chunk:
            break
        C = np.array(chunk, dtype=np.int16)                     # (n,k)
        img = np.sort(perms[:, C], axis=2)                      # (G,n,k)
        # lexicographic comparison img < C
        diff = img.astype(np.int32) - C[None, :, :].astype(np.int32)
        # first nonzero position
        nz = diff != 0
        first = np.argmax(nz, axis=2)                           # (G,n)
        anynz = nz.any(axis=2)
        val = np.take_along_axis(diff, first[..., None], axis=2)[..., 0]
        smaller = (anynz & (val < 0)).any(axis=0)
        reps.extend(tuple(int(t) for t in row) for row in C[~smaller])
    return reps


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('lib')
    ap.add_argument('--procs', type=int, default=34)
    ap.add_argument('--out', default=None)
    args = ap.parse_args()
    LS.init(args.lib)
    rays, bases = LS.RAYS, LS.BASES
    t = time.time()
    perms = group_perms(rays, bases, ROOTS[args.lib])
    print('library', args.lib, 'rays', len(rays), 'bases', len(bases), 'group perms', len(perms), flush=True)
    cache = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'results', 'reps_%s.json' % args.lib)
    if os.path.exists(cache):
        reps = [tuple(r) for r in json.load(open(cache))]
    else:
        reps = representatives_fast(len(bases), perms)
        json.dump(reps, open(cache, 'w'))
    print('orbit representatives', len(reps), '%.0fs' % (time.time() - t), flush=True)
    hist = Counter(); good = []; lphist = Counter(); near = []
    with Pool(args.procs, initializer=LS.init, initargs=(args.lib,)) as P:
        for n, (idx, k, big, lp) in enumerate(P.imap_unordered(LS.evaluate, reps, chunksize=8)):
            hist[str(k)] += 1
            if lp is not None:
                lphist[round(lp, 3)] += 1
                if lp <= 12.5:
                    near.append((idx, lp, str(k)))
            if k is not None and (isinstance(k, tuple) or k <= 9):
                good.append((str(k), idx, lp)); print('FOUND', k, idx, lp, flush=True)
            if n % 2000 == 0:
                print(n, '%.0fs' % (time.time() - t), dict(hist), flush=True)
    print('done %.0fs' % (time.time() - t))
    print('histogram over orbit representatives:', dict(hist))
    print('smallest LP bounds:', sorted(lphist.items())[:15])
    if args.out:
        json.dump({'lib': args.lib, 'rays': len(rays), 'bases': len(bases), 'group': len(perms),
                   'orbits': len(reps), 'hist': {str(k): v for k, v in hist.items()},
                   'lp_hist': sorted(lphist.items()), 'good': good,
                   'near': sorted(near, key=lambda t: t[1])}, open(args.out, 'w'), indent=1)


if __name__ == '__main__':
    main()
