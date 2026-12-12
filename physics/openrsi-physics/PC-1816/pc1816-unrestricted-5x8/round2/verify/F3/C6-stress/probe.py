#!/usr/bin/env python3
"""Probe of UNTESTED states (skeptic C6-stress): random points of W between F3's tested
rays, for the m = 7 orbits whose tested bounds came closest to T(7) = 6.
Points: G = I/3 + s * sum_k lam_k (E_k' - I/3), E_k' = 0.98 E_k + 0.02 I/3 for 2-3 random
extreme points E_k of W (data/wclass.json, Gell-Mann support maximisers), lam Dirichlet,
s in (0, 1]; by convexity of W these lie in W (up to the SOCP accuracy of E_k).
Bound at each point: greedy word set, every pair CERTIFIED incompatible by the LP +
shifted-certificate test of pairverify.py (time-capped).  A bound <= 6 would mark an
unresolved state (not a game); a bound > 6 excludes 7x6 there (numerical)."""
import itertools
import json
import os
import sys
import time

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import pairverify as PV  # noqa: E402

ORBITS = ['mubF6_s6:000|001|002|004|010|011', 'mubF6_s6:000|001|002|004|010|013',
          'mubF6_s6:000|001|002|010|011|015', 'mubF6_s6:000|001|002|003|004|011']


def greedy(name, G, tmax, seed):
    al = PV.build_from_name(name)
    words = list(itertools.product(*[range(3) for _ in al]))
    G = 3 * G / np.trace(G).real
    rng = np.random.default_rng(seed)
    cache = {}

    def inc(i, j):
        k = (min(i, j), max(i, j))
        if k not in cache:
            rw = [al[x][o] for x, o in enumerate(words[i])]
            rs = [al[x][o] for x, o in enumerate(words[j])]
            lines, planes = PV.pair_cone(rw, rs)
            cache[k] = PV.separate(G, lines, planes)[0] == 'certified'
        return cache[k]
    best, t0, tries = [], time.time(), 0
    while time.time() - t0 < tmax:
        tries += 1
        S = []
        for w in rng.permutation(len(words)):
            w = int(w)
            if all(inc(w, s) for s in S):
                S.append(w)
        if len(S) > len(best):
            best = S
    return best, tries, len(cache)


def job(a):
    name, label, G, tmax, seed = a
    G = np.array([[complex(*z) for z in row] for row in G])
    S, tries, npairs = greedy(name, G, tmax, seed)
    ev = np.sort(np.linalg.eigvalsh(G))[::-1]
    return {'name': name, 'point': label, 'eig': [float(x) for x in ev], 'bound': len(S), 'set': S, 'tries': tries,
            'pair_tests': npairs, 'G': [[[float(z.real), float(z.imag)] for z in row] for row in G]}


if __name__ == '__main__':
    import multiprocessing as mp
    for k in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS'):
        os.environ[k] = '1'
    npts = int(sys.argv[1]) if len(sys.argv) > 1 else 6
    tmax = float(sys.argv[2]) if len(sys.argv) > 2 else 25
    wc = json.load(open(os.path.join(PV.F3, 'data', 'wclass.json')))
    rng = np.random.default_rng(2026)
    I3 = np.eye(3) / 3
    jobs = []
    for nm in ORBITS:
        eps = [np.array([[complex(*z) for z in row] for row in p['G']]) for p in wc[nm]['extreme_points']]
        eps = [E / np.trace(E).real for E in eps]
        for q in range(npts):
            k = int(rng.integers(2, 4))
            pick = rng.choice(len(eps), size=k, replace=False)
            lam = rng.dirichlet(np.ones(k))
            s = [0.15, 0.4, 0.8][q % 3]
            D = sum(l * (0.98 * eps[i] + 0.02 * I3 - I3) for l, i in zip(lam, pick))
            G = I3 + s * D
            G = (G + G.conj().T) / 2
            label = 'rand%d_s%.2f_%s' % (q, s, '-'.join(str(int(i)) for i in pick))
            jobs.append((nm, label, [[[float(z.real), float(z.imag)] for z in row] for row in G], tmax, q))
    outfn = os.path.join(HERE, 'probe_points.jsonl')
    with mp.get_context('spawn').Pool(2) as pool, open(outfn, 'a') as fo:
        for o in pool.imap_unordered(job, jobs):
            fo.write(json.dumps(o) + '\n')
            fo.flush()
            print('%-36s %-24s eig %s bound %d (T 6) tries %d' % (o['name'], o['point'], [round(x, 4) for x in o['eig']], o['bound'], o['tries']), flush=True)
