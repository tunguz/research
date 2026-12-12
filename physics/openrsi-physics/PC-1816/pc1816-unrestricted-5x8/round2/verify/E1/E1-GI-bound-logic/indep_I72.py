#!/usr/bin/env python3
"""Independent exact check of cert_I.json (72 test words, claim: every Bob POVM
at G = I excludes at most 5 of them), by a DIFFERENT enumeration than the
track's verifiers: pair graph + clique enumeration.

  1. Pool every matrix certificate of all E1 files (a certificate's validity
     does not depend on the test set: Tr H < 0 and the generator checks are
     recomputed here).
  2. Pairs of test words whose eligible generators are covered by a pool
     certificate are not jointly excludable; an excludable set meets S in a
     clique of the remaining (compatibility) graph.
  3. Enumerate every clique of size 6 of the compatibility graph and require
     its eligible generator set to be covered by a pool certificate.  Then no
     excludable set meets S in >= 6 words (a 6-subset of it would be a 6-clique
     whose eligible set contains the excludable set's eligible set).
Uses the generator construction and exact Z[zeta] arithmetic of indep_check.py.
"""
import itertools
import json
import os
import sys
import time

sys.dont_write_bytecode = True
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import indep_check as IC  # noqa: E402

D = IC.D
OUT = os.path.dirname(os.path.abspath(__file__))


def main():
    t0 = time.time()
    dI = json.load(open(os.path.join(D, 'cert_I.json')))
    rays, lab, gens, _ = IC.build(dI['bases'])
    pool = []
    seen = set()
    for f in ['cert_I.json', 'cert_I41.json', 'cert_I36.json', 'cert_P435.json', 'cert_P42.json']:
        for h in json.load(open(os.path.join(D, f)))['certs']:
            t = tuple(h)
            if t in seen:
                continue
            seen.add(t)
            assert sum(h[:3]) < 0
            pool.append(IC.ok_mask(IC.herm(h), gens))
    # keep only maximal ok-masks (a certificate whose ok set is contained in another's is redundant)
    pool = sorted(set(pool), key=lambda m: -bin(m).count('1'))
    maxi = []
    for m in pool:
        if not any(m & ~q == 0 for q in maxi):
            maxi.append(m)
    print('pool certificates', len(seen), 'distinct ok-masks', len(pool), 'maximal', len(maxi), flush=True)
    S = [tuple(w) for w in dI['test_set']]
    n = len(S)
    U = int(dI['k']) - 1
    assert U == 5 and all(int(x) == 1 for x in dI.get('weights', [1] * n))
    # per-word generator membership masks: gm[i] = generators whose kill set contains S[i]
    gm = [IC.eligible([S[i]], gens) for i in range(n)]
    cache = {}

    def cov(E):
        r = cache.get(E)
        if r is None:
            r = any(E & ~q == 0 for q in maxi)
            cache[E] = r
        return r
    nb = [0] * n
    npairs_c = 0
    for i, j in itertools.combinations(range(n), 2):
        if not cov(gm[i] & gm[j]):
            nb[i] |= 1 << j
            nb[j] |= 1 << i
            npairs_c += 1
    print('compatible (uncertified) pairs among %d words: %d of %d' % (n, npairs_c, n * (n - 1) // 2), flush=True)
    counts = {k: 0 for k in range(1, 7)}
    bad = []

    def rec(C, E, cand, depth):
        counts[depth] += 1
        if depth == U + 1:
            if not cov(E):
                bad.append(list(C))
            return
        while cand:
            low = cand & -cand
            v = low.bit_length() - 1
            cand ^= low
            E2 = E & gm[v]
            rec(C + [v], E2, cand & nb[v], depth + 1)
    full = (1 << len(gens)) - 1
    v_all = (1 << n) - 1
    for v in range(n):
        rec([v], gm[v], v_all & nb[v] & ~((1 << (v + 1)) - 1), 1)
    res = {'n_test': n, 'U': U, 'pool_certificates': len(seen), 'maximal_ok_masks': len(maxi),
           'compatible_pairs': npairs_c, 'cliques_by_size': counts, 'uncovered_6_cliques': len(bad),
           'example_uncovered': bad[:5], 'verified_at_most_5': len(bad) == 0,
           'time_s': round(time.time() - t0, 1)}
    print(res, flush=True)
    json.dump(res, open(os.path.join(OUT, 'indep_I72.json'), 'w'), indent=1)


if __name__ == '__main__':
    main()
