#!/usr/bin/env python3
"""Exhaustive library search: Alice = any 5 orthonormal bases of the 57-ray
Eisenstein set (entries in {0} u units of Z[w]); Bob = any bases of the same set.
Maximally entangled state.  Reports the minimum number of Bob bases for every
Alice choice (up to 9) and the histogram."""
import itertools
import json
import sys
from collections import Counter

sys.path.insert(0, __import__('os').path.dirname(__file__))
from zw import *
from cover import min_cover, popcount


def e57():
    vals = [Z0] + UNITS
    rays = {}
    for v in itertools.product(vals, repeat=3):
        if is_zero(v):
            continue
        c = canon(v)
        rays[c] = True
    return list(rays)


def bases_of(rays):
    n = len(rays)
    O = [[orth(rays[i], rays[j]) for j in range(n)] for i in range(n)]
    out = []
    for i in range(n):
        for j in range(i + 1, n):
            if not O[i][j]:
                continue
            for k in range(j + 1, n):
                if O[i][k] and O[j][k]:
                    out.append((i, j, k))
    return O, out


WORDS = list(itertools.product(range(3), repeat=5))
FIX = [[sum(1 << i for i, w in enumerate(WORDS) if w[x] == o) for o in range(3)] for x in range(5)]
ALL = (1 << 243) - 1


def masks_for(alice, bobs, O):
    out = []
    for B in bobs:
        m = ALL
        for v in B:
            hit = 0
            for x, A in enumerate(alice):
                for o, a in enumerate(A):
                    if O[a][v]:
                        hit |= FIX[x][o]
            m &= hit
            if not m:
                break
        out.append(m)
    return out


def main():
    rays = e57()
    O, bases = bases_of(rays)
    print('rays', len(rays), 'bases', len(bases))
    hist = Counter()
    best = []
    for alice_idx in itertools.combinations(range(len(bases)), 5):
        alice = [bases[i] for i in alice_idx]
        ms = masks_for(alice, bases, O)
        k, sol = min_cover(ms, ALL, 9)
        hist[k] += 1
        if k is not None and k <= 9:
            best.append((k, alice_idx))
    print('histogram of min Bob bases (None = >9):', dict(hist))
    best.sort()
    print('best:', best[:10])
    json.dump({'rays': [[list(c) for c in r] for r in rays], 'bases': bases,
               'hist': {str(k): v for k, v in hist.items()}, 'best': best[:200]},
              open('results/e57_bases_only.json', 'w'))


if __name__ == '__main__':
    main()
