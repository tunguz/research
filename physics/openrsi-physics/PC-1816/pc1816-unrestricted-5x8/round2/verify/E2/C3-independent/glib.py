#!/usr/bin/env python3
"""Independent construction of the gauss2 library with EXACT Gaussian-integer
arithmetic (no numpy in the construction, no import of the repo's code).

Library definition (from search/library_sweep.py docstring and code, re-implemented):
  vectors in Z[i]^3 with entries in {0, +-1, +-i, +-1+-i}, iterated in
  itertools.product order of vals = [0, 1, -1, i, -i, 1+i, 1-i, -1+i, -1-i],
  zero vector skipped, a vector kept iff it is not the same ray as an earlier
  kept one (first occurrence is the representative).  Bases = triples i<j<k
  of pairwise orthogonal rays, lexicographic order.

A Gaussian integer is a pair (re, im) of Python ints."""
import itertools

VALS = [(0, 0), (1, 0), (-1, 0), (0, 1), (0, -1), (1, 1), (1, -1), (-1, 1), (-1, -1)]


def gconj(a):
    return (a[0], -a[1])


def gmul(a, b):
    return (a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0])


def gadd(a, b):
    return (a[0] + b[0], a[1] + b[1])


def ip(u, v):
    """<u, v> = sum conj(u_i) v_i, exact."""
    s = (0, 0)
    for x, y in zip(u, v):
        s = gadd(s, gmul(gconj(x), y))
    return s


def n2(z):
    return z[0] * z[0] + z[1] * z[1]


def norm2(u):
    return sum(n2(x) for x in u)


def same_ray(u, v):
    # Cauchy-Schwarz equality <=> parallel
    return n2(ip(u, v)) == norm2(u) * norm2(v)


def build():
    rays = []
    for v in itertools.product(VALS, repeat=3):
        if all(x == (0, 0) for x in v):
            continue
        if not any(same_ray(v, r) for r in rays):
            rays.append(tuple(v))
    n = len(rays)
    orth = [[ip(rays[i], rays[j]) == (0, 0) for j in range(n)] for i in range(n)]
    bases = []
    for i in range(n):
        for j in range(i + 1, n):
            if not orth[i][j]:
                continue
            for k in range(j + 1, n):
                if orth[i][k] and orth[j][k]:
                    bases.append((i, j, k))
    return rays, bases


RAYS, BASES = build()

if __name__ == '__main__':
    print('rays', len(RAYS), 'bases', len(BASES))
