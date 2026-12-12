#!/usr/bin/env python3
"""Own max-clique branch and bound (greedy colouring bound, bitset ints, time limit)."""
import time


def max_clique(nbrs, n, tlimit=60):
    best = []
    t0 = time.time()
    timed_out = [False]
    # order vertices by degree (descending) for better pruning
    deg = [bin(x).count('1') for x in nbrs]

    def colour_bound(P):
        # greedy colouring of P; returns number of colours
        cols = 0
        Q = P
        while Q:
            cols += 1
            avail = Q
            while avail:
                v = (avail & -avail).bit_length() - 1
                avail &= ~nbrs[v]
                avail &= ~(1 << v)
                Q &= ~(1 << v)
        return cols

    def expand(R, P):
        nonlocal best
        if time.time() - t0 > tlimit:
            timed_out[0] = True
            return
        if not P:
            if len(R) > len(best):
                best = list(R)
            return
        if len(R) + colour_bound(P) <= len(best):
            return
        # branch on vertices in order of decreasing degree
        while P:
            if len(R) + bin(P).count('1') <= len(best):
                return
            if len(R) + colour_bound(P) <= len(best):
                return
            # pick vertex with max degree in P
            cand = P
            v = None
            bd = -1
            x = cand
            while x:
                u = (x & -x).bit_length() - 1
                x &= x - 1
                d = bin(nbrs[u] & P).count('1')
                if d > bd:
                    bd, v = d, u
            expand(R + [v], P & nbrs[v])
            P &= ~(1 << v)
            if timed_out[0]:
                return

    expand([], (1 << n) - 1)
    # verify clique
    for i in range(len(best)):
        for j in range(i + 1, len(best)):
            assert (nbrs[best[i]] >> best[j]) & 1
    return best, not timed_out[0]
