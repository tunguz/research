"""Closed-set best-first pricing: max mu(T) over POVM-feasible word sets T.

Every POVM-feasible T lies in a closed set C = closure(E) = {w : every
generator in E hits w} with G in cone(E); for a closed C the strongest
test uses gen(C) = {g : mask_g contains C}, so
    max_T mu(T) = max { mu(C) : C closed, gen(C) feasible }.
Best-first search over closed sets (priority mu(C)); children of C are
C & mask_g for g not in gen(C); visited closures are deduplicated.  Since
every closed set is reachable by intersecting generator masks one at a
time, and mu(child) <= mu(parent), when the search stops with the heap top
at value b, every unvisited closed set has mu <= b; hence
U_up = max(best, b) >= max_T mu(T).  Words with mu = 0 are dropped from the
closures (the restriction to supp(mu) does not change the maximum).
Returns (best, (C, E), U_up, nodes, exact)."""
import heapq
import time

import numpy as np


def price_closed(mu, masks, cone, node_budget, time_cap=None, support_tol=1e-9):
    t0 = time.time()
    supp = [w for w in range(len(mu)) if mu[w] > support_tol]
    if not supp:
        return 0.0, None, 0.0, 0, True
    S = 0
    for w in supp:
        S |= 1 << w
    ng = len(masks)
    M = [m & S for m in masks]
    wts = {}

    def weight(C):
        s = 0.0
        x = C
        while x:
            low = x & -x
            s += mu[low.bit_length() - 1]
            x ^= low
        return s

    def gen(C):
        E = 0
        for g in range(ng):
            if (M[g] & C) == C:
                E |= 1 << g
        return E
    best, bestCE = 0.0, None
    root = S
    heap = [(-weight(root), root)]
    seen = {root}
    nodes = 0
    while heap:
        negw, C = heapq.heappop(heap)
        w = -negw
        if w <= best + 1e-12:
            return best, bestCE, best, nodes, True
        nodes += 1
        if nodes > node_budget or (time_cap is not None and time.time() - t0 > time_cap):
            return best, bestCE, max(best, w), nodes, False
        E = gen(C)
        if E and cone.feasible(E):
            best, bestCE = w, (C, E)
            continue
        for g in range(ng):
            if (E >> g) & 1:
                continue
            C2 = C & M[g]
            if C2 == 0 or C2 in seen:
                continue
            seen.add(C2)
            w2 = weight(C2)
            if w2 > best + 1e-12:
                heapq.heappush(heap, (-w2, C2))
    return best, bestCE, best, nodes, True
