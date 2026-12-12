"""Vectorised best-first pricing (same search and same bound semantics as
lb7.price_best_first): returns (best, bestT, U_up, nodes, exact) with
U_up >= max mu(T) over POVM-feasible T (oracle cone.feasible), valid when
the node budget is exhausted.  Generator bitmasks are held as uint64 chunks
so the compatibility filter and the rest-weight bound are numpy operations."""
import heapq
import numpy as np

M64 = (1 << 64) - 1


def to_chunks(x, nch):
    return np.array([(x >> (64 * c)) & M64 for c in range(nch)], dtype=np.uint64)


def price_best_first_np(mu, elig, cone, node_budget, words_order, time_cap=None):
    import time
    t0 = time.time()
    words = [w for w in words_order if mu[w] > 1e-9]
    n = len(words)
    ng = len(cone.masks)
    nch = (ng + 63) // 64
    allE = (1 << ng) - 1
    if n == 0:
        return 0.0, None, 0.0, 0, True
    E_int = [elig[w] for w in words]
    EL = np.array([to_chunks(e, nch) for e in E_int], dtype=np.uint64)       # n x nch
    MU = np.array([mu[w] for w in words], dtype=float)
    best, bestT = 0.0, None
    heap = [(-float(MU.sum()), 0.0, 0, (), allE)]
    nodes = 0
    while heap:
        negb, wT, pos, T, E = heapq.heappop(heap)
        b = -negb
        if b <= best + 1e-12:
            return best, bestT, best, nodes, True
        nodes += 1
        if nodes > node_budget or (time_cap is not None and time.time() - t0 > time_cap):
            return best, bestT, max(best, b), nodes, False
        Ech = to_chunks(E, nch)
        comp = np.nonzero((EL[pos:] & Ech).any(axis=1))[0] + pos
        for q in comp:
            q = int(q)
            E2 = E & E_int[q]
            if E2 == 0 or not cone.feasible(E2):
                continue
            wT2 = wT + MU[q]
            T2 = T + (words[q],)
            if wT2 > best:
                best, bestT = float(wT2), (T2, E2)
            if q + 1 < n:
                E2ch = to_chunks(E2, nch)
                rest = float(MU[q + 1:][(EL[q + 1:] & E2ch).any(axis=1)].sum())
            else:
                rest = 0.0
            b2 = wT2 + rest
            if b2 > best + 1e-12:
                heapq.heappush(heap, (-b2, float(wT2), q + 1, T2, E2))
    return best, bestT, best, nodes, True
