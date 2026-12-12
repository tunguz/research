"""Small exact set-cover routines on Python-int bitmasks."""


def popcount(x): return bin(x).count('1')


def maximal_masks(masks):
    ms = sorted(set(m for m in masks if m), key=popcount, reverse=True)
    out = []
    for m in ms:
        if not any((m | o) == o for o in out):
            out.append(m)
    return out


def cover_within(masks, universe, k):
    """Return a list of <= k masks covering `universe`, or None.
    Branch on the uncovered element with the fewest covering masks."""
    masks = maximal_masks([m & universe for m in masks])
    nbits = universe.bit_length()

    def rec(unc, k, chosen):
        if unc == 0:
            return list(chosen)
        if k == 0:
            return None
        # lower bound
        best = max((popcount(m & unc) for m in masks), default=0)
        if best == 0 or best * k < popcount(unc):
            return None
        # pick element with fewest covering masks
        x = unc
        bestbit, bestlist = None, None
        while x:
            low = x & -x
            lst = [m for m in masks if m & low]
            if bestlist is None or len(lst) < len(bestlist):
                bestbit, bestlist = low, lst
                if len(lst) <= 1:
                    break
            x ^= low
        if not bestlist:
            return None
        # try larger contributions first
        bestlist.sort(key=lambda m: popcount(m & unc), reverse=True)
        for m in bestlist:
            chosen.append(m)
            r = rec(unc & ~m, k - 1, chosen)
            if r is not None:
                return r
            chosen.pop()
        return None

    return rec(universe, k, [])


def min_cover(masks, universe, kmax):
    for k in range(1, kmax + 1):
        r = cover_within(masks, universe, k)
        if r is not None:
            return k, r
    return None, None


def milp_min_cover(masks, nbits, time_limit=60):
    """Exact minimum set cover by HiGHS MILP. Returns (k, chosen_masks)."""
    import numpy as np
    from scipy.optimize import milp, LinearConstraint, Bounds
    from scipy.sparse import lil_matrix
    masks = maximal_masks(masks)
    n = len(masks)
    A = lil_matrix((nbits, n), dtype=float)
    for j, m in enumerate(masks):
        x = m
        while x:
            low = x & -x
            A[low.bit_length() - 1, j] = 1.0
            x ^= low
    A = A.tocsr()
    if (A.sum(axis=1) == 0).any():
        return None, None
    res = milp(c=np.ones(n), constraints=LinearConstraint(A, lb=np.ones(nbits), ub=np.inf),
               integrality=np.ones(n), bounds=Bounds(0, 1),
               options={'time_limit': time_limit, 'presolve': True})
    if res.x is None:
        return None, None
    chosen = [masks[j] for j in range(n) if res.x[j] > 0.5]
    return len(chosen), chosen


def lp_cover_bound(masks, nbits):
    """Fractional cover number (LP relaxation)."""
    import numpy as np
    from scipy.optimize import linprog
    from scipy.sparse import lil_matrix
    masks = maximal_masks(masks)
    n = len(masks)
    A = lil_matrix((nbits, n), dtype=float)
    for j, m in enumerate(masks):
        x = m
        while x:
            low = x & -x
            A[low.bit_length() - 1, j] = 1.0
            x ^= low
    if n == 0:
        return float('inf')
    res = linprog(np.ones(n), A_ub=-A.tocsr(), b_ub=-np.ones(nbits), bounds=(0, 1), method='highs')
    if res.status != 0 or res.fun is None:
        return float('inf')       # some element is in no mask: no cover at all
    return res.fun
