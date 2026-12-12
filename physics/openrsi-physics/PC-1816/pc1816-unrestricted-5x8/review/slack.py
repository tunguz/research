"""Helpers shared by the fixed-party probes: column generation with Farley bounds, and the
complementary-slackness integrality test.

The integrality test.  Let mu >= 0 be word weights such that no single POVM excludes weight more than 1 (a
feasible dual of the fractional-cover LP), with total weight K, an integer.  A cover by K POVMs would be an
optimal primal solution, so by complementary slackness
  * each of its K columns excludes weight exactly 1 ("tight"), and
  * every word with mu > 0 is excluded by exactly one column.
Hence the K columns, restricted to the support of mu, split the support into K tight sets, each excludable by one
POVM.  If no such split exists there is no K-setting cover, although the fractional cover is K.  If splits exist,
the test is inconclusive for this dual: try to extend a split to all words (swap_extend.py) or use another dual.
NUMERICAL: the dual comes from a floating-point LP and feasibility from floating-point SDP/SOCP."""
import common  # noqa: F401  (sets thread limits and sys.path)


def cg_farley(C, cone, max_iter=60, node_limit=300000):
    """Column generation over all POVMs at the cone's state, as search/povm_check.column_generation, but also
    tracking the Farley lower bound  LP / (largest dual weight of one POVM)  at every iteration.
    The master is seeded with the configuration's projective columns and all singletons, which is only correct
    when both are attainable at the cone's state (G = I with I/3 in W)."""
    import povm_check
    from cover import maximal_masks
    nb = len(C.words)
    cols = maximal_masks(list(C.candidate_masks(include_free=False)) + [1 << i for i in range(nb)])
    out = {'converged': False, 'farley': 0.0, 'iters': 0}
    tstar = None
    for it in range(max_iter):
        tstar, mu = povm_check.lp_dual(cols, nb)
        out['iters'] = it + 1
        try:
            found, wbest, nodes = povm_check.max_weight_feasible(C, mu, cone, 1.0, node_limit=node_limit)
        except RuntimeError as e:
            out['error'] = str(e)
            break
        if found is None:
            out['converged'] = True
            out['farley'] = max(out['farley'], float(tstar))
            break
        out['farley'] = max(out['farley'], float(tstar / wbest))
        T, E = found
        clo = (1 << nb) - 1
        for g in range(len(cone.masks)):
            if (E >> g) & 1:
                clo &= cone.masks[g]
        cols = maximal_masks(cols + [clo])
    out['lp'] = None if tstar is None else float(tstar)
    out['cols'] = cols
    return out


def dual_support(mu, tol=1e-9):
    return [i for i in range(len(mu)) if mu[i] > tol]


def tight_sets(cone, mu, supp, tol=1e-7):
    """Every word set T inside supp with mu(T) >= 1 - tol that one POVM can exclude at the cone's state.
    Returns ([(frozenset(T), E)], largest weight seen), E = bitmask of the generators that hit every word of T."""
    words = sorted(supp, key=lambda i: -mu[i])
    elig = {w: sum(1 << g for g, m in enumerate(cone.masks) if (m >> w) & 1) for w in words}
    out, top = [], [0.0]

    def rec(pos, T, wT, E):
        if wT > top[0]:
            top[0] = wT
        if wT >= 1 - tol:
            out.append((frozenset(T), E))
        rest = sum(mu[w] for w in words[pos:] if E & elig[w])
        if wT + rest < 1 - tol:
            return
        for q in range(pos, len(words)):
            w = words[q]
            E2 = E & elig[w]
            if E2 == 0 or not cone.feasible(E2):
                continue
            rec(q + 1, T + [w], wT + mu[w], E2)

    rec(0, [], 0.0, (1 << len(cone.masks)) - 1)
    return out, float(top[0])


def splits(supp, tight, K, cap=50):
    """Ways to split supp into at most K of the tight sets (tuples of indices into `tight`)."""
    found = set()

    def rec(rem, chosen):
        if not rem:
            found.add(tuple(sorted(chosen)))
            return
        if len(chosen) == K or len(found) > cap:
            return
        w = min(rem)
        for i, (t, _E) in enumerate(tight):
            if w in t and t <= rem:
                rec(rem - t, chosen + [i])

    rec(frozenset(supp), [])
    return sorted(found)
