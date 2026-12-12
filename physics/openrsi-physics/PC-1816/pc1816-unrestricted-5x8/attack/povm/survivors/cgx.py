"""Column generation for the fractional cover number over ALL Bob POVMs at a
fixed state (G = I by default), adapted from search/povm_check.py with
  * a Farley lower bound  sum(mu) / max(1, W)  at every iteration, where W is
    the exact maximum mu-weight of a POVM-feasible word set (branch and bound);
    this is a valid lower bound on the fractional POVM cover even if column
    generation is stopped early,
  * graceful handling of the pricing node limit (then no bound is claimed for
    that iteration).
Numerical: SDP feasibility by CVXPY/Clarabel, LP by HiGHS.
"""
import time
import numpy as np

from common import *   # noqa


def lp_dual_cols(cols, nb):
    return PC.lp_dual(cols, nb)


def max_weight_feasible_partial(C, mu, cone, lower, node_limit):
    """Branch and bound for max mu(T) over POVM-feasible T (G in C(T)).
    Returns (best_T_E or None, best_weight, nodes, complete_flag)."""
    words = [int(i) for i in np.argsort(-mu) if mu[i] > 1e-9]
    allE = (1 << len(cone.masks)) - 1
    elig = {}
    for w in words:
        e = 0
        for g, m in enumerate(cone.masks):
            if (m >> w) & 1:
                e |= 1 << g
        elig[w] = e
    best = [lower, None]
    nodes = [0]

    class Stop(Exception):
        pass

    def rec(pos, T, wT, E):
        nodes[0] += 1
        if nodes[0] > node_limit:
            raise Stop()
        if wT > best[0] + 1e-9:
            best[0], best[1] = wT, (list(T), E)
        rest = [w for w in words[pos:] if E & elig[w]]
        if wT + sum(mu[w] for w in rest) <= best[0] + 1e-9:
            return
        for q in range(pos, len(words)):
            w = words[q]
            E2 = E & elig[w]
            if E2 == 0 or not cone.feasible(E2):
                continue
            rec(q + 1, T + [w], wT + mu[w], E2)

    complete = True
    try:
        rec(0, [], 0.0, allE)
    except Stop:
        complete = False
    return best[1], best[0], nodes[0], complete


def closure_of(E, cone, nb):
    clo = (1 << nb) - 1
    for g in range(len(cone.masks)):
        if (E >> g) & 1:
            clo &= cone.masks[g]
    return clo


def column_generation_x(alice, G=None, max_iter=300, node_limit=400_000, init_cols=None,
                        time_limit=1800, verbose=False, stop_lb=None, init_conservative=False):
    """init_conservative: also seed the restricted LP with the conservative
    projective masks (all free triples, realizable or not).  The Farley bound
    stays valid (it only needs mu >= 0 and the exact maximum W over TRUE
    POVM columns); the restricted LP value is then no longer an upper bound."""
    C = Config(alice)
    nb = len(C.words)
    cols = maximal_masks(list(C.candidate_masks(include_free='conservative' if init_conservative else False))
                         + [1 << i for i in range(nb)] + list(init_cols or []))
    cone = PC.Cone(C, G)
    t0 = time.time()
    best_lb = 0.0
    hist = []
    status = 'iter-cap'
    tstar = None
    for it in range(max_iter):
        tstar, mu = lp_dual_cols(cols, nb)
        found, wbest, nodes, complete = max_weight_feasible_partial(C, mu, cone, 1.0, node_limit)
        if complete:
            lb = tstar / max(1.0, wbest)
            best_lb = max(best_lb, lb)
        hist.append((it, round(tstar, 6), round(wbest, 6), complete, nodes))
        if verbose:
            print('iter %d LP %.4f maxW %.4f complete %s nodes %d LB %.4f SDPs %d %.0fs'
                  % (it, tstar, wbest, complete, nodes, best_lb, len(cone.cache), time.time() - t0), flush=True)
        if stop_lb is not None and best_lb > stop_lb + 1e-6:
            status = 'stopped-lb>%g' % stop_lb
            break
        if found is None:
            if complete:
                status = 'converged'
                best_lb = max(best_lb, tstar)
            else:
                status = 'node-limit-no-column'
            break
        T, E = found
        cols = maximal_masks(cols + [closure_of(E, cone, nb)])
        if time.time() - t0 > time_limit:
            status = 'time-limit'
            break
    return {'lp_upper': tstar, 'lb': best_lb, 'status': status, 'iters': len(hist),
            'sdps': len(cone.cache), 'time': time.time() - t0, 'hist': hist[-5:]}, cols, cone, C
