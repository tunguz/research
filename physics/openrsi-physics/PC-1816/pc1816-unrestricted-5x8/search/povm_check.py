#!/usr/bin/env python3
"""General Bob POVMs (maximally entangled state, or a fixed G) for a fixed
Alice configuration: weighted-counting test for 8 settings.

1. mu = optimal dual of the fractional cover LP over the (conservative)
   projective masks: mu >= 0, every projective mask has weight <= 1.
2. If 8 POVM settings covered all words, some setting would exclude a set T
   with mu(T) >= mu(all)/8.  We search all such T among intersections of
   generator masks (69-style special lines + full planes a^perp), testing
   G in C(T) by SDP (G = I by default).  If none is feasible, no 8-setting
   game exists for this Alice configuration, for arbitrary Bob POVMs.
Numerical (SDP via CVXPY/Clarabel); a positive answer is a candidate only.
"""
import argparse
import itertools
import os
import sys
import time

import numpy as np

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from evaluator import Config, same_ray, normalize
from cover import maximal_masks, popcount


def lp_dual(masks, nbits):
    from scipy.optimize import linprog
    from scipy.sparse import lil_matrix
    masks = maximal_masks(masks)
    A = lil_matrix((nbits, len(masks)))
    for j, m in enumerate(masks):
        x = m
        while x:
            low = x & -x
            A[low.bit_length() - 1, j] = 1
            x ^= low
    res = linprog(np.ones(len(masks)), A_ub=-A.tocsr(), b_ub=-np.ones(nbits), bounds=(0, None), method='highs')
    mu = -res.ineqlin.marginals
    return res.fun, np.maximum(mu, 0)


class Cone:
    def __init__(self, C, G=None, anyG=False):
        self.C = C
        self.anyG = anyG
        self.G = np.eye(3) if G is None else np.asarray(G)
        S = C.special_lines()
        self.lines = S
        distinct = []
        for a in C.rays:
            if not any(same_ray(a, c, C.tol) for c in distinct):
                distinct.append(a)
        self.planes = []
        for a in distinct:
            _, _, vh = np.linalg.svd(a.conj()[None, :])
            self.planes.append(np.array([vh[1].conj(), vh[2].conj()]).T)   # 3x2 basis of a^perp
        self.masks = [C.hit_mask(s) for s in S] + [C.hit_mask(None, ray=a) for a in distinct]
        self.plane_of_slot = {}
        for s_, a in enumerate(C.rays):
            _, _, vh = np.linalg.svd(a.conj()[None, :])
            self.plane_of_slot[C.slot[s_]] = np.array([vh[1].conj(), vh[2].conj()]).T
        self.nl = len(S)
        self.cache = {}

    def feasible(self, E):
        """Is G in the cone of the generators in bitmask E?"""
        if E in self.cache:
            return self.cache[E]
        import cvxpy as cp
        idx = [g for g in range(len(self.masks)) if (E >> g) & 1]
        Ls = [g for g in idx if g < self.nl]
        Ps = [g - self.nl for g in idx if g >= self.nl]
        if not idx:
            self.cache[E] = False
            return False
        # quick rank test: generators must span C^3
        span = [self.lines[g] for g in Ls] + [v for p in Ps for v in self.planes[p].T]
        if np.linalg.matrix_rank(np.array(span), tol=1e-8) < 3:
            self.cache[E] = False
            return False
        c = cp.Variable(len(Ls), nonneg=True) if Ls else None
        Xs = [cp.Variable((2, 2), hermitian=True) for _ in Ps]
        expr = 0
        if Ls:
            expr = expr + sum(c[q] * np.outer(self.lines[g], self.lines[g].conj()) for q, g in enumerate(Ls))
        for X, p in zip(Xs, Ps):
            U = self.planes[p]
            expr = expr + U @ X @ U.conj().T
        if self.anyG:
            Gv = cp.Variable((3, 3), hermitian=True)
            cons = [expr == Gv, Gv >> 0, cp.real(cp.trace(Gv)) == 1] + [X >> 0 for X in Xs]
            # every Alice word must be excludable with the same G:
            # G in sum_x PSD(plane of w_x)
            for w in self.C.words:
                Ys = [cp.Variable((2, 2), hermitian=True) for _ in range(self.C.m)]
                acc = 0
                for x, Y in enumerate(Ys):
                    U = self.plane_of_slot[(x, w[x])]
                    acc = acc + U @ Y @ U.conj().T
                cons += [acc == Gv] + [Y >> 0 for Y in Ys]
        else:
            cons = [expr == self.G] + [X >> 0 for X in Xs]
        prob = cp.Problem(cp.Minimize(0), cons)
        try:
            prob.solve(solver=cp.CLARABEL)
            ok = prob.status in ('optimal', 'optimal_inaccurate')
        except Exception:
            ok = False
        if ok and self.anyG:
            if not hasattr(self, 'Gfound'):
                self.Gfound = {}
            self.Gfound[E] = Gv.value.copy()
        self.cache[E] = ok
        return ok


def heavy_feasible_targets(C, mu, cone, tau, verbose=False, limit=None, max_found=1):
    """DFS over word sets T (within supp(mu)) with mu(T) >= tau and G in C(T)."""
    words = [i for i in np.argsort(-mu) if mu[i] > 1e-9]
    allE = (1 << len(cone.masks)) - 1
    elig_by_word = {}
    for w in words:
        e = 0
        for g, m in enumerate(cone.masks):
            if (m >> int(w)) & 1:
                e |= 1 << g
        elig_by_word[w] = e
    found = []
    nodes = [0]

    def closure_weight(E):
        if E == 0:
            return 0
        inter = (1 << len(C.words)) - 1
        for g in range(len(cone.masks)):
            if (E >> g) & 1:
                inter &= cone.masks[g]
        return sum(mu[w] for w in words if (inter >> int(w)) & 1)

    def rec(pos, T, wT, E):
        nodes[0] += 1
        if limit and nodes[0] > limit:
            raise RuntimeError('node limit')
        if wT >= tau - 1e-9:
            if cone.feasible(E):
                found.append((list(T), wT, E))
                return len(found) >= max_found
            return False
        rest = [w for w in words[pos:] if E & elig_by_word[w]]
        if wT + sum(mu[w] for w in rest) < tau - 1e-9:
            return False
        for q in range(pos, len(words)):
            w = words[q]
            E2 = E & elig_by_word[w]
            if E2 == 0:
                continue
            if not cone.feasible(E2):
                continue
            if rec(q + 1, T + [int(w)], wT + mu[w], E2):
                return True
        return False

    rec(0, [], 0.0, allE)
    return found, nodes[0]


def check(alice, G=None, verbose=True, anyG=False):
    C = Config(alice)
    ms = C.candidate_masks(include_free=True)
    tstar, mu = lp_dual(list(ms), len(C.words))
    tau = mu.sum() / 8
    cone = Cone(C, G, anyG=anyG)
    t = time.time()
    found, nodes = heavy_feasible_targets(C, mu, cone, tau)
    if verbose:
        print('fractional projective cover %.4f  mu-total %.4f  threshold %.4f  support %d  DFS nodes %d  SDPs %d  %.0fs'
              % (tstar, mu.sum(), tau, int((mu > 1e-9).sum()), nodes, len(cone.cache), time.time() - t))
        print('heavy feasible POVM target found' if found else 'no POVM excludes weight >= total/8: 8 settings impossible')
    return tstar, bool(found)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--cabello', action='store_true')
    ap.add_argument('--lib'); ap.add_argument('--idx')
    ap.add_argument('--anyG', action='store_true', help='allow every shared state')
    args = ap.parse_args()
    if args.cabello:
        w = np.exp(2j * np.pi / 3)
        F = [np.array([1, w, w * w]), np.array([1, 1, 1]), np.array([w * w, w, 1])]
        def flip(v, k):
            v = v.copy(); v[k] = -v[k]; return v
        alice = [list(np.eye(3)), F, [flip(c, 2) for c in F], [flip(c, 1) for c in F], [flip(c, 0) for c in F]]
    else:
        import library_sweep as LS
        LS.init(args.lib)
        idx = [int(t) for t in args.idx.split(',')]
        alice = [[LS.RAYS[i] for i in LS.BASES[b]] for b in idx]
    check(alice, anyG=args.anyG)


if __name__ == '__main__':
    main()


def max_weight_feasible(C, mu, cone, lower, node_limit=2_000_000):
    """Exact DFS for a feasible target T maximising mu(T); returns the best T
    found with mu(T) > lower (None if none).  Branch and bound."""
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

    def rec(pos, T, wT, E):
        nodes[0] += 1
        if nodes[0] > node_limit:
            raise RuntimeError('node limit')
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

    rec(0, [], 0.0, allE)
    return best[1], best[0], nodes[0]


def column_generation(alice, G=None, verbose=True, max_iter=200, node_limit=2_000_000, return_cols=False, init_cols=None):
    """Fractional cover number over ALL Bob POVMs (fixed state G, default I)."""
    from scipy.optimize import linprog
    C = Config(alice)
    nb = len(C.words)
    # exact special-line masks plus singleton columns (singletons may be
    # unattainable, which only lowers the LP: the bound stays valid).  The
    # pricing step generates every other POVM column, free bases included.
    cols = maximal_masks(list(C.candidate_masks(include_free=False)) + [1 << i for i in range(nb)]
                         + list(init_cols or []))
    cone = Cone(C, G)
    for it in range(max_iter):
        tstar, mu = lp_dual(cols, nb)
        found, wbest, nodes = max_weight_feasible(C, mu, cone, 1.0, node_limit=node_limit)
        if found is None:
            if verbose:
                print('iter %d: LP %.4f, pricing finds no POVM column with weight > 1 (nodes %d, SDPs %d)'
                      % (it, tstar, nodes, len(cone.cache)))
            return (tstar, True, cols) if return_cols else (tstar, True)
        T, E = found
        clo = (1 << nb) - 1
        for g in range(len(cone.masks)):
            if (E >> g) & 1:
                clo &= cone.masks[g]
        cols = maximal_masks(cols + [clo])
        if verbose:
            print('iter %d: LP %.4f, added POVM column of size %d (weight %.3f)' % (it, tstar, popcount(clo), wbest), flush=True)
    return (tstar, False, cols) if return_cols else (tstar, False)


class BallCone(Cone):
    """Feasibility of  G in C(T), Tr G = 1, ||3G - I||_F <= r  (any state whose
    Alice marginal lies in the ball; the ball should contain W)."""
    def __init__(self, C, r):
        super().__init__(C, None)
        self.r = r

    def feasible(self, E):
        if E in self.cache:
            return self.cache[E]
        import cvxpy as cp
        idx = [g for g in range(len(self.masks)) if (E >> g) & 1]
        Ls = [g for g in idx if g < self.nl]
        Ps = [g - self.nl for g in idx if g >= self.nl]
        span = [self.lines[g] for g in Ls] + [v for p in Ps for v in self.planes[p].T]
        if not idx or np.linalg.matrix_rank(np.array(span), tol=1e-8) < 3:
            self.cache[E] = False
            return False
        G = cp.Variable((3, 3), hermitian=True)
        expr = 0
        if Ls:
            c = cp.Variable(len(Ls), nonneg=True)
            expr = expr + sum(c[q] * np.outer(self.lines[g], self.lines[g].conj()) for q, g in enumerate(Ls))
        Xs = [cp.Variable((2, 2), hermitian=True) for _ in Ps]
        for X, p in zip(Xs, Ps):
            U = self.planes[p]
            expr = expr + U @ X @ U.conj().T
        D = 3 * G - np.eye(3)
        cons = [expr == G, G >> 0, cp.real(cp.trace(G)) == 1,
                cp.norm(cp.hstack([cp.real(cp.vec(D)), cp.imag(cp.vec(D))]), 2) <= self.r] + [X >> 0 for X in Xs]
        prob = cp.Problem(cp.Minimize(0), cons)
        try:
            prob.solve(solver=cp.CLARABEL)
            ok = prob.status in ('optimal', 'optimal_inaccurate')
        except Exception:
            ok = False
        self.cache[E] = ok
        return ok


def any_state_check(alice, verbose=True):
    """Any shared state: (1) bound W in a ball ||3G-I|| <= r via support
    functions; (2) weights mu from max-entangled POVM column generation;
    (3) no target of weight >= mu_total/8 is feasible for any G in the ball."""
    import w_extent as WE
    ext = WE.extent(alice)
    if ext is None:
        if verbose:
            print('W empty: no state lets every Alice word be excluded -> no perfect game at all')
        return 'W-empty'
    sup, _ = ext
    # Gell-Mann coordinates g_k = Tr(lambda_k G); 3G - I = (3/2) sum g_k lambda_k, ||lambda_k||_F^2 = 2
    box = np.maximum(np.abs(sup[0::2]), np.abs(sup[1::2]))
    r = 1.5 * np.sqrt(2 * np.sum(box ** 2)) * 1.001 + 1e-6
    C = Config(alice)
    tstar, done = column_generation(alice, verbose=False)
    nb = len(C.words)
    cols = maximal_masks(list(C.candidate_masks(include_free=False)) + [1 << i for i in range(nb)])
    # recompute final dual by rerunning LP on generated columns is internal to CG; redo quickly
    cone0 = Cone(C, None)
    for _ in range(200):
        t2, mu = lp_dual(cols, nb)
        found, wb, _ = max_weight_feasible(C, mu, cone0, 1.0)
        if found is None:
            break
        T, E = found
        clo = (1 << nb) - 1
        for g in range(len(cone0.masks)):
            if (E >> g) & 1:
                clo &= cone0.masks[g]
        cols = maximal_masks(cols + [clo])
    tau = mu.sum() / 8
    bc = BallCone(C, r)
    found, nodes = heavy_feasible_targets(C, mu, bc, tau)
    if found:
        # refine: replace the ball by the exact admissible set W
        bc = Cone(C, None, anyG=True)
        found, nodes = heavy_feasible_targets(C, mu, bc, tau)
    if verbose:
        print('ball radius %.4f (purity <= %.4f); POVM fractional cover at I %.4f; threshold %.4f; nodes %d; SDPs %d -> %s'
              % (r, (1 + r * r / 3) / 3, t2, tau, nodes, len(bc.cache),
                 'feasible heavy target (inconclusive)' if found else 'NO 8-setting game for any state'))
    return 'ok' if not found else 'inconclusive'
