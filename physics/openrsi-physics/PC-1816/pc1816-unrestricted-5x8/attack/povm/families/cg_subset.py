#!/usr/bin/env python3
"""Fractional POVM cover of a SUBSET S of Alice words at a fixed G.
Covering all words requires covering S, so the value is a valid lower bound
on the number of Bob POVM settings at that G (when pricing completes).
Pricing = povm_check.max_weight_feasible with weights supported on S, so the
DFS runs over |S| words only.  Numerical (Clarabel, HiGHS)."""
import os
import sys
import warnings

import numpy as np

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import fam_common as FC  # noqa: E402
import run_eval as RE  # noqa: E402

warnings.filterwarnings('ignore')


def lp_dual_subset(cols, S):
    from scipy.optimize import linprog
    from scipy.sparse import lil_matrix
    idx = {w: i for i, w in enumerate(S)}
    cols = [c for c in cols if any((c >> w) & 1 for w in S)]
    A = lil_matrix((len(S), len(cols)))
    for j, c in enumerate(cols):
        for w in S:
            if (c >> w) & 1:
                A[idx[w], j] = 1
    res = linprog(np.ones(len(cols)), A_ub=-A.tocsr(), b_ub=-np.ones(len(S)), bounds=(0, None), method='highs')
    mu = np.maximum(-res.ineqlin.marginals, 0)
    return res.fun, mu


def cg_subset(al, G, S, node_limit=1_000_000, max_iter=300, verbose=False):
    import povm_check as PC
    C = FC.Config(al)
    nb = len(C.words)
    cone = PC.Cone(C, G)
    cols = [1 << w for w in S]          # singletons (excludable words; checked by caller)
    for it in range(max_iter):
        val, muS = lp_dual_subset(cols, S)
        mu = np.zeros(nb)
        for i, w in enumerate(S):
            mu[w] = muS[i]
        found, wbest, nodes = PC.max_weight_feasible(C, mu, cone, 1.0, node_limit=node_limit)
        if found is None:
            return val, True, it
        T, E = found
        cols.append(RE.closure_of(cone, nb, E))
        if verbose:
            print(it, val, wbest, flush=True)
    return val, False, max_iter
