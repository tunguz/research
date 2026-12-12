"""Shared helpers for track C2 (survivor-driven POVM completion).

Imports (does not modify) the search/ tools of the working folder.
Maximally entangled state (G = I) throughout unless stated otherwise.
"""
import itertools
import os
import sys
import time

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, '..', '..', '..'))
SEARCH = os.path.join(ROOT, 'search')
sys.path.insert(0, SEARCH)

import library_sweep as LS            # noqa: E402
import orbit_sweep as OS              # noqa: E402
from evaluator import Config, same_ray, is_orth, normalize, perp   # noqa: E402
from cover import maximal_masks, popcount, milp_min_cover, lp_cover_bound   # noqa: E402
import povm_check as PC               # noqa: E402


def alice_from(lib, idx):
    LS.init(lib)
    return [[LS.RAYS[i] for i in LS.BASES[b]] for b in idx]


def bits(m):
    out = []
    while m:
        low = m & -m
        out.append(low.bit_length() - 1)
        m ^= low
    return out


def incidence_matrix(masks, nbits):
    from scipy.sparse import lil_matrix
    A = lil_matrix((nbits, len(masks)), dtype=float)
    for j, m in enumerate(masks):
        for b in bits(m):
            A[b, j] = 1.0
    return A.tocsr()


def projective_masks(C, realizable=True):
    """Exact exclusion masks of continuously oriented projective Bob bases.
    First conservative (all free triples); free ('v') masks that are not
    dominated by a non-free mask are kept only if numerically realizable
    (when realizable=True).  Returns dict mask -> (kind, vecs)."""
    ms = C.candidate_masks(include_free=True)
    nonfree = [m for m, (k, v) in ms.items() if k != 'v']
    nonfree_max = maximal_masks(nonfree)
    out = {m: kv for m, kv in ms.items() if kv[0] != 'v'}
    nfree_total = nfree_kept = nfree_dominated = 0
    from evaluator import free_basis
    # distinct rays (as in evaluator)
    for m, (k, v) in ms.items():
        if k != 'v':
            continue
        nfree_total += 1
        if any((m | o) == o for o in nonfree_max):
            nfree_dominated += 1
            continue
        if realizable:
            sol = free_basis(*v)
            if sol is None:
                continue
            out[m] = ('v', tuple(sol))
        else:
            out[m] = (k, v)
        nfree_kept += 1
    stats = {'free_total': nfree_total, 'free_dominated': nfree_dominated, 'free_kept': nfree_kept}
    return out, stats


def max_coverage(masks, nbits, k, time_limit=60, forbid=(), extra_cons=None):
    """MILP: choose k masks maximizing the number of covered words.
    forbid: list of sets of mask indices (no-good cuts: not all of them chosen).
    Returns (covered_count, chosen_indices)."""
    from scipy.optimize import milp, LinearConstraint, Bounds
    from scipy.sparse import hstack, eye, csr_matrix, vstack
    n = len(masks)
    A = incidence_matrix(masks, nbits)              # nbits x n
    # variables: x (n), y (nbits); maximize sum y ; y_w <= sum_j A_wj x_j ; sum x = k
    c = np.concatenate([np.zeros(n), -np.ones(nbits)])
    cons = [LinearConstraint(hstack([-A, eye(nbits)]).tocsr(), -np.inf, 0),
            LinearConstraint(csr_matrix(np.concatenate([np.ones(n), np.zeros(nbits)])[None, :]), k, k)]
    for F in forbid:
        row = np.zeros(n + nbits)
        row[list(F)] = 1
        cons.append(LinearConstraint(csr_matrix(row[None, :]), -np.inf, len(F) - 1))
    if extra_cons:
        cons += extra_cons
    integ = np.concatenate([np.ones(n), np.zeros(nbits)])
    res = milp(c=c, constraints=cons, integrality=integ, bounds=Bounds(0, 1),
               options={'time_limit': time_limit, 'presolve': True})
    if res.x is None:
        return None, None
    chosen = [j for j in range(n) if res.x[j] > 0.5]
    cov = 0
    for j in chosen:
        cov |= masks[j]
    return popcount(cov), chosen
