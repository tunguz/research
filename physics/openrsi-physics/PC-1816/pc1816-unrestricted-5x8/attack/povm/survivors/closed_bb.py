#!/usr/bin/env python3
"""Maximum mu-weight of a POVM-excludable word set (G = I) by depth-first
search over CLOSED sets: a node is a generator set E (intersection of the
eligibilities of the words chosen so far); its value is mu(T(E)) with
T(E) = {w : elig(w) contains E}, achievable iff G = I is in the cone of E.
Each E is visited once (memoized), so subsets of one excludable set are not
enumerated separately (the word-level search of povm_check does that, which
blows up when large POVM columns exist).  Exact up to SDP numerics; with
uniform weights it returns the largest single-POVM-excludable word set W,
and 729/W (resp. |words|/W) is then a valid lower bound on the number of
Bob POVM settings and on the fractional POVM cover.
Usage: closed_bb.py lib idx(comma) [time_limit_s]"""
import sys
import time
import warnings

import numpy as np

warnings.filterwarnings('ignore')
from common import *   # noqa


INCUMBENTS = []
ALLCOLS = []      # T(E) of every feasible node visited (column pool)


def max_closed(C, cone, mu, time_limit=1200, verbose=True):
    nb = len(C.words)
    ng = len(cone.masks)
    elig = [0] * nb
    for g, m in enumerate(cone.masks):
        for w in bits(m):
            elig[w] |= 1 << g
    words = [w for w in np.argsort(-mu) if mu[w] > 1e-12]
    allE = (1 << ng) - 1

    def T_of(E):
        clo = (1 << nb) - 1
        for g in bits(E):
            clo &= cone.masks[g]
        return clo

    def weight(mask):
        return sum(mu[w] for w in bits(mask))

    best = [0.0, None]
    INCUMBENTS.clear()
    seen = set()
    t0 = time.time()
    nodes = [0]
    stopped = [False]

    def rec(E):
        if time.time() - t0 > time_limit:
            stopped[0] = True
            return
        nodes[0] += 1
        T = T_of(E)
        if len(ALLCOLS) < 200000:
            ALLCOLS.append(T)
        val = weight(T)
        if val > best[0] + 1e-12:
            best[0], best[1] = val, (E, T)
            INCUMBENTS.append(T)
            if verbose:
                print('  best %.4f (|T| = %d) nodes %d SDPs %d %.0fs' % (val, popcount(T), nodes[0], len(cone.cache), time.time() - t0), flush=True)
        # candidates: words outside T whose addition keeps E nonzero
        cands = []
        for w in words:
            if (T >> int(w)) & 1:
                continue
            E2 = E & elig[w]
            if E2 == 0 or E2 in seen:
                continue
            cands.append((w, E2))
        # optimistic bound: everything that can still be added
        ub = val + sum(mu[w] for w, _ in cands)
        if ub <= best[0] + 1e-12:
            return
        for w, E2 in cands:
            if E2 in seen:
                continue
            seen.add(E2)
            if not cone.feasible(E2):
                continue
            rec(E2)
            if stopped[0]:
                return

    # roots: single words
    for w in words:
        E = elig[w]
        if E in seen or E == 0:
            continue
        seen.add(E)
        if cone.feasible(E):
            rec(E)
        if stopped[0]:
            break
    return best[0], best[1], nodes[0], not stopped[0]


if __name__ == '__main__':
    lib = sys.argv[1]
    idx = [int(t) for t in sys.argv[2].split(',')]
    tl = float(sys.argv[3]) if len(sys.argv) > 3 else 1200
    C = Config(alice_from(lib, idx))
    cone = PC.Cone(C, None)
    nb = len(C.words)
    mu = np.ones(nb)
    W, bt, nodes, complete = max_closed(C, cone, mu, time_limit=tl)
    print('RESULT', lib, idx, 'max single-POVM-excludable set W = %d' % round(W), 'complete' if complete else 'INCOMPLETE (time limit)',
          'nodes', nodes, 'SDPs', len(cone.cache), '-> lower bound %d/%d = %.4f' % (nb, round(W), nb / max(W, 1)) if complete else '', flush=True)
