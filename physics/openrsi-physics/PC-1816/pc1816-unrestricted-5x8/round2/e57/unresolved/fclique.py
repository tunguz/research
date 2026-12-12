#!/usr/bin/env python3
"""Pair-relaxation lower bound on the fractional POVM cover at G = I.

Every POVM-excludable word set T is pairwise compatible (no certified
incompatible pair inside it).  Hence for any mu >= 0,
    max_T mu(T) <= max { mu(K) : K a clique of the COMPATIBILITY graph },
and sum(mu) / that maximum is a valid lower bound (Farley).  We maximise
sum(mu) subject to mu(K) <= 1 for all compatibility cliques K, with mu
constant on the 28 word orbits, by cutting planes with an exact
maximum-weight-clique separation (branch and bound on bitsets).
Inputs: pairs_graph.json (incompatibility = certified by SDP certificates).
Numerical LP; the final mu can be certified exactly (pair certificates +
clique enumeration).  Usage: fclique.py [orbits(comma) | all]"""
import json
import sys
import time

import numpy as np
from scipy.optimize import linprog

import core


def max_weight_clique(adjc, verts, wt, lower=0.0, time_limit=600):
    """adjc: compatibility adjacency bitsets; verts: candidate bitset; wt: dict v->weight."""
    best = [lower, []]
    t0 = time.time()
    nodes = [0]
    order_all = sorted(core.bits(verts), key=lambda v: -wt[v])

    def bound(P):
        return sum(wt[v] for v in core.bits(P))

    def rec(C, cw, P):
        nodes[0] += 1
        if cw > best[0] + 1e-12:
            best[0], best[1] = cw, list(C)
        if not P:
            return
        if cw + bound(P) <= best[0] + 1e-12:
            return
        # branch on vertices in decreasing weight
        vs = sorted(core.bits(P), key=lambda v: -wt[v])
        rem = P
        for v in vs:
            if cw + bound(rem) <= best[0] + 1e-12:
                return
            rem &= ~(1 << v)
            rec(C + [v], cw + wt[v], rem & adjc[v])
    rec([], 0.0, verts)
    return best[0], best[1], nodes[0]


def main():
    eng = core.Engine()
    nb = eng.nb
    adj = [int(a, 16) for a in json.load(open('pairs_graph.json'))['adj']]
    ALL = (1 << nb) - 1
    adjc = [(ALL & ~adj[w]) & ~(1 << w) for w in range(nb)]
    if len(sys.argv) > 1 and sys.argv[1] != 'all':
        orbs = [int(t) for t in sys.argv[1].split(',')]
    else:
        orbs = list(range(len(eng.orbits)))
    no = len(orbs)
    sizes = np.array([len(eng.orbits[o]) for o in orbs], float)
    A, b = [], []
    for i in range(no):
        row = np.zeros(no); row[i] = 1; A.append(row); b.append(1.0)
    t0 = time.time()
    it = 0
    while True:
        res = linprog(-sizes, A_ub=np.array(A), b_ub=np.array(b), bounds=(0, None), method='highs')
        mu_o = res.x
        val = -res.fun
        wt = {}
        verts = 0
        for i, o in enumerate(orbs):
            if mu_o[i] > 1e-12:
                for w in eng.orbits[o]:
                    wt[w] = mu_o[i]
                    verts |= 1 << w
        mw, K, nodes = max_weight_clique(adjc, verts, wt)
        print('iter %d LP %.6f  support %d words  max clique weight %.6f (|K|=%d, nodes %d)  %.0fs'
              % (it, val, len(wt), mw, len(K), nodes, time.time() - t0), flush=True)
        if mw <= 1 + 1e-9:
            break
        prof = np.zeros(no)
        for w in K:
            prof[orbs.index(eng.worb[w])] += 1
        A.append(prof); b.append(1.0)
        it += 1
    bound_val = val / max(1.0, mw)
    out = {'orbits': orbs, 'mu_orbit': {str(o): float(m) for o, m in zip(orbs, mu_o)}, 'lp': float(val),
           'max_clique_weight': float(mw), 'bound': float(bound_val), 'iters': it + 1,
           'cliques': [A_row.tolist() for A_row in A[no:]]}
    json.dump(out, open('fclique_%s.json' % ('all' if len(orbs) == len(eng.orbits) else '-'.join(map(str, orbs))), 'w'), indent=1)
    print('RESULT pair-relaxation bound %.6f' % bound_val, flush=True)


if __name__ == '__main__':
    main()
