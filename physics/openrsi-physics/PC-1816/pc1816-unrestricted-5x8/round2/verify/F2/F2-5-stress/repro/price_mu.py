#!/usr/bin/env python3
"""max mu(T) over word sets T feasible somewhere in a region (ball around I/3,
optionally intersected with polytope cuts).  Usage:
price_mu.py MU.json RADIUS [CUTS.json] [budget]"""
import json, sys, time
import numpy as np
from geom import Geometry
from oracle import RegionOracle3, CompositeOracle, hmat
import cg
from run_region import load_cuts, relevant_cuts
if __name__ == '__main__':
    g = Geometry()
    d = json.load(open(sys.argv[1]))
    mu = np.zeros(g.nw)
    for k, v in d['mu'].items():
        mu[int(k)] = v
    r = float(sys.argv[2])
    cuts = relevant_cuts(load_cuts(sys.argv[3]), np.eye(3) / 3, r) if len(sys.argv) > 3 and sys.argv[3] != 'none' else []
    budget = int(sys.argv[4]) if len(sys.argv) > 4 else 200000
    reg = RegionOracle3(g, [H for _, H in cuts], ball=r)
    ro = CompositeOracle(g, reg, [np.eye(3) / 3])
    t = time.time()
    best, bestE, U, nodes, exact = cg.price_best_first(g, mu, ro, budget)
    T = [w for w in range(g.nw) if mu[w] > 1e-12 and (g.closure(bestE) >> w) & 1] if bestE else []
    print(json.dumps({'radius': r, 'cuts': len(cuts), 'mu_sum': float(mu.sum()), 'max_weight': best, 'upper': U,
                      'exact': exact, 'bound': float(mu.sum() / max(1, U)), 'nodes': nodes,
                      'argmax_words': T, 'time': round(time.time() - t, 1)}))
