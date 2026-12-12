#!/usr/bin/env python3
"""C7 audit, part 10: validate the archived OLD-CODE maximum bound 13.0 for
[0,1,2,3,4,7,10] (SUMMARY_C2 e57_seven max): capture the Farley certificate
of the no-early-stop run on the archived seed-7 subsets, then re-decide every
oracle call independently and recompute W (re_oracle)."""
import json, sys, random, time
sys.path.insert(0, '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/attack/verify/C2/C7-coverage')
import numpy as np
import repro_cert as RC
import re_oracle as RO

if __name__ == '__main__':
    idx = (0, 1, 2, 3, 4, 7, 10)
    C = RC.Config(RC.alice_from('e57', idx)); nb = len(C.words); cone = RC.PC.Cone(C, None)
    rng = random.Random(7); best = 0; cert = None; tries = []
    for us in (250, 400, 700):
        U = sorted(rng.sample(range(nb), us))
        lb, lp, c = RC.sub_cg_cert(C, cone, U, nb, node_limit=200_000, max_iter=150, tl=240,
                                   stop_lb=None if us == 700 else 6.0)
        tries.append((us, float(lb)))
        if lb > best:
            best, cert = lb, c
    geo = RO.Geo(list(idx))
    dis = 0
    for E, ok in cone.cache.items():
        d = geo.dist_to_cone(E); geo.cache[E] = d
        dis += int((d < 1e-6) != ok)
    mu = np.asarray(cert['mu'])
    W2, T2, nodes = RO.bb_max(geo, mu)
    rec = {'idx': list(idx), 'tries_nostop_last': tries, 'archived': 13.0, 'n_decisions': len(cone.cache),
           'disagree': dis, 'W_archived_oracle': float(cert['W']), 'W_independent': float(W2),
           'sum_mu': float(mu.sum()), 'bound_independent': float(mu.sum() / max(1.0, W2))}
    print(json.dumps(rec), flush=True)
    json.dump(rec, open(sys.argv[1], 'w'), indent=1)
