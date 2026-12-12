"""Seeded extension of cg_sub: W0 = orbits {0,2,4,5,6} plus further orbits.
Seeds: the converged columns of the W0 run (as global masks) and, for each
new orbit O, the maximal excludable set found by best-first pricing with
mu = 1_O (all 36 images).  Numerical.
Usage: cg_sub2.py OUT.json neworbits(comma) [minutes]"""
import json, sys, time
import numpy as np
import core, cg_sub
eng = core.Engine()
new = [int(t) for t in sys.argv[2].split(',')]
minutes = float(sys.argv[3]) if len(sys.argv) > 3 else 45
old = [0, 2, 4, 5, 6]
d = json.load(open('cg_sub_02456.json'))
W0 = sorted(w for o in old for w in eng.orbits[o])
seed = []
for h in d['cols']:
    m = int(h, 16)
    g = 0
    for i in core.bits(m):
        g |= 1 << W0[i]
    seed.append(g)
for o in new:
    mu = np.zeros(eng.nb); mu[eng.orbits[o]] = 1
    r = eng.price(mu, 0.5, ncols=5, time_limit=300)
    for (k, T, E, st) in r['found']:
        Tf = eng.T_of(E)
        for p in eng.wperms:
            seed.append(eng.apply_wperm(Tf, p))
    print('seed orbit', o, 'max', r['max'], 'found', len(r['found']), flush=True)
cg_sub.run(sys.argv[1], old + new, minutes, 300, init_global=seed)
