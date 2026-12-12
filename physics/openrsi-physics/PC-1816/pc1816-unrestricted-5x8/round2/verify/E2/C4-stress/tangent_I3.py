#!/usr/bin/env python3
"""Verifier C4-stress: first-order rigidity test (see ambig_probe.py, mode
'tangent') for E2's 10 W={I/3} orbits and the 2 ambiguous ones.  T = {0}
(all 16 directional maxima ~ 0, scale-free problem with box |X_j| <= 1)
implies W = {I/3}.  Numerical.  Usage: tangent_I3.py OUT.json"""
import json, os, sys, time
for v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS'):
    os.environ[v] = '1'
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import indep_lib as L
import ambig_probe as AP
E2 = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round2/e57/seven/'
R = json.load(open(E2 + 'results.json'))
idxs = [tuple(i) for i in R['W_equal_I3']] + [tuple(x[0]) for x in R['W_ambiguous_1e-5']]
rays, bases = L.load_library()
orc = L.Oracle(rays)
Ds = L.gellmann()
res = {}
for idx in idxs:
    t0 = time.time()
    ms = L.minimal_raysets([bases[b] for b in idx])
    vals = []
    for k, D0 in enumerate(Ds):
        for sg in (1, -1):
            v, X, st = AP.build(orc, ms, sg * D0, 'tangent', 1e-9)
            vals.append({'k': k, 'sign': sg, 'val': v, 'status': st})
    res[str(list(idx))] = {'tangent_max': max(d['val'] for d in vals), 'dirs': vals, 'time': time.time() - t0,
                           'E2_label': 'I3' if list(idx) in R['W_equal_I3'] else 'ambiguous'}
    print(idx, res[str(list(idx))]['E2_label'], 'tangent_max %.3e' % res[str(list(idx))]['tangent_max'],
          sorted(set(d['status'] for d in vals)), '%.0fs' % (time.time() - t0), flush=True)
    json.dump(res, open(sys.argv[1], 'w'), indent=1)
