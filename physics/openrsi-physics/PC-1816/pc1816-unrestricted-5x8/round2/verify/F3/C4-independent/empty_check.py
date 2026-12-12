#!/usr/bin/env python3
"""Cross-check of the split 30 nonempty / 69 empty: own primal feasibility of W (G free, Tr G = 1) for all 99
orbits (Clarabel; numerical).  -> data/empty_check.json"""
import json, os, sys, time
for _v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS'):
    os.environ[_v] = '1'
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
import c4lib as L
tw = json.load(open(L.FAM + '/data/wclass.json'))
specs = L.load_specs()
out = {}
for nm in sorted(tw):
    t0 = time.time()
    C = L.Conf(nm, *specs[nm]); P = L.Primal(C)
    st = P.solve()          # objective 0: feasibility
    ent = {'m': C.m, 'status': st, 'track_W_type': tw[nm]['W_type']}
    if P.g.value is not None and st in ('optimal', 'optimal_inaccurate'):
        G, res, miny, ming, tr = P.check(); ent.update({'res': res, 'minY': miny, 'minG': ming})
    ent['agree'] = (st in ('infeasible', 'infeasible_inaccurate')) == (tw[nm]['W_type'] == 'empty')
    out[nm] = ent
    print(nm, C.m, st, tw[nm]['W_type'], 'agree' if ent['agree'] else 'DISAGREE', '%.1fs' % (time.time() - t0), flush=True)
json.dump(out, open(os.path.join(HERE, 'data', 'empty_check.json'), 'w'), indent=1)
print('n', len(out), 'agree', sum(e['agree'] for e in out.values()), 'feasible', sum(e['status'] in ('optimal', 'optimal_inaccurate') for e in out.values()))
