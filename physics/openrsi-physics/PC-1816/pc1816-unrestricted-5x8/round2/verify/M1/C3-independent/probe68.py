#!/usr/bin/env python3
"""Verifier C3: probe provisional block 68 (realized by num_recheck at the e^7 box boundary): is it realizable in
the admissible region g_max/g_min <= 676?  And its candidate?  Scan the box size."""
import json, os, sys, time
for _v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS'):
    os.environ[_v] = '1'
import numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import num_recheck as N
st = json.load(open(os.path.join(N.TRACK, 'state_5x8_final.json')))
k = int(sys.argv[1]) if len(sys.argv) > 1 else 68
pr = st['provisional'][k]
core = [tuple(map(tuple, e)) for e in pr['blocked']]
cand = [tuple(map(tuple, e)) for e in pr['candidate']]
canon = lambda L: {tuple(sorted(e)) for e in L}
out = {'prov': k, 'core_edges': len(core), 'cand_edges': len(cand), 'whole_candidate': canon(core) == canon(cand),
       'numcore_res2': pr.get('numcore_res2'), 'runs': []}
print(json.dumps({x: out[x] for x in ('prov', 'core_edges', 'cand_edges', 'whole_candidate', 'numcore_res2')}), flush=True)
for lab, E in (('core', core), ('candidate', cand)):
    for rmax in (676.0, 1096.6331584, 3000.0, 1e5):
        t = time.time()
        ok, best = N.test(E, 48, 300001, np.log(rmax) / 2)
        rec = {'set': lab, 'rmax': rmax, 'realizable': ok, 'best_maxres': best[0], 'ratio_at_best': best[3],
               'start': best[4], 'seconds': round(time.time() - t, 1)}
        out['runs'].append(rec)
        print(json.dumps(rec), flush=True)
json.dump(out, open(os.path.join(N.OUT, f'probe_prov{k}.json'), 'w'), indent=1)
