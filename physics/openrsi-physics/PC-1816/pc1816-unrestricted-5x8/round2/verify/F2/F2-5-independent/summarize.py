"""Collect the independent checks into results.json (machine-readable summary)."""
import glob
import json
import os

H = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round2/verify/F2/F2-5-independent'
out = {'claim': 'F2-5', 'kind': 'numerical', 'method': 'own geometry (igeom.py, rebuilt from the definition, ray order matched '
       'to cfg_queue1.json), own cvxpy/Clarabel region oracle with Hermitian-PSD plane blocks and a distance-to-I/3 objective, '
       'own branch-and-bound pricing (iprice.py), own pair/clique check (ipairs.py), own I/3 cover ILP (icover_I.py), '
       'explicit witnesses re-verified in numpy with two solvers (iwitness.py). Track scripts were only read, never run or imported.',
       'checks': {}}
for f in sorted(glob.glob(os.path.join(H, 'out', '*.json'))):
    try:
        d = json.load(open(f))
    except Exception as e:
        d = {'error': str(e)}
    if isinstance(d, dict) and 'cover_sets' in d:
        d = {k: v for k, v in d.items() if k != 'cover_sets'}
    if isinstance(d, dict) and 'hist' in d:
        d = {'best_lb': d.get('best_lb'), 'hist': [{k: v for k, v in r.items() if k != 'mu'} for r in d['hist']],
             'note': 'per-iteration weights stripped here; best weights of iteration 2 in out/mu_cg_whole_best.json'}
    out['checks'][os.path.basename(f)] = d
notes = json.load(open(os.path.join(H, 'notes.json'))) if os.path.exists(os.path.join(H, 'notes.json')) else {}
out.update(notes)
json.dump(out, open(os.path.join(H, 'results.json'), 'w'), indent=1)
print('wrote results.json with', len(out['checks']), 'checks')
