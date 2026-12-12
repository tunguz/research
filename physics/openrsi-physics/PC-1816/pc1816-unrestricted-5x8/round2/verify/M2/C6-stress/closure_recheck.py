#!/usr/bin/env python3
"""Re-run the track's metric-power closure (cclosure.certify_comb, power limit 4, read-only import) on a
sample of open candidates (minimized E, C plus all non-coincidences N) to confirm they resist it, and on
a sample of exact cores to confirm they are refuted.  Records results as JSON."""
import json, os, random, sys
for _v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS'):
    os.environ[_v] = '1'
M2 = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round2/steered/coincident'
sys.path.insert(0, M2)
import cclosure as CC
st = json.load(open(os.path.join(M2, 'runs/P5B8_branchC_final.json')))
rnd = random.Random(11)
T = lambda L: [tuple(map(tuple, p)) for p in L]
opens = rnd.sample(range(len(st['open'])), 12)
res = {'open_resist': [], 'core_refuted': []}
for oi in opens:
    b = st['open'][oi]['blocked']
    cert, used = CC.certify_comb(5, T(b['E']), T(b['C']), T(b['N']), 4)
    res['open_resist'].append({'open_index': oi, 'refuted': cert is not None})
cores = rnd.sample(range(len(st['cores'])), 12)
for k in cores:
    c = st['cores'][k]
    cert, used = CC.certify_comb(5, T(c['E']), T(c['C']), T(c['N']), 4)
    res['core_refuted'].append({'core': k, 'refuted': cert is not None})
res['summary'] = {'open_sampled': len(opens), 'open_refuted_by_closure': sum(r['refuted'] for r in res['open_resist']),
                  'cores_sampled': len(cores), 'cores_refuted': sum(r['refuted'] for r in res['core_refuted'])}
json.dump(res, open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'closure_recheck.json'), 'w'), indent=1)
print(json.dumps(res['summary']))
