#!/usr/bin/env python3
"""Admissible-region-only residual (WLOG s0 = 0 smallest, s1, s2 in [0, ln 676]) for several open
candidates of the M2 5x8 branch.  Numerical only."""
import json, math, os, sys
for _v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS'):
    os.environ[_v] = '1'
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import indep_real as R
import deep_probe as D
STATE = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round2/steered/coincident/runs/P5B8_branchC_final.json'
st = json.load(open(STATE))
L = math.log(676)
ids = [int(t) for t in sys.argv[1].split(',')]
starts = int(sys.argv[2]) if len(sys.argv) > 2 else 16
fn = os.path.join(HERE, 'adm_probe.json')
out = json.load(open(fn)) if os.path.exists(fn) else {}
for oi in ids:
    o = st['open'][oi]
    E = [tuple(map(tuple, p)) for p in o['blocked']['E']]
    C = [tuple(map(tuple, p)) for p in o['blocked']['C']]
    r = D.run_box(R.Prob(5, E, C, S=L), 0.0, L, starts, 101 + oi)
    r.update({'open_index': oi, 'E': len(E), 'C': len(C)})
    out[str(oi)] = r
    print(json.dumps(r), flush=True)
    json.dump(out, open(fn, 'w'), indent=1)
