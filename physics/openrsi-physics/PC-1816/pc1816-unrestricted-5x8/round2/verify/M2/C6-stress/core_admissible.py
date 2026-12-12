#!/usr/bin/env python3
"""Exact cores 557 and 771 (tiny residual at interior s in the |s|<=7 box): residual in the admissible
region only (WLOG s0 = 0 smallest, s1, s2 in [0, ln 676]) and with s FIXED at the interior point found
(vectors only), to see whether the small residual is a stalled descent toward the degenerate boundary.
Numerical only."""
import json, math, os, sys
for _v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS'):
    os.environ[_v] = '1'
import numpy as np
from scipy.optimize import least_squares
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import indep_real as R
import deep_probe as D
STATE = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round2/steered/coincident/runs/P5B8_branchC_final.json'
st = json.load(open(STATE))
out = {}
L = math.log(676)
for k, sfix in ((557, (-2.7595301185783794, 6.438128306451838)), (771, (-4.402702493487047, 5.716483515572044))):
    c = st['cores'][k]
    E = [tuple(map(tuple, p)) for p in c['E']]
    C = [tuple(map(tuple, p)) for p in c['C']]
    pb = R.Prob(5, E, C, S=L)
    adm = D.run_box(pb, 0.0, L, 16, 5 + k)
    # fixed-s runs: bounds pinned
    pb7 = R.Prob(5, E, C, S=7.0)
    fx = D.run_box(pb7, np.array(sfix) - 1e-12, np.array(sfix) + 1e-12, 16, 9 + k, max_nfev=8000)
    big = D.run_box(R.Prob(5, E, C, S=12.0), -12.0, 12.0, 12, 13 + k)
    out[str(k)] = {'admissible': adm, 'fixed_interior_s': {'s': list(sfix), **fx}, 'box12': big}
    print(k, json.dumps(out[str(k)]), flush=True)
json.dump(out, open(os.path.join(HERE, 'core_admissible.json'), 'w'), indent=1)
