"""Shows that ratios slightly above 1 seen with coarse phi grids for SU(2)-rotated E' frames
at Delta=0 (where E' attains b5 exactly) are integration artifacts: adaptive quadrature gives 1."""
import os, sys, json
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from badset import b5, constraints, measure_meridian, measure_quad
from multi_input import Eprime, su2_top, spectrum_outside_T5
rng = np.random.default_rng(3)
rows = []
for k in [4, 5, 6, 7]:
    s = spectrum_outside_T5(k, 0.0, 1e-3)
    for rep in range(3):
        V = su2_top(Eprime(s), rng)
        G, C = constraints(V, s)
        r4 = measure_meridian(G, C, 4000) / b5(s)
        rq, err = measure_quad(G, C, pieces=512)
        rows.append({'k': k, 's': list(s), 'ratio_meridian_4000': r4, 'ratio_quad': rq / b5(s), 'quad_err': err})
        print(rows[-1])
json.dump({'rows': rows, 'max_ratio_quad': max(r['ratio_quad'] for r in rows),
           'max_ratio_meridian_4000': max(r['ratio_meridian_4000'] for r in rows)},
          open(os.path.join(HERE, 'results', 'artifact_check.json'), 'w'), indent=1)
