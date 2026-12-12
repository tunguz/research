"""High-precision re-evaluation (adaptive quadrature in phi, exact roots in z) of the best
adversarial frames from adv_search.py, to make sure ratios near 1 do not exceed 1.
At Delta=0 the bound is attained (frame E'), so ratios of 1 - O(1e-6) are expected there.
"""
import os, sys, json
os.environ.setdefault('OMP_NUM_THREADS', '1')
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from badset import b5, constraints, measure_quad, measure_meridian

res = json.load(open(os.path.join(HERE, 'results', 'adv_search.json')))['results']
rows = []
for r in sorted(res, key=lambda r: -r['ratio_fine']):
    if r['ratio_fine'] < 0.95 and len(rows) >= 12:
        continue
    V = np.array(r['frame_real']) + 1j * np.array(r['frame_imag'])
    s = tuple(r['s'])
    G, C = constraints(V, s)
    mq, err = measure_quad(G, C, pieces=512)
    mm = measure_meridian(G, C, 200000)
    row = {'spectrum': r['spectrum'], 'K': r['K'], 'b5': b5(s), 'mu_quad': mq, 'quad_err_est': err,
           'mu_meridian_200k': mm, 'ratio_quad_minus_1': mq / b5(s) - 1, 'ratio_mer200k_minus_1': mm / b5(s) - 1}
    rows.append(row)
    print(json.dumps(row), flush=True)
summ = {'n': len(rows), 'max_ratio_quad_minus_1': max(x['ratio_quad_minus_1'] for x in rows),
        'max_ratio_mer200k_minus_1': max(x['ratio_mer200k_minus_1'] for x in rows)}
json.dump({'summary': summ, 'rows': rows}, open(os.path.join(HERE, 'results', 'precise_recheck.json'), 'w'), indent=1)
print(json.dumps(summ, indent=1))
