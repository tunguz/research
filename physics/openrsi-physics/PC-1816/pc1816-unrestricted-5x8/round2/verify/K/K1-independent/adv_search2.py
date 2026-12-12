"""Second adversarial per-input search with a different optimizer (Powell) and random spectra.

Spectra: s1=1, (s2,s3) uniform with s3<=s2<=1 (both inside and outside condition (i)).
Frames: K x 3 isometries (K in {3,4,6}); starts random, or a random frame with one or two
outcomes pushed toward p_i ~ 0 (large t_i = q_i/p_i). Best frame per spectrum re-evaluated by
adaptive quadrature. Single process; wall-time capped by --seconds.
"""
import os, sys, json, time
os.environ.setdefault('OMP_NUM_THREADS', '1')
os.environ.setdefault('OPENBLAS_NUM_THREADS', '1')
os.environ.setdefault('VECLIB_MAXIMUM_THREADS', '1')
import numpy as np
from scipy.optimize import minimize
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from badset import b5, params_to_isometry, frame_vectors, constraints, measure_meridian, measure_quad

budget = float(sys.argv[1]) if len(sys.argv) > 1 else 480.0
rng = np.random.default_rng(424242)
t0 = time.time()
rows = []
out = os.path.join(HERE, 'results', 'adv_search2.json')
while time.time() - t0 < budget:
    a, b = np.sort(rng.uniform(0, 1, 2))
    s = (1.0, float(b), float(a))
    best = None
    for K in [3, 4, 6]:
        for rep in range(2):
            x0 = rng.normal(size=6 * K)
            if rep == 1:   # push one outcome toward the e3 axis (p ~ 0)
                Z = (x0[:3 * K] + 1j * x0[3 * K:]).reshape(K, 3)
                Z[0, :2] *= 1e-2
                x0 = np.concatenate([Z.real.ravel(), Z.imag.ravel()])
            f = lambda x: -measure_meridian(*constraints(frame_vectors(params_to_isometry(x, K), s), s), 800) / b5(s)
            res = minimize(f, x0, method='Powell', options={'maxfev': 4000, 'xtol': 1e-6, 'ftol': 1e-9})
            if best is None or res.fun < best[0]:
                best = (res.fun, res.x, K)
    K = best[2]
    V = frame_vectors(params_to_isometry(best[1], K), s)
    G, C = constraints(V, s)
    mq, err = measure_quad(G, C, pieces=256)
    rows.append({'s': list(s), 'in_cond_i': bool(1 < b + a), 'K': K, 'ratio_coarse': -best[0],
                 'ratio_quad': mq / b5(s), 'quad_err': err})
    print(json.dumps(rows[-1]), flush=True)
    json.dump({'rows': rows}, open(out, 'w'))
summ = {'n_spectra': len(rows), 'max_ratio_quad': max(r['ratio_quad'] for r in rows),
        'max_ratio_quad_in_i': max([r['ratio_quad'] for r in rows if r['in_cond_i']] or [None]),
        'seconds': time.time() - t0}
json.dump({'summary': summ, 'rows': rows}, open(out, 'w'), indent=1)
print(json.dumps(summ))
