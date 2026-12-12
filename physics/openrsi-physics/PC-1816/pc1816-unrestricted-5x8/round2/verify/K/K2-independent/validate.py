"""Validation of badset.py (independent integrator) before the adversarial search."""
import json, os, time
import numpy as np
from badset import *

HERE = os.path.dirname(os.path.abspath(__file__))
rng = np.random.default_rng(20261207)
out = {}
# 1) frames resolve D, overlap identity
errs_D, errs_ov = [], []
for trial in range(50):
    K = rng.integers(3, 9)
    s = np.sort(rng.random(3))[::-1]; s = s / s[0]
    v = frame_from_x(rng.normal(size=6 * K), K, s)
    errs_D.append(np.abs(sum(np.outer(vi, vi.conj()) for vi in v) - np.diag(s)).max())
    p, q, P = frame_stats(v)
    for _ in range(5):
        n = rng.normal(size=3); n /= np.linalg.norm(n)
        cvec = ray(n)
        direct = np.abs(v[:, :2] @ cvec.conj()) ** 2
        errs_ov.append(np.abs(direct - (p + P @ n) / 2).max())
out['max_err_resolve_D'] = float(max(errs_D))
out['max_err_overlap_identity'] = float(max(errs_ov))
print(out)
# 2) E frame: mu_H = s3/s1
Erows = []
for s in [(1, 1, 0.05), (1, 0.9, 0.105), (1, 0.6, 0.45), (1, 0.3, 0.2), (1, 1, 1)]:
    s = np.array(s, float)
    p, q, P = frame_stats(E_frame(s))
    g = mu_H_gl(q, P); qd, qe = mu_H_quad(q, P)
    Erows.append({'s': s.tolist(), 'gl': g, 'quad': qd, 'quad_err': qe, 'target': s[2] / s[0]})
    print(Erows[-1])
out['E_frame'] = Erows
# 3) random frames: GL vs quad vs MC
rows = []
t0 = time.time()
for trial in range(12):
    K = int(rng.integers(3, 9))
    s = np.array([1.0, rng.uniform(0.5, 1), rng.uniform(0.02, 0.5)]); s[1:] = np.sort(s[1:])[::-1]
    v = frame_from_x(rng.normal(size=6 * K), K, s)
    p, q, P = frame_stats(v)
    g = mu_H_gl(q, P); qd, qe = mu_H_quad(q, P); mc = mu_H_mc(q, P, 2_000_000, rng)
    rows.append({'K': K, 's': s.tolist(), 'gl': g, 'quad': qd, 'mc': mc, 'mc_se': float(np.sqrt(max(mc*(1-mc),1e-12)/2e6)),
                 'ratio': qd / (s[2] / s[0])})
    print(rows[-1])
out['random_cross'] = rows
out['max_abs_gl_minus_quad'] = float(max(abs(r['gl'] - r['quad']) for r in rows))
out['max_abs_mc_minus_quad_in_se'] = float(max(abs(r['mc'] - r['quad']) / r['mc_se'] for r in rows))
# timing
K = 8; s = np.array([1, 0.9, 0.1]); x = rng.normal(size=6 * K)
t0 = time.time()
for _ in range(200):
    v = frame_from_x(x, K, s); p, q, P = frame_stats(v); mu_H_gl(q, P)
out['sec_per_eval_K8'] = (time.time() - t0) / 200
print('timing', out['sec_per_eval_K8'])
json.dump(out, open(os.path.join(HERE, 'results', 'validate.json'), 'w'), indent=1)
