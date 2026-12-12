#!/usr/bin/env python3
"""Positive control with a PLANTED exceedance: same parametrisation/smoothing/optimiser as search2.py,
but the bad set is measured on the FULL sphere: B_f = {n in S^2 : n.a_k <= q_k for all k}.
Reference value = full-sphere measure of the extremal frame's bad set = (r/s1)/2.
Known better configuration: a = (s1 z, -s2 z), q = (0, r): B_f = {-r/s2 <= z <= 0}, ratio s1/s2 > 1.
The control passes if the optimiser, started at random (and near the extremal frame), finds ratio >= s1/s2 - 0.01.
Writes results/control_full.json."""
import json, os, time
import numpy as np
from scipy.optimize import minimize
import badset as bs
HERE = os.path.dirname(os.path.abspath(__file__))

def sphere_grid(N, rotate=0.0):
    k = np.arange(N); z = -1 + (2 * k + 1) / N; ga = np.pi * (3 - np.sqrt(5)); ph = rotate + ga * k
    rr = np.sqrt(1 - z ** 2); return np.stack([rr * np.cos(ph), rr * np.sin(ph), z], axis=1)

def smooth(x, K, s, G, tau):
    a, q = bs.config_from_x(x, K, s)
    m = (((G @ a.T) - q[None, :]) / (np.linalg.norm(a, axis=1) + q)[None, :]).max(axis=1)
    return -float(np.mean(1.0 / (1.0 + np.exp(np.clip(m / tau, -50, 50)))))

def main():
    G = sphere_grid(12000, 0.41); Gf = sphere_grid(400000)
    rng = np.random.default_rng(5)
    out = []
    t0 = time.time()
    for s in ([1.0, 0.3, 0.05], [1.0, 0.6, 0.05]):
        s = np.array(s); ref = (s[2] / s[0]) / 2
        ext = bs.bad_measure_grid(*bs.extremal(s), Gf) / ref
        planted = bs.bad_measure_grid(np.array([[0, 0, s[0]], [0, 0, -s[1]]]), np.array([0.0, s[2]]), Gf) / ref
        res = []
        for i in range(12):
            K = (3, 4, 6)[i % 3]
            if i % 2 == 1:
                Zr = np.zeros((K, 2)); Zr[0, 0] = Zr[1, 1] = 1.0; tt = np.full(K, -6.0); tt[0] = 6.0
                x = np.concatenate([Zr.ravel(), np.zeros(2 * K), tt]) + 0.3 * rng.normal(size=5 * K); st = 'seeded-at-extremal'
            else:
                x = rng.normal(size=5 * K) * rng.uniform(0.5, 2.0); st = 'random'
            for tau in (0.05, 0.01, 0.002):
                x = minimize(smooth, x, args=(K, s, G, tau), method='Powell', options=dict(maxfev=3000, xtol=1e-6, ftol=1e-9)).x
            a, q = bs.config_from_x(x, K, s)
            res.append(dict(K=K, start=st, ratio=bs.bad_measure_grid(a, q, Gf) / ref))
        rec = dict(s=s.tolist(), extremal_ratio=ext, planted_ratio_s1_over_s2=planted,
                   best_found=max(d['ratio'] for d in res),
                   n_reaching_planted=int(sum(d['ratio'] >= planted - 0.01 for d in res)), n=len(res),
                   n_random_reaching=int(sum(d['ratio'] >= planted - 0.01 for d in res if d['start'] == 'random')),
                   runs=res, seconds=time.time() - t0)
        print({k: v for k, v in rec.items() if k != 'runs'}, flush=True); out.append(rec)
        json.dump(out, open(os.path.join(HERE, 'results', 'control_full.json'), 'w'), indent=1)

if __name__ == '__main__':
    main()
