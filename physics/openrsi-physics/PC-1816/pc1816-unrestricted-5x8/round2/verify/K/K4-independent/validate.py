#!/usr/bin/env python3
"""Validate the latitude integrator: extremal frames, convergence in nG, scipy.quad cross-check,
Monte Carlo from the raw definition r = |e^dag v|^2/|v|^2, and cap-vs-direct classification."""
import os, json, time
os.environ.setdefault('OMP_NUM_THREADS', '1')
import numpy as np
from scipy.integrate import quad
import k4lib as L

HERE = os.path.dirname(os.path.abspath(__file__))
rng = np.random.default_rng(9137)
out = {}
# 1. extremal frames
rec = []
for s in ([1, 1, 0.05], [1, 0.9, 0.1], [1, 0.7, 0.05], [1, 17/19, 2/19], [1, 1, 0.3]):
    s = np.array(s, float)
    rE = L.ratio(L.frame_E(s), 'symH', s, 48)
    rEp_asymF = L.ratio(L.frame_Ep(s), 'asymF', s, 48)
    rEp_pdF = L.ratio(L.frame_Ep(s), 'pdF', s, 48)
    rec.append(dict(s=list(s), E_symH=rE, Ep_asymF=rEp_asymF, Ep_pdF=rEp_pdF,
                    E_resolves=bool(L.resolves(L.frame_E(s), s)), Ep_resolves=bool(L.resolves(L.frame_Ep(s), s))))
    print(rec[-1])
out['extremal'] = rec
# 2. caps classification == direct definition
mism = 0; tot = 0
for it in range(200):
    s = np.array([1, rng.uniform(0.3, 1), 0]); s[2] = rng.uniform(0.003, s[1])
    V = L.genuine_frame(int(rng.integers(3, 8)), s, rng) if it % 2 else L.relaxed_frame(int(rng.integers(2, 7)), s, rng)
    for rule in L.RULES:
        n = L.uniform_points(2000, L.is_hemi(rule), rng)
        th0, th1 = L.theta_coeffs(rule, s)
        bad_direct = np.all(L.r_direct(V, n) <= (th0 - th1 * n[:, 2])[:, None], axis=1)
        K, a = L.caps(V, rule, s)
        bad_caps = np.all(n @ K.T <= a[None, :], axis=1)
        mism += int(np.sum(bad_direct != bad_caps)); tot += len(n)
print('classification mismatches', mism, 'of', tot)
out['classification'] = dict(mismatches=mism, points=tot)
# 3. convergence nG, quad cross-check, MC
rows = []
t0 = time.time()
for it in range(40):
    s = np.array([1, rng.uniform(0.3, 1), 0]); s[2] = 10 ** rng.uniform(-2.5, np.log10(s[1]))
    if it % 4 == 0: s[1] = 1.0
    V = L.genuine_frame(int(rng.integers(3, 8)), s, rng) if it % 2 else L.relaxed_frame(int(rng.integers(2, 7)), s, rng)
    rule = L.RULES[it % 6]
    m24 = L.bad_measure(V, rule, s, 24)
    m64 = L.bad_measure(V, rule, s, 64)
    K, a = L.caps(V, rule, s)
    hemi = L.is_hemi(rule)
    zlo = 0.0 if hemi else -1.0
    bps = L.breakpoints(K, a, zlo)
    f = lambda z: float(L._bad_len(np.array([z]), K, a)[0])
    Aq = 0.0
    for za, zb in zip(bps[:-1], bps[1:]):
        if zb - za > 1e-15:
            Aq += quad(f, za, zb, limit=200, epsabs=1e-13, epsrel=1e-12)[0]
    mq = Aq / (2 * np.pi if hemi else 4 * np.pi)
    mc, se = L.bad_measure_mc(V, rule, s, 400000, rng)
    rows.append(dict(rule=rule, s=list(s), N=len(V), m24=m24, m64=m64, quad=mq, mc=mc, mc_se=se,
                     d_nG=abs(m24 - m64), d_quad=abs(m64 - mq), z_mc=(mc - m64) / max(se, 1e-12)))
    print(rows[-1])
out['convergence'] = rows
out['max_d_nG'] = max(r['d_nG'] for r in rows)
out['max_d_quad'] = max(r['d_quad'] for r in rows)
out['max_abs_z_mc'] = max(abs(r['z_mc']) for r in rows if r['mc_se'] > 0)
# 4. timing
t1 = time.time()
for it in range(200):
    s = np.array([1, 0.9, 0.1]); V = L.relaxed_frame(6, s, rng)
    L.bad_measure(V, 'pdF', s, 24)
out['ms_per_eval_K6'] = (time.time() - t1) / 200 * 1000
print({k: out[k] for k in ('max_d_nG', 'max_d_quad', 'max_abs_z_mc', 'ms_per_eval_K6')})
json.dump(out, open(os.path.join(HERE, 'validate.json'), 'w'), indent=1, default=float)
