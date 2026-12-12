#!/usr/bin/env python3
"""K3 scope test (NUMERICAL search; positives are re-verified exactly in exact_escape.py).

The covering constructions of claim K3 defeat every common ray of the proof's family e(n) = (c(n), 0), i.e. rays in
the span of the two top Schmidt vectors.  Question tested here: do they also defeat common rays e in C^3 with an
e3-component?  Two rules, both valid for ANY unit e by the two-vector lemma:
  'half'   : every input of both parties needs an outcome with r_v(e) > 1/2                    (threshold-1/2 rule)
  'auto'   : the inputs of party P need r_v(e) > 1 - e^dag D e / T, the other party gets its automatic
             guarantee max_v r_v(e) >= e^dag D e / T (weighted average)       (natural extension of rule 4c/4d)
For e = (c(n), 0) at s1 = s2 these are exactly the claim's thresholds 1/2 and 1 - s2/T.
Configurations (as in the claim / test_bounds.py part D): K rotated symmetric frames at s = (1, 1, s3), zone axes
u_j = (cos(j pi/K), sin(j pi/K), 0); rows (c(+-u_j)/sqrt2, +-sqrt(s3)/2).
For each K and each factor f (s3/s1 = f x covering threshold) we maximise the margin
   M(e) = min_j max_v r_v(e) - theta(e)
over unit e in C^3 (multi-start Nelder-Mead, starts near the worst equator point and random), and also over the
restricted family e3 = 0 as a control (must be <= 0 for f >= 1).  M > 0 means a common ray escapes the covering.
Writes results/general_ray.json.
"""
import json
import os
import sys
import time

import numpy as np
from scipy.optimize import minimize

HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(HERE, 'results', 'general_ray.json')


def qubit_ray(n):
    th = np.arccos(np.clip(n[2], -1, 1))
    ph = np.arctan2(n[1], n[0])
    return np.array([np.cos(th / 2), np.exp(1j * ph) * np.sin(th / 2)])


def sym_frame(ang, s3):
    rows = []
    for sg in (1, -1):
        for tu in (1, -1):
            rows.append([0.5, sg * 0.5 * np.exp(1j * ang), tu * np.sqrt(s3) / 2])
    return np.array(rows, dtype=complex)


def config(K, s3):
    return [sym_frame(j * np.pi / K, s3) for j in range(K)]


def margin(e, frames, rule, s3):
    e = e / np.linalg.norm(e)
    D = np.array([1.0, 1.0, s3])
    T = D.sum()
    eDe = float(np.real(np.sum(D * np.abs(e) ** 2)))
    th = 0.5 if rule == 'half' else 1 - eDe / T
    best = np.inf
    for F in frames:
        r = np.abs(F @ e.conj()) ** 2 / np.sum(np.abs(F) ** 2, axis=1)
        best = min(best, r.max())
    return best - th


def x2e(x, restricted):
    if restricted:
        return np.array([x[0] + 1j * x[1], x[2] + 1j * x[3], 0.0])
    return np.array([x[0] + 1j * x[1], x[2] + 1j * x[3], x[4] + 1j * x[5]])


def maximise(frames, rule, s3, K, rng, restricted, nstart=40):
    dim = 4 if restricted else 6
    best, beste = -np.inf, None
    phs = np.pi / 2 + np.pi / (2 * K)
    nstar = np.array([np.cos(phs), np.sin(phs), 0.0])
    c = qubit_ray(nstar)
    for it in range(nstart):
        if it < nstart // 2:
            e0 = np.array([c[0], c[1], 0.0], dtype=complex)
            if not restricted:
                e0[2] = (0.02 + 0.3 * rng.random()) * np.exp(2j * np.pi * rng.random())
            e0 = e0 + 0.05 * (rng.normal(size=3) + 1j * rng.normal(size=3)) * (np.array([1, 1, 0 if restricted else 1]))
        else:
            e0 = rng.normal(size=3) + 1j * rng.normal(size=3)
            if restricted:
                e0[2] = 0
        x0 = np.concatenate([[e0[0].real, e0[0].imag, e0[1].real, e0[1].imag]] +
                            ([] if restricted else [[e0[2].real, e0[2].imag]]))
        f = lambda x: -margin(x2e(x, restricted), frames, rule, s3)
        o = minimize(f, x0, method='Nelder-Mead', options=dict(maxiter=4000, xatol=1e-10, fatol=1e-13))
        o = minimize(f, o.x, method='Nelder-Mead', options=dict(maxiter=4000, xatol=1e-12, fatol=1e-15))
        if -o.fun > best:
            best, beste = -o.fun, x2e(o.x, restricted)
    beste = beste / np.linalg.norm(beste)
    return best, beste


def covering_threshold(rule, K):
    return 2 * np.sin(np.pi / (2 * K)) if rule == 'half' else np.sin(np.pi / (2 * K))


def bisect_general(rule, K, rng, lo, hi, iters=14):
    """largest s3/s1 (between lo and hi) at which a general ray still escapes (numerical)."""
    for _ in range(iters):
        mid = (lo + hi) / 2
        m, _ = maximise(config(K, mid), rule, mid, K, rng, False, nstart=24)
        if m > 1e-9:
            lo = mid
        else:
            hi = mid
    return lo, hi


def main():
    quick = len(sys.argv) > 1 and sys.argv[1] == 'quick'
    rng = np.random.default_rng(31337)
    t0 = time.time()
    out = dict(records=[], thresholds=[])
    cases = [('half', 4), ('half', 8), ('half', 13), ('auto', 3), ('auto', 4), ('auto', 5), ('auto', 6)]
    factors = (1.0, 1.001, 1.01, 1.05, 1.2)
    for rule, K in cases:
        thr = covering_threshold(rule, K)
        for f in factors:
            s3 = thr * f
            if s3 > 1:
                continue
            fr = config(K, s3)
            mres, _ = maximise(fr, rule, s3, K, rng, True, nstart=16)
            mgen, e = maximise(fr, rule, s3, K, rng, False, nstart=24 if quick else 40)
            rec = dict(rule=rule, K=K, factor=f, s3_over_s1=s3, covering_threshold=thr,
                       best_margin_restricted_e3_0=mres, best_margin_general=mgen,
                       escapes=bool(mgen > 1e-9), e=[[z.real, z.imag] for z in e], abs_e3=float(abs(e[2])))
            out['records'].append(rec)
            print(json.dumps({k: v for k, v in rec.items() if k != 'e'}), flush=True)
            json.dump(out, open(OUT, 'w'), indent=1)
        # where does the general-ray escape stop for this configuration?
        hi = 1.0
        mtop, _ = maximise(config(K, hi), rule, hi, K, rng, False, nstart=24)
        if mtop > 1e-9:
            out['thresholds'].append(dict(rule=rule, K=K, covering_threshold=thr, general_escape_up_to='>= 1 (s3=s1)',
                                          margin_at_s3_eq_s1=mtop))
        else:
            lo, hi2 = bisect_general(rule, K, rng, thr, hi, iters=8 if quick else 12)
            out['thresholds'].append(dict(rule=rule, K=K, covering_threshold=thr, general_escape_lo=lo,
                                          general_escape_hi=hi2, ratio_to_covering=lo / thr,
                                          margin_at_s3_eq_s1=mtop))
        print('THR', json.dumps(out['thresholds'][-1]), flush=True)
        json.dump(out, open(OUT, 'w'), indent=1)
    out['seconds'] = time.time() - t0
    json.dump(out, open(OUT, 'w'), indent=1)


if __name__ == '__main__':
    main()
