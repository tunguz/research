#!/usr/bin/env python3
"""K3 independent NUMERICAL re-check of the meridian coverings (different method from the track:
uniform random points with a different RNG + Nelder-Mead maximisation of the good-margin, overlaps
computed directly from explicit SU(2)-rotated complex frames; the track used Fibonacci grids and the
Bloch formula).

F(n) = min_j max_i r_ji(n) - theta : n is good for all P-inputs iff F(n) > 0; the bands cover iff max F <= 0.
asym rule (k copies of rotated symmetric E', S^2):  analytic max F = (s sin(pi/2k) - s3)/(2s+s3)
threshold 1/2 (m copies, hemisphere):               analytic max F = (2 s sin(pi/2m) - s3)/(2(2s+s3))
Side check: m (even) rotated copies of the PROJECTIVE frame E (one-sided zones) at theta=1/2.
Writes results/covering_numeric.json.
"""
import json
import os
import sys
import time

import numpy as np
from scipy.optimize import minimize

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import frames_np as F  # noqa: E402

HERE = os.path.dirname(os.path.abspath(__file__))
OUT = os.path.join(HERE, 'results', 'covering_numeric.json')


def nvec(psi, phi):
    return np.stack([np.sin(psi) * np.cos(phi), np.sin(psi) * np.sin(phi), np.cos(psi)], axis=-1)


def Fvals(frames, theta, n):
    E = F.rays_top(n)
    out = None
    for V in frames:
        m = F.ratios(V, E).max(axis=1)
        out = m if out is None else np.minimum(out, m)
    return out - theta


def maxF(frames, theta, hemi, rng, N=300000, nstart=25):
    pts = F.unit_sphere(N, rng, hemi)
    vals = Fvals(frames, theta, pts)
    best = float(vals.max())
    idx = np.argsort(vals)[-nstart:]
    for i in idx:
        p = pts[i]
        x0 = np.array([np.arccos(np.clip(p[2], -1, 1)), np.arctan2(p[1], p[0])])

        def f(x):
            psi = x[0]
            if hemi:
                psi = min(abs(psi), np.pi / 2)    # stay in the closed north hemisphere
            return -Fvals(frames, theta, nvec(np.array([psi]), np.array([x[1]])))[0]
        r = minimize(f, x0, method='Nelder-Mead', options=dict(xatol=1e-12, fatol=1e-15, maxiter=4000))
        best = max(best, -r.fun)
    return best


def main():
    t0 = time.time()
    rng = np.random.default_rng(91357)
    out = {'asym_k_copies': [], 'half_m_copies': [], 'single_copy_measures': [], 'good_set_measures': [],
           'side_projective_E_half': []}
    s = 1.0
    # ---------------- asym rule, k copies of rotated symmetric E'
    for k in (2, 3, 4, 5, 6, 8, 11):
        thr = np.sin(np.pi / (2 * k))
        for f in (1.01, 1.001, 0.999, 0.95):
            s3 = thr * f
            frames = [F.rotate(F.sym_Ep(s, s3), j * np.pi / k) for j in range(k)]
            assert all(F.check_resolves(V, s, s3) for V in frames)
            theta = (s + s3) / (2 * s + s3)
            mF = maxF(frames, theta, False, rng)
            an = (s * thr - s3) / (2 * s + s3)
            # explicit point
            npt = np.array([[-np.sin(np.pi / (2 * k)), np.cos(np.pi / (2 * k)), 0.0]])
            Fpt = float(Fvals(frames, theta, npt)[0])
            out['asym_k_copies'].append(dict(k=k, factor=f, s3_over_s=s3, covering_threshold=thr, maxF_numeric=mF,
                                             maxF_analytic=an, abs_err=abs(mF - an), covered=bool(mF <= 1e-12),
                                             F_at_explicit_point=Fpt))
            print('asym', out['asym_k_copies'][-1], flush=True)
    # ---------------- threshold 1/2, m copies on the hemisphere
    for m in (4, 8, 10, 13, 15, 26):
        thr = 2 * np.sin(np.pi / (2 * m))
        for f in (1.01, 1.001, 0.999, 0.95):
            s3 = thr * f
            frames = [F.rotate(F.sym_Ep(s, s3), j * np.pi / m) for j in range(m)]
            mF = maxF(frames, 0.5, True, rng)
            an = (2 * s * np.sin(np.pi / (2 * m)) - s3) / (2 * (2 * s + s3))
            out['half_m_copies'].append(dict(m=m, factor=f, s3_over_s=s3, covering_threshold=thr, maxF_numeric=mF,
                                             maxF_analytic=an, abs_err=abs(mF - an), covered=bool(mF <= 1e-12)))
            print('half', out['half_m_copies'][-1], flush=True)
    # ---------------- single-copy bad-set measures (Monte Carlo, 2e6 points)
    P = F.unit_sphere(2000000, rng, False)
    PH = F.unit_sphere(2000000, rng, True)
    for s3 in (0.2, 0.3, 0.5, 0.7, 0.9):
        V = F.rotate(F.sym_Ep(s, s3), 0.7)
        theta = (s + s3) / (2 * s + s3)
        mu_asym = float(np.mean(F.ratios(V, F.rays_top(P)).max(axis=1) <= theta))
        mu_half_H = float(np.mean(F.ratios(V, F.rays_top(PH)).max(axis=1) <= 0.5))
        Vp = F.proj_Ep(s, s3)
        mu_Ep = float(np.mean(F.ratios(Vp, F.rays_top(P)).max(axis=1) <= theta))
        Ep_pred = s3 / s if s3 / s <= (np.sqrt(5) - 1) / 2 else (1 + s3) / (2 + s3)
        out['single_copy_measures'].append(dict(s3_over_s=s3, symEp_asym_MC=mu_asym, symEp_asym_pred=s3 / s,
                                                symEp_half_H_MC=mu_half_H, symEp_half_H_pred=s3 / (2 * s),
                                                Ep_asym_MC=mu_Ep, Ep_asym_pred=Ep_pred, bound=s3 / s))
        print('single', out['single_copy_measures'][-1], flush=True)
    # ---------------- good-set measure at 0.95 x threshold (compare with track grid counts)
    track = {('half', 4): 2227 / 200000, ('half', 8): 2138 / 200000, ('half', 13): 2118 / 200000,
             ('half', 15): 2109 / 200000, ('asym', 3): 4633 / 400000, ('asym', 4): 4432 / 400000,
             ('asym', 5): 4352 / 400000, ('asym', 6): 4325 / 400000}
    for (rule, kk), tv in track.items():
        if rule == 'half':
            s3 = 0.95 * 2 * np.sin(np.pi / (2 * kk))
            frames = [F.rotate(F.sym_Ep(s, s3), j * np.pi / kk) for j in range(kk)]
            mu = float(np.mean(Fvals(frames, 0.5, PH) > 0))
        else:
            s3 = 0.95 * np.sin(np.pi / (2 * kk))
            frames = [F.rotate(F.sym_Ep(s, s3), j * np.pi / kk) for j in range(kk)]
            mu = float(np.mean(Fvals(frames, (s + s3) / (2 * s + s3), P) > 0))
        out['good_set_measures'].append(dict(rule=rule, copies=kk, MC_measure=mu, track_grid_fraction=tv,
                                             MC_stderr=float(np.sqrt(mu * (1 - mu) / 2e6))))
        print('goodset', out['good_set_measures'][-1], flush=True)
    # ---------------- side check: projective E, m even, axes 2 j pi / m, theta = 1/2 on H
    for m in (4, 6, 8, 14):
        thr = np.sin(np.pi / m)
        for f in (1.001, 0.999):
            s3 = thr * f
            frames = [F.rotate(F.proj_E(s, s3), 2 * j * np.pi / m) for j in range(m)]
            assert all(F.check_resolves(V, s, s3) for V in frames)
            mF = maxF(frames, 0.5, True, rng)
            out['side_projective_E_half'].append(dict(m=m, factor=f, s3_over_s=s3, claimed_symmetric_threshold=2 * np.sin(np.pi / (2 * m)),
                                                      one_sided_threshold=thr, maxF_numeric=mF, covered=bool(mF <= 1e-12)))
            print('sideE', out['side_projective_E_half'][-1], flush=True)
    out['seconds'] = time.time() - t0
    out['max_abs_err_asym'] = max(d['abs_err'] for d in out['asym_k_copies'])
    out['max_abs_err_half'] = max(d['abs_err'] for d in out['half_m_copies'])
    os.makedirs(os.path.dirname(OUT), exist_ok=True)
    json.dump(out, open(OUT, 'w'), indent=1)
    print('done', out['seconds'], 'max err', out['max_abs_err_asym'], out['max_abs_err_half'])


if __name__ == '__main__':
    main()
