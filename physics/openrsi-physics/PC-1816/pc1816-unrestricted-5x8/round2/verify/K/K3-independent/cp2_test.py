#!/usr/bin/env python3
"""K3 scope probe (NUMERICAL, plus high-precision re-evaluation of the witnesses):
does the covering construction also defeat a common ray OUTSIDE the top block?

Common ray e = (cos chi c(n), e^{i eta} sin chi) in CP^2.  Averaging still gives every frame an outcome with
r >= a(e) := e^dag D e / T, and the two-vector lemma still applies, so the natural extension of the
track's thresholds is:
  asym rule : P's inputs need r > 1 - a(e)  (Q takes its best outcome, r >= a(e));
  rule 1/2  : all inputs need r > 1/2.
G(e) = min_j max_i r_ji(e) - threshold(e) > 0 means the argument SUCCEEDS at e (the construction does
not defeat it there).  For e in the top block (chi = 0) G reduces to the track's margin.
Writes results/cp2_test.json.
"""
import json
import os
import sys
import time

import mpmath as mp
import numpy as np
from scipy.optimize import minimize

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import frames_np as F  # noqa: E402

HERE = os.path.dirname(os.path.abspath(__file__))
RULE = sys.argv[1] if len(sys.argv) > 1 else 'asym'
MODE = sys.argv[2] if len(sys.argv) > 2 else 'succ'
OUT = os.path.join(HERE, 'results', 'cp2_test_%s_%s.json' % (RULE, MODE))


def Gvals(frames, rule, E, s, s3):
    out = None
    for V in frames:
        m = F.ratios(V, E).max(axis=1)
        out = m if out is None else np.minimum(out, m)
    if rule == 'asym':
        thr = 1 - F.eDe(E, s, s3) / (2 * s + s3)
    else:
        thr = 0.5
    return out - thr


def G_param(x, frames, rule, s, s3):
    E = F.rays_cp2(x[0], x[1], x[2], x[3])
    return Gvals(frames, rule, E, s, s3)[0]


def maximise(frames, rule, s, s3, kcopies, rng, Nrand=200000, nstart=20):
    best, bestx = -np.inf, None
    starts = []
    # structured starts at the critical top-block point n* with small chi and a grid of eta
    psi0, phi0 = np.pi / 2, np.pi / 2 + np.pi / (2 * kcopies)
    for chi in (0.0, 0.02, 0.06, 0.15):
        for eta in np.linspace(0, 2 * np.pi, 8, endpoint=False):
            starts.append(np.array([chi, psi0, phi0, eta]))
    # random starts (Haar-random rays)
    Z = rng.normal(size=(Nrand, 3)) + 1j * rng.normal(size=(Nrand, 3))
    Z /= np.linalg.norm(Z, axis=1)[:, None]
    Z *= np.exp(-1j * np.angle(Z[:, :1]))       # fix global phase: first component real >= 0
    vals = Gvals(frames, rule, Z, s, s3)
    for i in np.argsort(vals)[-nstart:]:
        z = Z[i]
        chi = np.arccos(np.clip(np.sqrt(np.abs(z[0]) ** 2 + np.abs(z[1]) ** 2), 0, 1))
        top = z[:2] / max(np.cos(chi), 1e-300)
        psi = 2 * np.arccos(np.clip(np.abs(top[0]), 0, 1))
        phi = np.angle(top[1]) - np.angle(top[0])
        eta = np.angle(z[2])
        starts.append(np.array([chi, psi, phi, eta]))
    for x0 in starts:
        r = minimize(lambda x: -G_param(x, frames, rule, s, s3), x0, method='Nelder-Mead',
                     options=dict(xatol=1e-11, fatol=1e-14, maxiter=3000))
        if -r.fun > best:
            best, bestx = -r.fun, r.x
    return best, bestx


def mp_G(x, frames, rule, s, s3):
    """high-precision re-evaluation of G at a witness (50 digits)."""
    mp.mp.dps = 50
    chi, psi, phi, eta = [mp.mpf(float(v)) for v in x]
    e = [mp.cos(chi) * mp.cos(psi / 2), mp.cos(chi) * mp.expj(phi) * mp.sin(psi / 2), mp.expj(eta) * mp.sin(chi)]
    sm, s3m = mp.mpf(s), mp.mpf(s3)
    worst = None
    for V in frames:
        best = None
        for v in V:
            vv = [mp.mpc(complex(t)) for t in v]
            num = abs(sum(mp.conj(e[i]) * vv[i] for i in range(3))) ** 2
            den = sum(abs(t) ** 2 for t in vv)
            r = num / den
            best = r if best is None else max(best, r)
        worst = best if worst is None else min(worst, best)
    if rule == 'asym':
        ede = sm * (abs(e[0]) ** 2 + abs(e[1]) ** 2) + s3m * abs(e[2]) ** 2
        thr = 1 - ede / (2 * sm + s3m)
    else:
        thr = mp.mpf(1) / 2
    return float(worst - thr)


def main():
    t0 = time.time()
    rng = np.random.default_rng(424242)
    s = 1.0
    out = {'asym': [], 'half': [], 'thresholds': []}
    table = {'asym': ((2, 3, 4, 5, 6), lambda c: np.sin(np.pi / (2 * c))),
             'half': ((4, 8, 13), lambda c: 2 * np.sin(np.pi / (2 * c)))}
    for rule in (RULE,):
        copies_list, thrf = table[rule]
        for c in (copies_list if MODE == 'succ' else ()):
            thr = thrf(c)
            for f in (1.001, 1.01, 1.05):
                s3 = thr * f
                if s3 > s:
                    continue
                frames = [F.rotate(F.sym_Ep(s, s3), j * np.pi / c) for j in range(c)]
                g, x = maximise(frames, rule, s, s3, c, rng)
                gm = mp_G(x, frames, rule, s, s3)
                rec = dict(copies=c, factor=f, s3_over_s=s3, top_block_threshold=thr, maxG=g, maxG_mp50=gm,
                           witness=dict(chi=float(x[0]), psi=float(x[1]), phi=float(x[2]), eta=float(x[3])),
                           cp2_argument_succeeds=bool(gm > 1e-9))
                out[rule].append(rec)
                print(rule, rec, flush=True)
                json.dump(out, open(OUT, 'w'), indent=1)
        # CP^2 covering threshold of the same construction (bisection on s3/s), first two sizes only
        for c in (copies_list[:3] if MODE == 'thr' else ()):
            lo, hi = thrf(c), min(1.0, 3 * thrf(c))
            frames_hi = [F.rotate(F.sym_Ep(s, hi), j * np.pi / c) for j in range(c)]
            ghi, _ = maximise(frames_hi, rule, s, hi, c, rng, Nrand=100000, nstart=10)
            if ghi > 1e-10:
                out['thresholds'].append(dict(rule=rule, copies=c, note='not covered even at s3/s=%.4f' % hi, maxG_hi=ghi))
                print(out['thresholds'][-1], flush=True)
                continue
            for _ in range(10):
                mid = 0.5 * (lo + hi)
                frames = [F.rotate(F.sym_Ep(s, mid), j * np.pi / c) for j in range(c)]
                g, _ = maximise(frames, rule, s, mid, c, rng, Nrand=60000, nstart=8)
                if g > 1e-10:
                    lo = mid
                else:
                    hi = mid
            out['thresholds'].append(dict(rule=rule, copies=c, top_block_threshold=thrf(c),
                                          cp2_threshold_bracket=[lo, hi]))
            print(out['thresholds'][-1], flush=True)
            json.dump(out, open(OUT, 'w'), indent=1)
    out['seconds'] = time.time() - t0
    os.makedirs(os.path.dirname(OUT), exist_ok=True)
    json.dump(out, open(OUT, 'w'), indent=1)
    print('done', out['seconds'])


if __name__ == '__main__':
    main()
