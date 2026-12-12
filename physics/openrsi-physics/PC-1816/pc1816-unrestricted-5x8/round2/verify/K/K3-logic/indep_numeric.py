#!/usr/bin/env python3
"""Independent numerical checks of claim K3 (does not import the track's core.py).

N1  Covering threshold, top-block rays e(n) = (c(n), 0):  F(x) = max_n min_j [max_i r_ij(n) - theta]
    for k rotated symmetric E' copies (asymF threshold) and m copies at threshold 1/2, computed from the
    explicit 4-row frames by (a) dense equator scan + random points and (b) local maximisation from many
    starts.  Claim: F(x) > 0 iff x < sin(pi/2k) (asym) / x < 2 sin(pi/2m) (threshold 1/2).
N2  Scope probe: common rays OUTSIDE the top block, e = (cos t c(n), sin t e^{i chi}) in CP^2.
    The two-vector lemma holds for any unit e, so a common ray in CP^2 with threshold 1/2 for everyone,
    or with threshold 1 - a(e) for party P and the automatic a(e) = e^dag D e / T for the other party,
    is an equally valid classical selection.  We maximise min_j margin_j(e) over (psi, phi, t, chi) for
    x = s3/s ABOVE the claimed covering threshold.  A positive value means a CP^2 common ray is good for
    all k (resp. m) copies, i.e. these frames do not block common-ray arguments with rays in CP^2.
    Every positive optimum is re-evaluated independently and its witness is saved.
Writes indep_numeric.json.
"""
import json
import os
import sys
import time

import numpy as np
from scipy.optimize import minimize

HERE = os.path.dirname(os.path.abspath(__file__))
QUICK = len(sys.argv) > 1 and sys.argv[1] == 'quick'


def cray(n):
    """qubit ray with Bloch vector n (unit)."""
    th = np.arccos(np.clip(n[2], -1, 1))
    ph = np.arctan2(n[1], n[0])
    return np.array([np.cos(th / 2), np.exp(1j * ph) * np.sin(th / 2)])


def sym_frame(u, x):
    """symmetric E' at s = (1, 1, x): base outcomes (p=1, h=+-u, q=x/2), each doubled (w, +-sqrt q)/sqrt2."""
    rows = []
    for h in (u, -u):
        w = cray(h)
        for sg in (1, -1):
            rows.append(np.concatenate([w, [sg * np.sqrt(x / 2)]]) / np.sqrt(2))
    V = np.array(rows)
    assert np.allclose(V.T @ V.conj(), np.diag([1, 1, x]), atol=1e-12)
    return V


def frames(kk, x):
    out = []
    for j in range(kk):
        al = j * np.pi / kk
        out.append(sym_frame(np.array([np.cos(al), np.sin(al), 0.0]), x))
    return out


def ray(psi, phi, t=0.0, chi=0.0):
    c = np.array([np.cos(psi / 2), np.exp(1j * phi) * np.sin(psi / 2)])
    return np.concatenate([np.cos(t) * c, [np.sin(t) * np.exp(1j * chi)]])


def min_margin(Fs, e, x, rule):
    """min over frames of (max_i |e^dag v_i|^2/|v_i|^2 - threshold(e))."""
    if rule == 'half':
        thr = 0.5
    else:   # asym: P threshold 1 - a(e), a(e) = e^dag D e / T  (= 1 - s2/T for top-block e at s1=s2)
        Dd = np.array([1.0, 1.0, x])
        thr = 1 - float(np.real(np.sum(Dd * np.abs(e) ** 2))) / (2 + x)
    mm = np.inf
    for V in Fs:
        r = np.abs(V.conj() @ e) ** 2 / np.sum(np.abs(V) ** 2, axis=1)
        mm = min(mm, r.max() - thr)
    return mm


# ------------------------------------------------------------------ N1 top-block covering threshold
def best_topblock(Fs, x, rule, rng, nstart=40):
    best = -np.inf
    arg = None
    # dense equator scan + random sphere points
    for ph in np.linspace(0, 2 * np.pi, 7201):
        v = min_margin(Fs, ray(np.pi / 2, ph), x, rule)
        if v > best:
            best, arg = v, (np.pi / 2, ph)
    for _ in range(4000):
        z = rng.uniform(-1, 1)
        ph = rng.uniform(0, 2 * np.pi)
        v = min_margin(Fs, ray(np.arccos(z), ph), x, rule)
        if v > best:
            best, arg = v, (np.arccos(z), ph)
    for _ in range(nstart):
        p0 = np.array([np.arccos(rng.uniform(-1, 1)), rng.uniform(0, 2 * np.pi)])
        o = minimize(lambda p: -min_margin(Fs, ray(p[0], p[1]), x, rule), p0, method='Nelder-Mead',
                     options=dict(xatol=1e-10, fatol=1e-13, maxiter=4000))
        if -o.fun > best:
            best, arg = -o.fun, tuple(o.x)
    return best, arg


# ------------------------------------------------------------------ N2 CP^2 rays
def best_cp2(Fs, x, rule, rng, nstart=60, kk=None):
    best = -np.inf
    arg = None
    f = lambda p: -min_margin(Fs, ray(p[0], p[1], p[2], p[3]), x, rule)
    starts = []
    # structured starts near the top-block worst point (equator, azimuth pi/2 + pi/(2k)), small t, all chi
    for chi in np.linspace(0, 2 * np.pi, 13)[:-1]:
        for t in (0.02, 0.05, 0.1, 0.2):
            starts.append(np.array([np.pi / 2, np.pi / 2 + np.pi / (2 * kk), t, chi]))
    for _ in range(nstart):
        starts.append(np.array([np.arccos(rng.uniform(-1, 1)), rng.uniform(0, 2 * np.pi),
                                rng.uniform(0, np.pi / 2), rng.uniform(0, 2 * np.pi)]))
    for p0 in starts:
        o = minimize(f, p0, method='Nelder-Mead', options=dict(xatol=1e-10, fatol=1e-13, maxiter=6000))
        if -o.fun > best:
            best, arg = -o.fun, o.x.copy()
    return best, arg


def main():
    t0 = time.time()
    rng = np.random.default_rng(31337)
    out = {'N1_topblock': [], 'N2_cp2': []}
    ks = (2, 3, 4, 5, 6) if not QUICK else (3, 5)
    ms = (4, 8, 13) if not QUICK else (8,)
    # ---------------- N1
    for rule, cnts, thrf in (('asym', ks, lambda q: np.sin(np.pi / (2 * q))),
                             ('half', ms, lambda q: 2 * np.sin(np.pi / (2 * q)))):
        for q in cnts:
            xs = thrf(q)
            for fac in (0.98, 0.999, 1.0, 1.001, 1.02):
                x = xs * fac
                Fs = frames(q, x)
                b, arg = best_topblock(Fs, x, rule, rng, nstart=20 if QUICK else 40)
                pred = (np.sin(np.pi / (2 * q)) - (x if rule == 'asym' else x / 2)) / (2 + x)
                rec = dict(rule=rule, copies=q, x=x, x_over_threshold=fac, best_min_margin=b,
                           predicted=pred, uncovered=bool(b > 1e-12), argmax=list(map(float, arg)))
                out['N1_topblock'].append(rec)
                print('N1', json.dumps(rec), flush=True)
    json.dump(out, open(os.path.join(HERE, 'indep_numeric.json'), 'w'), indent=1, default=float)
    # ---------------- N2
    for rule, cnts, thrf in (('asym', ks, lambda q: np.sin(np.pi / (2 * q))),
                             ('half', ms, lambda q: 2 * np.sin(np.pi / (2 * q)))):
        for q in cnts:
            xs = thrf(q)
            for fac in (1.0, 1.01, 1.05, 1.1, 1.2, 1.3, 1.5):
                x = xs * fac
                if x > 1:
                    continue
                Fs = frames(q, x)
                b, arg = best_cp2(Fs, x, rule, rng, nstart=20 if QUICK else 60, kk=q)
                # independent re-evaluation of the witness, with a freshly built frame set and explicit e
                e = ray(*arg)
                e = e / np.linalg.norm(e)
                Fs2 = frames(q, x)
                re = min_margin(Fs2, e, x, rule)
                rec = dict(rule=rule, copies=q, x=x, x_over_threshold=fac, best_min_margin_cp2=b,
                           reeval=re, cp2_ray_good_for_all=bool(re > 1e-9),
                           witness=dict(psi=float(arg[0]), phi=float(arg[1]), t=float(arg[2]), chi=float(arg[3]),
                                        e_real=list(map(float, e.real)), e_imag=list(map(float, e.imag))))
                out['N2_cp2'].append(rec)
                print('N2', json.dumps(rec), flush=True)
                json.dump(out, open(os.path.join(HERE, 'indep_numeric.json'), 'w'), indent=1, default=float)
    out['seconds'] = time.time() - t0
    json.dump(out, open(os.path.join(HERE, 'indep_numeric.json'), 'w'), indent=1, default=float)
    print('seconds', out['seconds'])


if __name__ == '__main__':
    main()
