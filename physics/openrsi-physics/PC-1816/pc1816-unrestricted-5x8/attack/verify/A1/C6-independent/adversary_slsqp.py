#!/usr/bin/env python3
"""Independent adversary for claim C6 part C (different method from the track's Nelder-Mead).

Constrained formulation solved by SLSQP from random starts:
  minimise  |<u_A0, u_B0>|^2 / (|u_A0|^2 |u_B0|^2)
  subject to c(u_A0) >= c(u_Ak), c(u_B0) >= c(u_Bk)  for all k  (so u_A0, u_B0 are argmax
             selections of the construction), c(u) = |u_1|^2/|u|^2,
  frames u_k = D^1/2 V_k with V = Z (Z^dag Z)^{-1/2} a K x 3 isometry (all rank-one POVMs
  with K outcomes; conjugation conventions are irrelevant because the set is conj-closed).
The proven floor is 2 s1/trD - 1 (normalised |inner product|).  A value below the floor
(beyond 1e-9) would contradict the two-vector lemma.  Writes results/adversary_slsqp.json.
"""
import json
import os
import sys
import time
import numpy as np
from scipy.optimize import minimize

HERE = os.path.dirname(os.path.abspath(__file__))


def frame(z, K, s):
    Z = (z[:3 * K] + 1j * z[3 * K:]).reshape(K, 3)
    w, U = np.linalg.eigh(Z.conj().T @ Z)
    V = Z @ (U @ np.diag(w ** -0.5) @ U.conj().T)
    return V * np.sqrt(s)[None, :]


def cvals(F):
    return np.abs(F[:, 0]) ** 2 / np.sum(np.abs(F) ** 2, axis=1)


def run(s, K, seed, maxiter=600):
    rng = np.random.default_rng(seed)
    n = 6 * K

    def split(x):
        return frame(x[:n], K, s), frame(x[n:], K, s)

    def obj(x):
        A, B = split(x)
        a, b = A[0], B[0]
        return abs(np.vdot(a, b)) ** 2 / (np.vdot(a, a).real * np.vdot(b, b).real)

    def cons(x):
        A, B = split(x)
        ca, cb = cvals(A), cvals(B)
        return np.concatenate([ca[0] - ca[1:], cb[0] - cb[1:]])

    x0 = rng.normal(size=2 * n)
    # make index 0 the argmax at the start (permute rows) so the start is feasible
    A, B = split(x0)
    ia, ib = int(np.argmax(cvals(A))), int(np.argmax(cvals(B)))
    ZA = x0[:n].reshape(2, K, 3).copy()
    ZB = x0[n:].reshape(2, K, 3).copy()
    ZA[:, [0, ia]] = ZA[:, [ia, 0]]
    ZB[:, [0, ib]] = ZB[:, [ib, 0]]
    x0 = np.concatenate([ZA.ravel(), ZB.ravel()])
    res = minimize(obj, x0, method='SLSQP', constraints=[dict(type='ineq', fun=cons)],
                   options=dict(maxiter=maxiter, ftol=1e-14))
    A, B = split(res.x)
    ca, cb = cvals(A), cvals(B)
    val = np.sqrt(obj(res.x))
    valid = (ca[0] >= ca.max() - 1e-9) and (cb[0] >= cb.max() - 1e-9)
    # genuine argmax selections (first index) for an independent evaluation
    ka, kb = int(np.argmax(ca)), int(np.argmax(cb))
    val_argmax = abs(np.vdot(A[ka], B[kb])) / (np.linalg.norm(A[ka]) * np.linalg.norm(B[kb]))
    resid = max(np.abs(A.T @ A.conj() - np.diag(s)).max(), np.abs(B.T @ B.conj() - np.diag(s)).max())
    return dict(val=float(val), val_argmax=float(val_argmax), valid=bool(valid),
                ca=[float(c) for c in ca], cb=[float(c) for c in cb], resid=float(resid),
                success=bool(res.success), nit=int(res.nit))


def main():
    t0 = time.time()
    spectra = [[1.2, 0.6, 0.4], [3.0, 1.0, 1.0], [1.001, 0.5, 0.5], [2.0, 0.9, 0.1],
               [1.0 + 1e-6, 0.5, 0.5], [1.05, 1.0, 0.0]]
    Ks = [3, 4, 6]
    restarts = int(sys.argv[1]) if len(sys.argv) > 1 else 10
    out = dict(spectra=[], restarts=restarts, Ks=Ks)
    path = os.path.join(HERE, 'results', 'adversary_slsqp.json')
    for si, sr in enumerate(spectra):
        s = np.array(sr, dtype=float)
        t = s[0] / s.sum()
        floor = 2 * t - 1
        rec = dict(s=sr, t=t, floor=floor, perK={})
        best_all, viol = np.inf, 0
        for K in Ks:
            runs = [run(s, K, 1000 * si + 10 * K + r) for r in range(restarts)]
            vals = [r['val'] for r in runs if r['valid'] and r['resid'] < 1e-9]
            argv = [r['val_argmax'] for r in runs if r['resid'] < 1e-9]
            viol += sum(v < floor - 1e-9 for v in vals) + sum(v < floor - 1e-9 for v in argv)
            bi = int(np.argmin([r['val'] if r['valid'] else np.inf for r in runs]))
            rec['perK'][str(K)] = dict(n_valid=len(vals), best=float(min(vals)) if vals else None,
                                       best_over_floor=float(min(vals) / floor) if vals else None,
                                       best_argmax_eval=float(min(argv)) if argv else None,
                                       median_over_floor=float(np.median(vals) / floor) if vals else None,
                                       best_run_c_profile=dict(ca=runs[bi]['ca'], cb=runs[bi]['cb']))
            if vals:
                best_all = min(best_all, min(vals))
            print(sr, K, rec['perK'][str(K)]['best_over_floor'], flush=True)
        rec['best'] = float(best_all)
        rec['best_over_floor'] = float(best_all / floor)
        rec['violations_below_floor'] = int(viol)
        out['spectra'].append(rec)
        out['seconds'] = time.time() - t0
        json.dump(out, open(path, 'w'), indent=1)
    print('done', time.time() - t0, flush=True)


if __name__ == '__main__':
    main()
