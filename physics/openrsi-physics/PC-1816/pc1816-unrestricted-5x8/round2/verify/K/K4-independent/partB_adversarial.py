#!/usr/bin/env python3
"""K4 part B (independent): adversarial maximisation of (bad-set measure / proven bound) for the six
rules, Nelder-Mead (adaptive) on the EXACT latitude-integrated objective (no smoothing, no grid),
own seeds, relaxed frames (top block from a K x 2 isometry, q = s3 softmax) which contain every genuine
frame's (p, h, q) data.  Final values re-evaluated at nG = 96.  Checkpoints partB_<tag>.json.
Usage: partB_adversarial.py <tag> <spectrum indices comma-separated> <wall minutes>   (NUMERICAL)"""
import os, json, time, sys
for v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS'):
    os.environ[v] = '1'
import numpy as np
from scipy.optimize import minimize
import k4lib as L

HERE = os.path.dirname(os.path.abspath(__file__))
SPECTRA = [[1.0, 1.0, 0.05], [1.0, 1.0, 0.2], [1.0, 1.0, 0.5], [1.0, 0.999, 0.05],
           [1.0, 17 / 19, 2 / 19], [1.0, 13 / 15, 2 / 15], [1.0, 0.96, 0.05], [1.0, 0.7, 0.05],
           [1.0, 0.5, 0.45], [1.0, 0.895, 0.105]]


def seeded(K, kind, rng):
    """parameters near E (q on the +z outcome, other outcome -z) or E' (q on the -z outcome)."""
    Z = np.zeros((K, 2), dtype=complex)
    Z[0, 0] = 1.0
    Z[1, 1] = 1.0
    t = np.full(K, -6.0)
    t[0 if kind == 'E' else 1] = 6.0
    x = np.concatenate([Z.real.ravel(), Z.imag.ravel(), t])
    return x + 0.2 * rng.normal(size=5 * K)


def run_one(rule, s, K, x0, maxfev):
    f = lambda x: -L.ratio(L.relaxed_from_params(x, K, s), rule, s, 16)
    o = minimize(f, x0, method='Nelder-Mead',
                 options=dict(maxfev=maxfev, xatol=1e-7, fatol=1e-10, adaptive=True))
    x = o.x
    # second NM pass from the optimum (restart helps NM in higher dimension)
    o2 = minimize(f, x, method='Nelder-Mead',
                  options=dict(maxfev=maxfev // 2, xatol=1e-8, fatol=1e-11, adaptive=True))
    if o2.fun < o.fun:
        x = o2.x
    V = L.relaxed_from_params(x, K, s)
    return x, V, L.ratio(V, rule, s, 96), L.ratio(V, rule, s, 48)


def main():
    tag = sys.argv[1]
    idx = [int(i) for i in sys.argv[2].split(',')]
    wall = float(sys.argv[3]) * 60
    rng = np.random.default_rng(777000 + sum(idx) * 31 + len(tag))
    t0 = time.time()
    out = dict(label='numerical (adversarial Nelder-Mead on exact objective)', tag=tag, runs=[], best={},
               stopped_early=False)
    path = os.path.join(HERE, 'partB_%s.json' % tag)
    for si in idx:
        s = np.array(SPECTRA[si])
        for rule in L.RULES:
            best = (-1, None)
            for K in (2, 3, 4, 6):
                for start in ('random', 'random', 'random', 'seedE', 'seedEp'):
                    if time.time() - t0 > wall:
                        out['stopped_early'] = True
                        json.dump(out, open(path, 'w'), indent=1, default=float)
                        print('wall-time stop', flush=True)
                        return
                    if start == 'random':
                        # resample until the start has a non-empty bad set (NM cannot leave a flat zero region)
                        for _try in range(300):
                            x0 = rng.normal(size=5 * K) * np.concatenate([np.ones(4 * K), np.full(K, 3.0)])
                            if L.ratio(L.relaxed_from_params(x0, K, s), rule, s, 16) > 0:
                                break
                    else:
                        x0 = seeded(K, 'E' if start == 'seedE' else 'p', rng)
                    x, V, r96, r48 = run_one(rule, s, K, x0, 2500 if K < 4 else 4000)
                    rec = dict(s=list(s), rule=rule, K=K, start=start, ratio_nG96=r96, ratio_nG48=r48,
                               x=x.tolist())
                    out['runs'].append(rec)
                    if r96 > best[0]:
                        best = (r96, rec)
                    print('B', tag, si, rule, K, start, round(r96, 12), flush=True)
            ext = dict(E=L.ratio(L.frame_E(s), rule, s, 96), Ep=L.ratio(L.frame_Ep(s), rule, s, 96))
            out['best']['%d:%s' % (si, rule)] = dict(s=list(s), rule=rule, best_ratio_nG96=best[0],
                                                     best_K=best[1]['K'], best_start=best[1]['start'],
                                                     extremal=ext)
            json.dump(out, open(path, 'w'), indent=1, default=float)
    out['seconds'] = time.time() - t0
    json.dump(out, open(path, 'w'), indent=1, default=float)
    print('done', tag, out['seconds'], flush=True)


if __name__ == '__main__':
    main()
