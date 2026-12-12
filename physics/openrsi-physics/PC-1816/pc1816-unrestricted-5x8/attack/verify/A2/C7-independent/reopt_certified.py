#!/usr/bin/env python3
"""Independent numerical re-test of the cores that the metric-power checker certifies.

Different method from the track: Alice bases are EXACTLY unitary (polar factor of a free complex
3x3 matrix, so no orthonormality penalty), the state uses a different parametrisation of the
closed admissible region   s2 = 1/2 + sin^2(al)/2,  lo = max(1/2m, 1-s2),  s3 = lo + (s2-lo) sin^2(be)
(G = diag(1, s2^2, s3^2)), solver = scipy least_squares TRF with finite-difference Jacobian,
different seeds; plus one warm start from the track's LM-best point.
A realisation would be residual^2 < 1e-20 with triangle slack s2+s3-1 > 1e-8.
"""
import json
import os
import sys
import time
from multiprocessing import Pool

import numpy as np
from scipy.optimize import least_squares

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from decode_minimizers import compress, decode, CT  # noqa: E402  (own module)


class Prob:
    def __init__(self, P, edges, m):
        self.P, self.m, self.h = P, m, 1.0 / (2 * m)
        self.ex = np.array([x for (x, i), (y, j) in edges]); self.ei = np.array([i for (x, i), (y, j) in edges])
        self.ey = np.array([y for (x, i), (y, j) in edges]); self.ej = np.array([j for (x, i), (y, j) in edges])

    def state(self, al, be):
        s2 = 0.5 + 0.5 * np.sin(al) ** 2
        lo = max(self.h, 1.0 - s2)
        s3 = lo + (s2 - lo) * np.sin(be) ** 2
        return s2, s3

    def unitaries(self, w):
        P = self.P
        Z = (w[:9 * P] + 1j * w[9 * P:18 * P]).reshape(P, 3, 3)
        W, _, Vh = np.linalg.svd(Z)
        return W @ Vh

    def fun(self, w):
        U = self.unitaries(w)
        s2, s3 = self.state(w[-2], w[-1])
        g = np.array([1.0, s2 * s2, s3 * s3])
        a = U[self.ex, :, self.ei]          # (E,3) columns
        b = U[self.ey, :, self.ej]
        val = np.sum(a.conj() * g * b, axis=1)
        return np.concatenate([val.real, val.imag])

    def solve(self, w0, nfev):
        r = least_squares(self.fun, w0, method='trf', jac='2-point', x_scale='jac',
                          ftol=1e-15, xtol=1e-15, gtol=1e-15, max_nfev=nfev)
        c = float(np.sum(r.fun ** 2))
        s2, s3 = self.state(r.x[-2], r.x[-1])
        return c, s2, s3, r.x


def warm(prob, z, P, m):
    V, s2, s3 = decode(z, P, m)
    Z = np.array([V[3 * x:3 * x + 3].T for x in range(P)])
    w = np.concatenate([Z.real.ravel(), Z.imag.ravel(), [0.0, 0.0]])
    al = np.arcsin(np.sqrt(np.clip(2 * (s2 - 0.5), 0, 1)))
    lo = max(prob.h, 1 - s2)
    be = np.arcsin(np.sqrt(np.clip((s3 - lo) / (s2 - lo), 0, 1))) if s2 > lo else 0.0
    w[-2:] = [al, be]
    return w


def job(args):
    shape, k, P, edges, m, z_best, nstarts, nfev, seed = args
    pb = Prob(P, edges, m)
    t0 = time.time()
    out = []
    w0 = warm(pb, z_best, P, m)
    c0 = float(np.sum(pb.fun(w0) ** 2))
    c, s2, s3, _ = pb.solve(w0, nfev)
    out.append({'start': 'warm(track LM-best)', 'res2_at_start': c0, 'res2': c, 's2': s2, 's3': s3})
    rng = np.random.default_rng(seed)
    for t in range(nstarts):
        w = np.concatenate([rng.normal(size=18 * P), rng.uniform(0, np.pi, 2)])
        c, s2, s3, _ = pb.solve(w, nfev)
        out.append({'start': f'random {t}', 'res2': c, 's2': s2, 's3': s3})
    best = min(out, key=lambda r: r['res2'])
    real = any(r['res2'] < 1e-20 and r['s2'] + r['s3'] - 1 > 1e-8 for r in out)
    return shape, k, {'best_res2': best['res2'], 'best_state': [1.0, best['s2'], best['s3']],
                      'best_from': best['start'], 'realized': real, 'runs': out, 'secs': time.time() - t0}


def main():
    nstarts = int(sys.argv[1]) if len(sys.argv) > 1 else 8
    nfev = int(sys.argv[2]) if len(sys.argv) > 2 else 400
    rows = json.load(open(CT))['cores']
    jobs = []
    for r in rows:
        if not r['exact_metric_power_certificate_distinct_rays']:
            continue
        ce, P = compress(r['edges'])
        jobs.append((r['source'], r['index'], P, ce, r['m'], r['z_best'], nstarts, nfev, 9100 + r['index']))
    # distinct-only certified cores first (certificate does not forbid coincident realisations)
    jobs.sort(key=lambda j: [rr for rr in rows if rr['source'] == j[0] and rr['index'] == j[1]][0]
              ['exact_metric_power_certificate_coincident_allowed'])
    res = {}
    fn = os.path.join(HERE, 'reopt_certified.json')
    with Pool(2) as pool:
        for shape, k, d in pool.imap_unordered(job, jobs):
            res[f'{shape}:{k}'] = d
            json.dump(res, open(fn, 'w'), indent=1)
            print(f'{shape} core {k}: best res2 {d["best_res2"]:.3e} ({d["best_from"]}), state (1,{d["best_state"][1]:.5f},'
                  f'{d["best_state"][2]:.5f}), realized={d["realized"]}, warm-start res2 '
                  f'{d["runs"][0]["res2_at_start"]:.2e}->{d["runs"][0]["res2"]:.2e} [{d["secs"]:.0f}s]', flush=True)
    print('DONE', len(res), 'realized:', [k for k, d in res.items() if d['realized']], flush=True)


if __name__ == '__main__':
    main()
