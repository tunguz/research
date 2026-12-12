#!/usr/bin/env python3
"""Independent realizability re-test of numerically blocked cores (verifier A3/C1-stress).

Different from the track's realizer (region_real.py: free complex vectors, orthonormality as
residuals, bilinear quadrilateral state map, analytic-Jacobian LM):
  * Alice bases are EXACTLY unitary: U_x = Q factor of a free complex 3x3 matrix (Householder QR);
  * the state is mapped onto the OPEN admissible region directly:
        s1 = 1,  s3 = c + (1 - c) sig(p)  (c = 1/(2m)),  s2 = lo + (1 - lo) sig(q),  lo = max(s3, 1 - s3),
    so s1 < s2 + s3 holds strictly and s3/s1 >= 1/(2m) (closed side only approached);
  * residuals r_e = phi_u^* G phi_v for the core edges (G = diag(1, s2^2, s3^2)), real+imag parts;
  * MINPACK LM with finite-difference Jacobian (lmdif), random starts from a different RNG family.
A realization counts if sum |r_e|^2 < 1e-20 and triangle slack s2 + s3 - 1 > 1e-8 (the track's own
criteria).  Writes realize_indep.json (per core: least residual^2 found, state at best, starts).

Usage: python -B realize_indep.py --which new_numerical --starts 60 --minutes 15 [--order stage1first]
"""
import argparse
import json
import os
import sys
import time

for _v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'MKL_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS'):
    os.environ[_v] = '1'
import numpy as np  # noqa: E402
from scipy.optimize import least_squares  # noqa: E402

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.normpath(os.path.join(HERE, '../../../..'))
STATE = os.path.join(ROOT, 'attack/state/cegar5x8/results/state.json')
PRE = os.path.join(ROOT, 'attack/state/cegar5x8/preload_cores.json')
TOL = 1e-20
INTERIOR = 1e-8


def sig(t):
    return 0.5 * (1.0 + np.tanh(0.5 * t))


def compress(edges):
    parts = sorted({u[0] for e in edges for u in e})
    mp = {x: k for k, x in enumerate(parts)}
    return [((mp[u[0]], u[1]), (mp[v[0]], v[1])) for u, v in edges], len(parts)


class Prob:
    def __init__(self, edges, P, m):
        self.P = P
        self.c = 1.0 / (2 * m)
        self.ia = np.array([3 * u[0] + u[1] for u, v in edges])
        self.ib = np.array([3 * v[0] + v[1] for u, v in edges])

    def state(self, p, q):
        s3 = self.c + (1 - self.c) * sig(p)
        lo = max(s3, 1 - s3)
        s2 = lo + (1 - lo) * sig(q)
        return np.array([1.0, s2 * s2, s3 * s3]), s2, s3

    def unitaries(self, z):
        A = (z[:9 * self.P] + 1j * z[9 * self.P:18 * self.P]).reshape(self.P, 3, 3)
        Q, R = np.linalg.qr(A)
        d = np.diagonal(R, axis1=1, axis2=2)
        ph = d / np.maximum(np.abs(d), 1e-300)
        Q = Q * ph[:, None, :]            # fix the QR phase gauge (continuous where R_ii != 0)
        return Q

    def fun(self, z):
        Q = self.unitaries(z)
        g, _, _ = self.state(z[-2], z[-1])
        V = Q.transpose(0, 2, 1).reshape(3 * self.P, 3)      # row 3x+i = phi_{x,i}
        val = np.einsum('pk,k,pk->p', V[self.ia].conj(), g, V[self.ib])
        r = np.zeros(max(2 * len(val), 18 * self.P + 2))   # zero padding: MINPACK LM needs m >= n
        r[:len(val)] = val.real
        r[len(val):2 * len(val)] = val.imag
        return r

    def start(self, rng):
        A = rng.normal(size=18 * self.P)
        t = rng.normal(scale=2.5, size=2)
        return np.concatenate([A, t])


def run_core(edges, m, starts, rng, nfev=4000):
    ce, P = compress(edges)
    pb = Prob(ce, P, m)
    best = (np.inf, None)
    n_real = 0
    first_real = None
    for k in range(starts):
        z0 = pb.start(rng)
        try:
            res = least_squares(pb.fun, z0, method='lm', xtol=1e-15, ftol=1e-15, gtol=1e-15, max_nfev=nfev)
        except Exception as ex:  # noqa: F841
            print('start failed:', repr(ex), flush=True)
            continue
        c = float(np.sum(pb.fun(res.x) ** 2))
        g, s2, s3 = pb.state(res.x[-2], res.x[-1])
        slack = s2 + s3 - 1.0
        if c < best[0]:
            best = (c, (float(s2), float(s3), float(slack)))
        if c < TOL and slack > INTERIOR:
            n_real += 1
            if first_real is None:
                first_real = {'start': k, 'cost': c, 's2': float(s2), 's3': float(s3), 'slack': float(slack),
                              'z': res.x.tolist()}
    return {'best_cost': best[0], 'best_state_s2_s3_slack': best[1], 'n_realizations': n_real,
            'first_realization': first_real, 'starts': starts, 'P': P}


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--which', default='new_numerical', choices=['new_numerical', 'pre_numerical', 'new_exact'])
    ap.add_argument('--starts', type=int, default=60)
    ap.add_argument('--minutes', type=float, default=15)
    ap.add_argument('--m', type=int, default=13)
    ap.add_argument('--order', default='stage1first')
    ap.add_argument('--shard', type=int, default=0)
    ap.add_argument('--nshards', type=int, default=1)
    ap.add_argument('--out', default=None)
    a = ap.parse_args()
    st = json.load(open(STATE))
    pre = json.load(open(PRE))['cores']
    items = []
    if a.which == 'new_numerical':
        for i, (C, inf) in enumerate(zip(st['cores'], st['core_info'])):
            if inf['kind'] != 'exact':
                items.append((i, C, inf.get('residual2'), inf.get('confirm_stage', 2)))
        if a.order == 'stage1first':
            items.sort(key=lambda t: (t[3], t[2]))       # stage-1-only confirmations first, lowest residual first
    elif a.which == 'pre_numerical':
        for i, c in enumerate(pre):
            if not c['exact']:
                items.append((i, c['edges'], c.get('A2_min_residual2'), 0))
        items.sort(key=lambda t: (t[2] if t[2] is not None else 1.0))
    else:
        for i, (C, inf) in enumerate(zip(st['cores'], st['core_info'])):
            if inf['kind'] == 'exact':
                items.append((i, C, None, 0))
    items = items[a.shard::a.nshards]
    out_path = a.out or os.path.join(HERE, f'realize_indep_{a.which}_{a.shard}.json')
    out = {'args': vars(a), 'results': []}
    rng = np.random.default_rng(20261206 + 7919 * a.shard + (0 if a.which == 'new_numerical' else 1000))
    t0 = time.time()
    for i, C, r2, stage in items:
        if time.time() - t0 > 60 * a.minutes:
            out['stopped_by_time'] = True
            break
        tc = time.time()
        r = run_core(C, a.m, a.starts, rng)
        r.update({'index': i, 'track_residual2': r2, 'track_confirm_stage': stage, 'n_edges': len(C),
                  'time_s': time.time() - tc})
        out['results'].append(r)
        print(f"core {i}: edges {len(C)} P {r['P']}: my best res^2 {r['best_cost']:.2e} at s2,s3,slack="
              f"{r['best_state_s2_s3_slack']}  track res^2 {r2}  realizations {r['n_realizations']}  "
              f"{r['time_s']:.1f}s", flush=True)
        json.dump(out, open(out_path, 'w'), indent=1)
    out['elapsed_s'] = time.time() - t0
    json.dump(out, open(out_path, 'w'), indent=1)


if __name__ == '__main__':
    main()
