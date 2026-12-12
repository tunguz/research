#!/usr/bin/env python3
"""Deep-dive on the least-residual exact core (numerical; adversarial test of the claimed
'realizable only as G degenerates' signature).

For core K: run N real3 starts at SMAX, keep the best few points, then
  (a) continue LM with G free (max_nfev large) and record residual^2 and the log-spread of G;
  (b) continue LM with G FROZEN at the best point's G (only Alice bases move) and record residual^2.
If (b) drives residual^2 to ~1e-28 at a fixed non-degenerate G, that would be a finite-G
realization contradicting the exact certificate.  If (b) stalls while (a) keeps decreasing only
by moving G towards the boundary, that matches the degenerate-limit signature.
Also reports the smallest singular values of the Jacobian at the end points.

usage: core_deep.py --core 4 --smax 10 --starts 48 --keep 3 --nfev 20000 --out FILE
"""
import argparse
import json
import os
import sys
import time

import numpy as np
from scipy.optimize import least_squares

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, '..', '..', '..', '..'))
NONMAX = os.path.join(ROOT, 'nonmax')
B2DIR = os.path.join(ROOT, 'attack', 'exact', 'cegar4x11')
sys.path.insert(0, NONMAX)
import real3  # noqa: E402


def compress(edges):
    parts = sorted({u[0] for e in edges for u in e})
    m = {p: k for k, p in enumerate(parts)}
    return [((m[u[0]], u[1]), (m[v[0]], v[1])) for u, v in edges], max(len(parts), 1)


def load_edges(lst):
    out = []
    for u, v in lst:
        u, v = tuple(u), tuple(v)
        out.append((u, v) if u < v else (v, u))
    return sorted(set(out))


def spread_of(pb, z, smax):
    t = z[6 * pb.nvec:6 * pb.nvec + 2]
    s = smax * np.tanh(t)
    ls = np.array([0.0, s[0], s[1]])
    return float(ls.max() - ls.min()), [float(v) for v in s]


def lm(fun, jac, z0, nfev):
    r = least_squares(fun, z0, jac=jac, method='lm', xtol=1e-15, ftol=1e-15, gtol=1e-15, max_nfev=nfev)
    return r


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--core', type=int, default=4)
    ap.add_argument('--smax', type=float, default=10.0)
    ap.add_argument('--starts', type=int, default=48)
    ap.add_argument('--keep', type=int, default=3)
    ap.add_argument('--nfev', type=int, default=20000)
    ap.add_argument('--seed0', type=int, default=5_151_000)
    ap.add_argument('--drop', type=str, default=None, help='JSON edge to drop, e.g. "[[0,2],[3,1]]"')
    ap.add_argument('--out', required=True)
    a = ap.parse_args()
    real3.SMAX = a.smax
    st = json.load(open(os.path.join(B2DIR, 'state_fresh.json')))
    C = load_edges(st['cores'][a.core])
    if a.drop:
        de = load_edges([json.loads(a.drop)])[0]
        assert de in C
        C = [e for e in C if e != de]
    ce, Pc = compress(C)
    pb = real3.Problem(Pc, ce)
    nv = pb.nvec
    t0 = time.time()
    res = []
    for k in range(a.starts):
        rng = np.random.default_rng(a.seed0 + k)
        z0 = pb.start(rng)
        r = lm(pb.fun, pb.jac, z0, 1000)
        res.append((2 * r.cost, a.seed0 + k, r.x))
    res.sort(key=lambda q: q[0])
    out = {'core': a.core, 'drop': a.drop, 'SMAX': a.smax, 'starts': a.starts, 'edges': len(C), 'points': []}
    print(f'[{time.time()-t0:.0f}s] best of {a.starts}: {[f"{q[0]:.2e}" for q in res[:a.keep]]}', flush=True)
    for c0, seed, z in res[:a.keep]:
        sp0, s0 = spread_of(pb, z, a.smax)
        rec = {'seed': seed, 'r2_start': c0, 'spread_start': sp0, 's_start': s0}
        # (a) free continuation
        ra = lm(pb.fun, pb.jac, z, a.nfev)
        spa, sa = spread_of(pb, ra.x, a.smax)
        rec['free'] = {'r2': 2 * ra.cost, 'spread': spa, 's': sa, 'nfev': int(ra.nfev), 'status': int(ra.status)}
        # (b) frozen G at the start point
        tfix = z[6 * nv:6 * nv + 2].copy()

        def ffix(y):
            return pb.fun(np.concatenate([y, tfix]))

        def jfix(y):
            return pb.jac(np.concatenate([y, tfix]))[:, :6 * nv]

        rb = lm(ffix, jfix, z[:6 * nv].copy(), a.nfev)
        rec['frozen_G'] = {'r2': 2 * rb.cost, 'nfev': int(rb.nfev), 'status': int(rb.status)}
        # (b') frozen G at the free-continuation end point
        tfix2 = ra.x[6 * nv:6 * nv + 2].copy()

        def ffix2(y):
            return pb.fun(np.concatenate([y, tfix2]))

        def jfix2(y):
            return pb.jac(np.concatenate([y, tfix2]))[:, :6 * nv]

        rb2 = lm(ffix2, jfix2, ra.x[:6 * nv].copy(), a.nfev)
        rec['frozen_G_at_free_end'] = {'r2': 2 * rb2.cost, 'nfev': int(rb2.nfev), 'status': int(rb2.status)}
        # Jacobian singular values (smallest) at free end, G-free problem
        J = pb.jac(ra.x)
        sv = np.linalg.svd(J, compute_uv=False)
        rec['free_end_smallest_sv'] = [float(v) for v in sv[-12:]]
        # per-constraint largest residual component at free end
        rvec = pb.fun(ra.x)
        rec['free_end_max_abs_residual'] = float(np.max(np.abs(rvec)))
        out['points'].append(rec)
        print(f'[{time.time()-t0:.0f}s] seed {seed}: start r2 {c0:.2e} spread {sp0:.2f} | free -> r2 {2*ra.cost:.2e} '
              f'spread {spa:.2f} s {np.round(sa,2)} | frozenG(start) -> {2*rb.cost:.2e} | frozenG(free end) -> '
              f'{2*rb2.cost:.2e}', flush=True)
        json.dump(out, open(a.out, 'w'), indent=1)
    out['seconds'] = round(time.time() - t0, 1)
    json.dump(out, open(a.out, 'w'), indent=1)


if __name__ == '__main__':
    main()
