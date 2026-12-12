#!/usr/bin/env python3
"""Second independent optimizer for claim C8: soft-constraint residual (own implementation),
scipy least_squares 'trf' with EXPLICIT box bounds on the state variables (s3, w) in
[1/(2m), 1] x [0, 1], s2 = lo + w (1 - lo), lo = max(s3, 1 - s3) (closed admissible region).
Residuals: Re/Im of phi_{x,i}^* phi_{x,j} - delta_ij (i <= j) and of phi_u^* G phi_v (edges),
G = diag(1, s2^2, s3^2).  Reported cost = own exact-unitary edge cost after polar
orthonormalization (c8lm.Model.cost), plus the soft cost.
Usage: c8trf.py <core> <starts> <seed0> <nfev1> <keep> <nfev2> <perm_frac> <out.json>
  perm_frac: fraction of starts in which one random Alice setting starts as a phased
  permutation matrix (an eigenbasis of G), the remaining settings Haar-random.
"""
import json
import sys
import time

import numpy as np
from scipy.optimize import least_squares

sys.path.insert(0, '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/attack/verify/A2/C8-independent')
from c8lm import load_core, Model, haar, state_of, S3MIN, M  # noqa: E402


class Soft:
    def __init__(self, edges, P):
        self.P = P
        nv = 3 * P
        self.nv = nv
        pa, pb, kind, off = [], [], [], []
        for x in range(P):
            for i in range(3):
                for j in range(i, 3):
                    pa.append(3 * x + i); pb.append(3 * x + j); kind.append(0); off.append(1.0 if i == j else 0.0)
        for (x, i), (y, j) in edges:
            pa.append(3 * x + i); pb.append(3 * y + j); kind.append(1); off.append(0.0)
        self.pa, self.pb, self.kind, self.off = map(np.array, (pa, pb, kind, off))
        self.diag = self.pa == self.pb
        self.nd = ~self.diag
        self.np_ = len(pa)
        self.m = self.np_ + int(self.nd.sum())
        self.n = 6 * nv + 2

    def unpack(self, z):
        nv = self.nv
        V = z[:3 * nv].reshape(nv, 3) + 1j * z[3 * nv:6 * nv].reshape(nv, 3)
        s3, w = z[6 * nv], z[6 * nv + 1]
        s2, d23, d2w = state_of(s3, w)
        return V, s2, s3, d23, d2w

    def fun(self, z):
        V, s2, s3, _, _ = self.unpack(z)
        g = np.array([1.0, s2 * s2, s3 * s3])
        W = np.where(self.kind[:, None] == 1, g[None, :], 1.0)
        f = np.sum(np.conj(V[self.pa]) * W * V[self.pb], axis=1) - self.off
        return np.concatenate([f.real, f[self.nd].imag])

    def jac(self, z):
        V, s2, s3, d23, d2w = self.unpack(z)
        nv = self.nv
        g = np.array([1.0, s2 * s2, s3 * s3])
        W = np.where(self.kind[:, None] == 1, g[None, :], 1.0)
        A, B = V[self.pa], V[self.pb]
        Jc = np.zeros((self.np_, self.n), complex)
        rows = np.arange(self.np_)[:, None]
        k3 = np.arange(3)
        # d/d Re a = W b ; d/d Im a = -i W b ; d/d Re b = W conj(a) ; d/d Im b = i W conj(a)
        np.add.at(Jc, (rows, 3 * self.pa[:, None] + k3), W * B)
        np.add.at(Jc, (rows, 3 * nv + 3 * self.pa[:, None] + k3), -1j * W * B)
        np.add.at(Jc, (rows, 3 * self.pb[:, None] + k3), W * np.conj(A))
        np.add.at(Jc, (rows, 3 * nv + 3 * self.pb[:, None] + k3), 1j * W * np.conj(A))
        e = self.kind == 1
        df2 = np.conj(A[:, 1]) * 2 * s2 * B[:, 1]
        df3 = np.conj(A[:, 2]) * 2 * s3 * B[:, 2]
        Jc[e, 6 * nv] = (df3 + df2 * d23)[e]
        Jc[e, 6 * nv + 1] = (df2 * d2w)[e]
        return np.vstack([Jc.real, Jc[self.nd].imag])


def to_U(z, P):
    nv = 3 * P
    V = z[:3 * nv].reshape(nv, 3) + 1j * z[3 * nv:6 * nv].reshape(nv, 3)
    U = np.array([V[3 * x:3 * x + 3].T for x in range(P)])
    W_, _, Vh = np.linalg.svd(U)
    return W_ @ Vh


def start(rng, P, perm):
    Us = [haar(rng) for _ in range(P)]
    if perm:
        x = rng.integers(P)
        Pm = np.eye(3)[rng.permutation(3)]
        Us[x] = Pm * np.exp(2j * np.pi * rng.random(3))[None, :]
    V = np.concatenate([U.T for U in Us])
    if rng.random() < 0.5:
        s3 = S3MIN + abs(rng.normal(scale=0.01))
    else:
        s3 = rng.uniform(S3MIN, 1.0)
    s3 = min(s3, 1.0)
    return np.concatenate([V.real.ravel(), V.imag.ravel(), [s3, rng.uniform(0, 1)]])


def main(core, starts, seed0, nfev1, keep, nfev2, perm_frac, out):
    edges, P = load_core(core)
    so = Soft(edges, P)
    mo = Model(edges, P)
    lb = np.full(so.n, -np.inf); ub = np.full(so.n, np.inf)
    lb[-2], ub[-2] = S3MIN, 1.0
    lb[-1], ub[-1] = 0.0, 1.0
    t0 = time.time()
    recs, pts = [], []

    def evaluate(z):
        U = to_U(z, P)
        V, s2, s3, _, _ = so.unpack(z)
        return mo.cost(U, s2, s3), float(np.sum(so.fun(z) ** 2)), s2, s3

    def dump(stage, pol):
        cs = sorted(r['cost_polar'] for r in recs)
        json.dump({'core': core, 'method': 'soft residual + scipy trf with box bounds on (s3,w)',
                   'stage': stage, 'starts_done': len(recs), 'nfev1': nfev1, 'keep': keep, 'nfev2': nfev2,
                   'seed0': seed0, 'perm_frac': perm_frac, 'elapsed_s': time.time() - t0,
                   'stage1_sorted_first20': cs[:20],
                   'stage1_n_below': {t: int(sum(c < 10.0 ** -t for c in cs)) for t in (12, 14, 16, 17, 18, 20)},
                   'polished': pol,
                   'overall_min_cost_polar': min(cs + [p['cost_polar'] for p in pol]) if cs else None,
                   'records': recs}, open(out, 'w'))

    for k in range(starts):
        rng = np.random.default_rng(seed0 + k)
        perm = rng.random() < perm_frac
        z0 = start(rng, P, perm)
        try:
            res = least_squares(so.fun, z0, jac=so.jac, bounds=(lb, ub), method='trf', x_scale='jac',
                                xtol=1e-15, ftol=1e-15, gtol=1e-15, max_nfev=nfev1)
            z = res.x
            c, cs_, s2, s3 = evaluate(z)
        except Exception as ex:   # noqa: BLE001
            c, cs_, s2, s3, z = np.inf, np.inf, np.nan, np.nan, None
        recs.append({'seed': seed0 + k, 'perm_start': bool(perm), 'cost_polar': c, 'cost_soft': cs_,
                     's2': s2, 's3': s3, 'tri_slack': s2 + s3 - 1})
        if z is not None:
            pts.append((c, z, seed0 + k))
        if k % 10 == 9:
            dump(1, [])
    pts.sort(key=lambda p: p[0])
    pol = []
    for c0, z, sd in pts[:keep]:
        res = least_squares(so.fun, z, jac=so.jac, bounds=(lb, ub), method='trf', x_scale='jac',
                            xtol=1e-15, ftol=1e-15, gtol=1e-15, max_nfev=nfev2)
        c, cs_, s2, s3 = evaluate(res.x)
        pol.append({'seed': sd, 'stage1_cost_polar': c0, 'cost_polar': c, 'cost_soft': cs_, 's2': s2, 's3': s3,
                    'tri_slack': s2 + s3 - 1, 's3_minus_1/2m': s3 - S3MIN, 'nfev': int(res.nfev)})
        dump(2, pol)
    dump(2, pol)


if __name__ == '__main__':
    a = sys.argv
    main(int(a[1]), int(a[2]), int(a[3]), int(a[4]), int(a[5]), int(a[6]), float(a[7]), a[8])
