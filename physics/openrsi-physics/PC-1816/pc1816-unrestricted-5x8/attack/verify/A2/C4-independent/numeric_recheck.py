#!/usr/bin/env python3
"""Independent numerical re-check of the region minima of the 10 'numerical' 4x11 cores.

Same objective as the track (real3/region_real residual system, written afresh here):
  for each used Alice setting x: phi_{x,i}^* phi_{x,j} - delta_ij (i<=j; Re, and Im for i<j)
  for each core edge (u,v):        phi_u^* G phi_v               (Re, Im)
  G = diag(1, s2^2, s3^2), 1 >= s2 >= s3, s2 + s3 >= 1 (closure), s3 >= 1/(2m), m = 15.
Different optimizer: scipy least_squares method='trf' (bounded), own analytic Jacobian, own seeds.
Mode 'fixed': state fixed at given (s2, s3).  Mode 'free': state optimized over the closed region
via s3 in [1/2m, 1], s2 = lo + (1 - lo) tau, lo = max(s3, 1 - s3), tau in [0, 1].
"""
import json
import os
import sys
import time

import numpy as np
from scipy.optimize import least_squares

HERE = os.path.dirname(os.path.abspath(__file__))
ARCHIVED = os.path.normpath(os.path.join(HERE, '../../../../nonmax/results/cegar_P4B11_state.json'))


class Core:
    def __init__(self, edges):
        parts = sorted({u[0] for e in edges for u in e})
        mp = {p: k for k, p in enumerate(parts)}
        self.Pc = len(parts)
        self.nv = 3 * self.Pc
        rows = []  # (a, b, kind, delta) kind 0: identity metric, 1: G metric
        for x in range(self.Pc):
            for i in range(3):
                for j in range(i, 3):
                    rows.append((3 * x + i, 3 * x + j, 0, 1.0 if i == j else 0.0))
        for (x, i), (y, j) in edges:
            rows.append((3 * mp[x] + i, 3 * mp[y] + j, 1, 0.0))
        self.a = np.array([r[0] for r in rows])
        self.b = np.array([r[1] for r in rows])
        self.kind = np.array([r[2] for r in rows])
        self.delta = np.array([r[3] for r in rows])
        self.offd = self.a != self.b
        self.nr = len(rows) + int(self.offd.sum())
        self.nx = 6 * self.nv

    def unpack(self, z):
        X = z[:3 * self.nv].reshape(self.nv, 3)
        Y = z[3 * self.nv:6 * self.nv].reshape(self.nv, 3)
        return X + 1j * Y

    def residual_jac(self, z, g, dg=None):
        """g: metric diagonal (3,), dg: (k,3) derivative of g wrt k state params (or None)."""
        phi = self.unpack(z)
        W = np.where(self.kind[:, None] == 1, g[None, :], 1.0)
        A = phi[self.a]
        Bv = phi[self.b]
        val = np.sum(A.conj() * W * Bv, axis=1) - self.delta
        res = np.concatenate([val.real, val[self.offd].imag])
        nst = 0 if dg is None else dg.shape[0]
        J = np.zeros((self.nr, self.nx + nst))
        nrow = len(self.a)
        offrows = np.nonzero(self.offd)[0]
        imrow = np.full(nrow, -1)
        imrow[offrows] = nrow + np.arange(len(offrows))
        nv = self.nv
        for p in range(nrow):
            a, b = self.a[p], self.b[p]
            w = W[p]
            if a == b:
                # Re: sum w |phi_k|^2
                J[p, 3 * a:3 * a + 3] += 2 * w * phi[a].real
                J[p, 3 * nv + 3 * a:3 * nv + 3 * a + 3] += 2 * w * phi[a].imag
            else:
                da_x = w * phi[b]              # d/dRe(a_k)
                da_y = -1j * w * phi[b]        # d/dIm(a_k)
                db_x = w * phi[a].conj()       # d/dRe(b_k)
                db_y = 1j * w * phi[a].conj()  # d/dIm(b_k)
                for rr, f in ((p, np.real), (imrow[p], np.imag)):
                    J[rr, 3 * a:3 * a + 3] += f(da_x)
                    J[rr, 3 * nv + 3 * a:3 * nv + 3 * a + 3] += f(da_y)
                    J[rr, 3 * b:3 * b + 3] += f(db_x)
                    J[rr, 3 * nv + 3 * b:3 * nv + 3 * b + 3] += f(db_y)
            if nst and self.kind[p] == 1:
                for q in range(nst):
                    dv = np.sum(phi[a].conj() * dg[q] * phi[b])
                    J[p, self.nx + q] += dv.real
                    if a != b:
                        J[imrow[p], self.nx + q] += dv.imag
        return res, J


def state_free(t, m):
    s3min = 1.0 / (2 * m)
    s3, tau = t
    if s3 >= 0.5:
        lo, dlo = s3, 1.0
    else:
        lo, dlo = 1 - s3, -1.0
    s2 = lo + (1 - lo) * tau
    ds2_ds3 = dlo * (1 - tau)
    ds2_dtau = 1 - lo
    g = np.array([1.0, s2 ** 2, s3 ** 2])
    dg = np.array([[0.0, 2 * s2 * ds2_ds3, 2 * s3], [0.0, 2 * s2 * ds2_dtau, 0.0]])
    return g, dg, s2, s3


def solve_fixed(core, s2, s3, rng, nfev):
    g = np.array([1.0, s2 ** 2, s3 ** 2])
    z0 = rng.normal(size=core.nx) / np.sqrt(3)
    f = lambda z: core.residual_jac(z, g)[0]
    jac = lambda z: core.residual_jac(z, g)[1]
    r = least_squares(f, z0, jac=jac, method='trf', xtol=1e-15, ftol=1e-15, gtol=1e-15, max_nfev=nfev)
    return float(np.sum(r.fun ** 2)), r.x


def solve_free(core, m, rng, nfev):
    z0 = rng.normal(size=core.nx) / np.sqrt(3)
    s3min = 1.0 / (2 * m)
    t0 = np.array([rng.uniform(s3min, 1.0), rng.uniform(0, 1)])
    x0 = np.concatenate([z0, t0])
    lb = np.concatenate([np.full(core.nx, -np.inf), [s3min, 0.0]])
    ub = np.concatenate([np.full(core.nx, np.inf), [1.0, 1.0]])

    def f(x):
        g, dg, _, _ = state_free(x[core.nx:], m)
        return core.residual_jac(x[:core.nx], g)[0]

    def jac(x):
        g, dg, _, _ = state_free(x[core.nx:], m)
        return core.residual_jac(x[:core.nx], g, dg)[1]

    r = least_squares(f, x0, jac=jac, bounds=(lb, ub), method='trf', xtol=1e-15, ftol=1e-15, gtol=1e-15,
                      max_nfev=nfev)
    _, _, s2, s3 = state_free(r.x[core.nx:], m)
    return float(np.sum(r.fun ** 2)), s2, s3


def main():
    mode = sys.argv[1]
    cores = json.load(open(ARCHIVED))['cores']
    rng = np.random.default_rng(int(sys.argv[2]) if len(sys.argv) > 2 else 777)
    out_path = os.path.join(HERE, 'results', f'numeric_{mode}.json')
    out = {}
    if mode == 'gradcheck':
        C = Core([tuple(map(tuple, e)) for e in cores[15]])
        z = rng.normal(size=C.nx)
        g, dg, _, _ = state_free(np.array([0.05, 0.3]), 15)
        r0, J = C.residual_jac(z, g, dg)
        Jn = np.zeros_like(J)
        x = np.concatenate([z, [0.05, 0.3]])
        h = 1e-6
        for k in range(len(x)):
            xp = x.copy(); xp[k] += h
            xm = x.copy(); xm[k] -= h
            gp, _, _, _ = state_free(xp[C.nx:], 15)
            gm, _, _, _ = state_free(xm[C.nx:], 15)
            Jn[:, k] = (C.residual_jac(xp[:C.nx], gp)[0] - C.residual_jac(xm[:C.nx], gm)[0]) / (2 * h)
        print('max |J - Jnum| =', np.abs(J - Jn).max())
        return
    if mode == 'fixed':
        # (core, s2) at s3 = 1/30: reported minimizer locations, plus the corners of the 2m edge
        targets = {13: [0.971753, 1 - 1 / 30, 1.0], 15: [0.966809, 1 - 1 / 30, 1.0],
                   16: [0.966875, 1 - 1 / 30, 1.0]}
        starts, nfev = int(sys.argv[3]) if len(sys.argv) > 3 else 24, 6000
        for k, s2s in targets.items():
            C = Core([tuple(map(tuple, e)) for e in cores[k]])
            out[k] = {}
            for s2 in s2s:
                t = time.time()
                vals = sorted(solve_fixed(C, s2, 1 / 30, rng, nfev)[0] for _ in range(starts))
                out[k][f'{s2:.6f}'] = {'min': vals[0], 'q25': vals[len(vals) // 4], 'starts': starts,
                                      'nfev': nfev, 'seconds': round(time.time() - t, 1)}
                print(k, f'{s2:.6f}', f'min {vals[0]:.4e}', f'q25 {vals[len(vals)//4]:.4e}',
                      f'{time.time()-t:.0f}s', flush=True)
                json.dump(out, open(out_path, 'w'), indent=1)
    if mode == 'free':
        ten = [5, 6, 8, 10, 13, 15, 16, 17, 24, 27]
        starts, nfev = int(sys.argv[3]) if len(sys.argv) > 3 else 16, 6000
        for k in ten:
            C = Core([tuple(map(tuple, e)) for e in cores[k]])
            t = time.time()
            runs = sorted((solve_free(C, 15, rng, nfev) for _ in range(starts)), key=lambda r: r[0])
            best = runs[0]
            out[k] = {'min': float(best[0]), 's2': float(best[1]), 's3': float(best[2]),
                      'on_2m_edge': bool(abs(best[2] - 1 / 30) < 1e-9),
                      'top3': [[float(v) for v in r] for r in runs[:3]], 'starts': starts, 'nfev': nfev,
                      'seconds': round(time.time() - t, 1)}
            print(k, f'min {best[0]:.4e} at s2={best[1]:.6f} s3={best[2]:.6f}', f'{time.time()-t:.0f}s', flush=True)
            json.dump(out, open(out_path, 'w'), indent=1)


if __name__ == '__main__':
    main()
