#!/usr/bin/env python3
"""C5 independent check, part 5 (NUMERICAL, own code): adversarial re-test of the weakest archived
5x8 cores (least region_real residuals, closest to the 1e-20 acceptance threshold) with an
independently written solver:
  * my own vectorized residual + analytic Jacobian (free complex vectors, orthonormality rows,
    G-adjacency rows), written from the definitions (not copied from region_real);
  * a different state map with BOX parameters (p, q) in [0,1]^2:
        s2 = 1/2 + p/2,  lo = max(1 - s2, h),  s3 = lo + q (s2 - lo)       (s1 = 1, h = 1/(2m))
    handled by trust-region-reflective bounds (scipy 'trf'), not by a sin^2 substitution;
  * my own random starts (seeds disjoint from the track's).
Accept a realization only if residual^2 < 1e-20 AND triangle slack s2 + s3 - 1 > 1e-8.
Usage: my_realizer2.py <source B8|P4B11> <m> <starts> <nfev> <out.json> core_idx [core_idx ...]
"""
import json
import os
import sys
import time

for k in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'MKL_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS'):
    os.environ[k] = '1'
import numpy as np  # noqa: E402
from scipy.optimize import least_squares  # noqa: E402

ROOT = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8'


class Mine:
    def __init__(self, P, E, m):
        self.P, self.m, self.h = P, m, 1.0 / (2 * m)
        self.nv = 3 * P
        pr = []
        for x in range(P):
            for i in range(3):
                for j in range(i, 3):
                    pr.append((3 * x + i, 3 * x + j, 0, 1.0 if i == j else 0.0))
        for (x, i), (y, j) in E:
            pr.append((3 * x + i, 3 * y + j, 1, 0.0))
        self.ia = np.array([p[0] for p in pr])
        self.ib = np.array([p[1] for p in pr])
        self.kd = np.array([p[2] for p in pr])
        self.off = np.array([p[3] for p in pr])
        self.cplx = self.ia != self.ib
        self.nrow = len(pr) + int(self.cplx.sum())
        self.n = 6 * self.nv + 2

    def st(self, p, q):
        s2 = 0.5 + 0.5 * p
        if 1.0 - s2 > self.h:
            lo, dlo = 1.0 - s2, -0.5
        else:
            lo, dlo = self.h, 0.0
        s3 = lo + q * (s2 - lo)
        ds3dp = dlo * (1 - q) + q * 0.5
        ds3dq = s2 - lo
        g = np.array([1.0, s2 * s2, s3 * s3])
        dg = np.array([[0.0, 2 * s2 * 0.5, 2 * s3 * ds3dp], [0.0, 0.0, 2 * s3 * ds3dq]])
        return g, dg, (s2, s3)

    def unpack(self, x):
        nv = self.nv
        V = (x[:3 * nv] + 1j * x[3 * nv:6 * nv]).reshape(nv, 3)
        return V, x[6 * nv], x[6 * nv + 1]

    def vals(self, x):
        V, p, q = self.unpack(x)
        g, dg, _ = self.st(p, q)
        W = np.where(self.kd[:, None] == 1, g[None, :], 1.0)
        A, B = V[self.ia], V[self.ib]
        val = np.sum(A.conj() * W * B, axis=1) - self.off
        return val, A, B, W, dg

    def fun(self, x):
        val = self.vals(x)[0]
        return np.concatenate([val.real, val[self.cplx].imag])

    def jac(self, x):
        val, A, B, W, dg = self.vals(x)
        nv, npr = self.nv, len(val)
        Jc = np.zeros((npr, self.n), complex)        # derivative of the complex value
        rows = np.arange(npr)
        for k in range(3):
            np.add.at(Jc, (rows, 3 * self.ia + k), W[:, k] * B[:, k])
            np.add.at(Jc, (rows, 3 * nv + 3 * self.ia + k), -1j * W[:, k] * B[:, k])
            np.add.at(Jc, (rows, 3 * self.ib + k), W[:, k] * A[:, k].conj())
            np.add.at(Jc, (rows, 3 * nv + 3 * self.ib + k), 1j * W[:, k] * A[:, k].conj())
        G = self.kd == 1
        for l in range(2):
            Jc[G, 6 * nv + l] = np.sum(A[G].conj() * dg[l][None, :] * B[G], axis=1)
        return np.concatenate([Jc.real, Jc[self.cplx].imag])

    def start(self, rng):
        V = []
        for _ in range(self.P):
            Q, _ = np.linalg.qr(rng.normal(size=(3, 3)) + 1j * rng.normal(size=(3, 3)))
            V.extend(Q.T)
        V = np.array(V)
        return np.concatenate([V.real.ravel(), V.imag.ravel(), rng.uniform(0, 1, 2)])

    def solve(self, rng, nfev):
        x0 = self.start(rng)
        lb = np.full(self.n, -np.inf)
        ub = np.full(self.n, np.inf)
        lb[-2:], ub[-2:] = 0.0, 1.0
        fun = self.fun
        if self.nrow < self.n:      # pad (not needed for trf, kept for safety)
            pass
        r = least_squares(fun, x0, jac=self.jac, bounds=(lb, ub), method='trf', xtol=1e-15, ftol=1e-15,
                          gtol=1e-15, max_nfev=nfev, x_scale='jac')
        c = float(np.sum(fun(r.x) ** 2))
        _, _, (s2, s3) = self.st(r.x[-2], r.x[-1])
        return c, r.x, (s2, s3)


def main():
    src, m, starts, nfev, outp = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]), sys.argv[5]
    idx = [int(a) for a in sys.argv[6:]]
    stf = {'B8': 'cegar_B8_state.json', 'P4B11': 'cegar_P4B11_state.json'}[src]
    st = json.load(open(os.path.join(ROOT, 'nonmax/results', stf)))
    out = {}
    if os.path.exists(outp):
        out = json.load(open(outp))
    for ci in idx:
        E = [tuple(map(tuple, e)) for e in st['cores'][ci]]
        P = 1 + max(max(a[0], b[0]) for a, b in E)
        pb = Mine(P, E, m)
        # Jacobian self-check (central FD on my own residual)
        rng = np.random.default_rng(1)
        x = pb.start(rng)
        x[-2:] = [0.37, 0.61]
        J = pb.jac(x)
        Jn = np.zeros_like(J)
        for k in range(len(x)):
            e = np.zeros_like(x)
            e[k] = 1e-6
            Jn[:, k] = (pb.fun(x + e) - pb.fun(x - e)) / 2e-6
        jerr = float(np.max(np.abs(J - Jn)))
        rng = np.random.default_rng(424242 + ci)
        t0 = time.time()
        best = None
        n_sub = n_int = 0
        costs = []
        for k in range(starts):
            try:
                c, xx, (s2, s3) = pb.solve(rng, nfev)
            except Exception:          # e.g. LinAlgError (SVD did not converge) inside trf: skip start
                n_fail = locals().get('n_fail', 0) + 1
                continue
            costs.append(c)
            tri = s2 + s3 - 1.0
            if c < 1e-20:
                n_sub += 1
                if tri > 1e-8:
                    n_int += 1
            if best is None or c < best['cost']:
                best = dict(cost=c, s2=s2, s3=s3, tri=tri, bnd=s3 - 1.0 / (2 * m), start=k)
        rec = dict(failed_starts=starts - len(costs), core=ci, P=P, n_edges=len(E), jac_fd_err=jerr, starts=starts, nfev=nfev, best=best,
                   n_subtol=n_sub, n_interior_realizations=n_int, lowest5=sorted(costs)[:5],
                   median=float(np.median(costs)), sec=time.time() - t0)
        out[f'{src}_{ci}_m{m}'] = rec
        print(json.dumps(rec), flush=True)
        json.dump(out, open(outp, 'w'), indent=1)


if __name__ == '__main__':
    main()
