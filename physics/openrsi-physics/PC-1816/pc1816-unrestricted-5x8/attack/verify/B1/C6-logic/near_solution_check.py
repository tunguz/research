#!/usr/bin/env python3
"""Numerical consistency check (not part of the proof) for claim C6, P4 core 1.

Re-runs the archived realizer (nonmax/real3.py, imported read-only) on core 1 at several conditioning
bounds SMAX, and at each best near-solution evaluates the certificate's quantities:
  B = matrix of K = G^-1 in the K-orthonormal basis of setting 3 (steered vectors Lambda conj(phi)),
  r0 = (B^2)_02, r2 (certificate residual 2), and RHS = d1 det B + m01|B02|^2 + d1 d2(|B01|^2+|B02|^2) + d0 d2|B01|^2.
All are homogeneous of degree 2 / 4 in B, so they are reported normalised by ||B||^2 / ||B||^4.
Expectation if the certificate is right: the near-solutions can only make the normalised RHS small by
driving B towards singularity (det B / ||B||^3 -> 0), i.e. by degenerating the state.
"""
import json
import os
import sys
from multiprocessing import Pool

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '../../../../nonmax'))
import real3 as R3  # noqa: E402

STATE = os.path.join(HERE, '../../../../nonmax/results/cegar_P4B11_state.json')


def work(args):
    edges, seed, smax, nfev = args
    R3.SMAX = smax
    pb = R3.Problem(4, edges)
    rng = np.random.default_rng(seed)
    z0 = pb.start(rng)
    from scipy.optimize import least_squares
    r = least_squares(pb.fun, z0, jac=pb.jac, method='lm', xtol=1e-15, ftol=1e-15, gtol=1e-15, max_nfev=nfev)
    return 2 * r.cost, r.x.tolist(), seed


def analyse(z, smax):
    R3.SMAX = smax
    pb = R3.Problem(4, [])
    V, g, _ = pb.split(np.array(z))
    lam = np.sqrt(g)
    K = np.diag(1.0 / g)
    X = {(x, i): lam * np.conj(V[3 * x + i]) for x in range(4) for i in range(3)}
    # K-normalise setting-3 steered vectors (they are only approximately K-orthonormal)
    F = np.array([X[(3, i)] / np.sqrt(np.real(np.vdot(X[(3, i)], K @ X[(3, i)]))) for i in range(3)]).T
    Bm = np.linalg.solve(F, K @ F)
    herm_err = np.linalg.norm(Bm - Bm.conj().T) / np.linalg.norm(Bm)
    Bm = (Bm + Bm.conj().T) / 2
    nb = np.linalg.norm(Bm, 2)
    d = np.real(np.diag(Bm))
    B01, B02, B12 = Bm[0, 1], Bm[0, 2], Bm[1, 2]
    det = np.real(np.linalg.det(Bm))
    m01 = d[0] * d[1] - abs(B01) ** 2
    r0 = (Bm @ Bm)[0, 2]
    r2 = (d[1] ** 2 + abs(B01) ** 2) * (d[0] * d[2] - abs(B02) ** 2) + d[1] * B01 * B12 * np.conj(B02) - d[0] * d[1] * abs(B12) ** 2
    lhs = d[1] * np.real(np.conj(B02) * r0) + np.real(r2)
    rhs = d[1] * det + m01 * abs(B02) ** 2 + d[1] * d[2] * (abs(B01) ** 2 + abs(B02) ** 2) + d[0] * d[2] * abs(B01) ** 2
    ev = np.linalg.eigvalsh(Bm)
    # scale-invariant (cosine) violations of the actual near-solution vectors
    core = [tuple(map(tuple, e)) for e in json.load(open(STATE))['cores'][1]]
    def kn(x):
        return np.sqrt(np.real(np.vdot(x, K @ x)))
    cos_edges = max(abs(np.vdot(X[u], X[v])) / (np.linalg.norm(X[u]) * np.linalg.norm(X[v])) for u, v in core)
    cos_sets = max(abs(np.vdot(X[(x, i)], K @ X[(x, j)])) / (kn(X[(x, i)]) * kn(X[(x, j)]))
                   for x in range(4) for i in range(3) for j in range(i + 1, 3))
    abs_edges = max(abs(np.vdot(X[u], X[v])) for u, v in core)
    s = np.log(g[1:])
    return dict(s=s.tolist(), K_eig_ratio=float(ev[-1] / ev[0]), herm_err=float(herm_err),
                max_abs_edge=float(abs_edges), max_cos_edge=float(cos_edges), max_cos_setting=float(cos_sets),
                r0_norm=float(abs(r0) / nb ** 2), r2_norm=float(abs(r2) / nb ** 4),
                lhs_norm=float(lhs / nb ** 4), rhs_norm=float(rhs / nb ** 4),
                d1det_norm=float(d[1] * det / nb ** 4), det_norm=float(det / nb ** 3))


if __name__ == '__main__':
    core = [tuple(map(tuple, e)) for e in json.load(open(STATE))['cores'][1]]
    nseeds = int(sys.argv[1]) if len(sys.argv) > 1 else 8
    nfev = int(sys.argv[2]) if len(sys.argv) > 2 else 20000
    out = {}
    with Pool(2) as pool:
        for smax in (2.0, 4.0, 6.0, 9.0):
            res = pool.map(work, [(core, 100 + k, smax, nfev) for k in range(nseeds)])
            c, z, seed = min(res, key=lambda t: t[0])
            info = analyse(z, smax)
            info.update(best_residual_sq=c, seed=seed, nseeds=nseeds, nfev=nfev)
            out[str(smax)] = info
            print(f'SMAX {smax}: best sum-sq residual {c:.2e} (seed {seed}); ' +
                  ', '.join(f'{k}={v:.3g}' if isinstance(v, float) else f'{k}={v}' for k, v in info.items()
                            if k not in ('best_residual_sq', 'seed', 'nseeds', 'nfev')), flush=True)
            json.dump(out, open(os.path.join(HERE, 'near_solution_check.json'), 'w'), indent=1)
