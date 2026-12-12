#!/usr/bin/env python3
"""High-precision Gauss-Newton (min-norm) refinement of the box realizations found by
indep_real.py.  Unknowns: Cayley increments of each Alice unitary (exactly unitary updates)
and the two free diagonal entries g2, g3 of G = diag(1, g2, g3) (no box at all here).
Residuals: Re/Im of phi_u^* G phi_v on every core edge (unnormalized; same zero set).
Quadratic decrease of the residual (e.g. 1e-16 -> 1e-32 -> 1e-64 at 100 digits) with a
Jacobian of full row rank is strong numerical evidence of an exact realization nearby.
Reports at the refined point: residual history, sigma_min of the Jacobian (double), the
sorted Schmidt amplitudes, the triangle slack s2 + s3 - s1, s1/s3, and the least
cross-setting ray distance 1 - |<phi_u, phi_v>|^2 (all vertices / vertices on core edges).

Usage: python -B mp_refine.py results/indep_run1.jsonl ../../../state/cegar5x8/results/state.json --out results/mp_refine2.json
"""
import json
import sys

import mpmath as mp
import numpy as np

sys.path.insert(0, __import__('os').path.dirname(__import__('os').path.abspath(__file__)))
import indep_real as R  # noqa: E402

mp.mp.dps = 80

EBmp = [[[mp.mpc(complex(R.EB[k, a, b])) for b in range(3)] for a in range(3)] for k in range(9)]


def matmul(A, B):
    return [[mp.fsum(A[i][k] * B[k][j] for k in range(3)) for j in range(3)] for i in range(3)]


def cayley(A):
    I = mp.eye(3)
    Am = mp.matrix(A)
    Cm = (I - Am) * mp.inverse(I + Am)
    return [[Cm[i, j] for j in range(3)] for i in range(3)]


def residual(core, U, g):
    r = []
    for e in range(core.E):
        x, i, y, j = core.ux[e], core.ui[e], core.vx[e], core.vi[e]
        val = mp.fsum(mp.conj(U[x][a][i]) * g[a] * U[y][a][j] for a in range(3))
        r.extend([mp.re(val), mp.im(val)])
    return r


def jacobian(core, U, g):
    P = core.P
    n = 9 * P + 2
    # dU_x/dp_k = -2 U_x E_k
    dU = [[matmul(U[x], [[-2 * EBmp[k][a][b] for b in range(3)] for a in range(3)]) for k in range(9)] for x in range(P)]
    rows = []
    for e in range(core.E):
        x, i, y, j = core.ux[e], core.ui[e], core.vx[e], core.vi[e]
        row = [mp.mpc(0)] * n
        for k in range(9):
            row[9 * x + k] += mp.fsum(mp.conj(dU[x][k][a][i]) * g[a] * U[y][a][j] for a in range(3))
            row[9 * y + k] += mp.fsum(mp.conj(U[x][a][i]) * g[a] * dU[y][k][a][j] for a in range(3))
        for l, a in enumerate((1, 2)):
            row[9 * P + l] = mp.conj(U[x][a][i]) * U[y][a][j]
        rows.append([mp.re(v) for v in row])
        rows.append([mp.im(v) for v in row])
    return mp.matrix(rows)


def refine(core, Unp, gnp, steps=14):
    P = core.P
    U = [[[mp.mpc(complex(Unp[x][a][b])) for b in range(3)] for a in range(3)] for x in range(P)]
    g = [mp.mpf(1), mp.mpf(float(gnp[1] / gnp[0])), mp.mpf(float(gnp[2] / gnp[0]))]
    # make every Alice basis EXACTLY unitary at working precision (Gram-Schmidt in mpmath)
    for x in range(P):
        cols = []
        for i in range(3):
            v = [U[x][a][i] for a in range(3)]
            for c in cols:
                ip = mp.fsum(mp.conj(c[a]) * v[a] for a in range(3))
                v = [v[a] - ip * c[a] for a in range(3)]
            nv = mp.sqrt(mp.fsum(abs(v[a]) ** 2 for a in range(3)))
            cols.append([v[a] / nv for a in range(3)])
        U[x] = [[cols[i][a] for i in range(3)] for a in range(3)]
    hist = []
    r = residual(core, U, g)
    nr = mp.sqrt(mp.fsum(v * v for v in r))
    hist.append(float(mp.log10(nr)) if nr > 0 else -999.0)
    for s in range(steps):
        if nr < mp.mpf(10) ** (-(mp.mp.dps - 8)):
            break
        J = jacobian(core, U, g)
        rv = mp.matrix(r)
        JJ0 = J * J.T
        mu = nr                       # Levenberg-Marquardt with mu = ||r|| (rank-deficient rows)
        for attempt in range(12):
            JJ = JJ0.copy()
            for q in range(JJ.rows):
                JJ[q, q] += mu
            y = mp.lu_solve(JJ, rv)
            d = -(J.T * y)
            U2 = []
            for x in range(P):
                A = [[mp.fsum(d[9 * x + k] * EBmp[k][a][b] for k in range(9)) for b in range(3)] for a in range(3)]
                U2.append(matmul(U[x], cayley(A)))
            g2 = [g[0], g[1] + d[9 * P], g[2] + d[9 * P + 1]]
            r2 = residual(core, U2, g2)
            nr2 = mp.sqrt(mp.fsum(v * v for v in r2))
            if nr2 < nr and g2[1] > 0 and g2[2] > 0:
                U, g, r, nr = U2, g2, r2, nr2
                break
            mu *= 100
        hist.append(float(mp.log10(nr)) if nr > 0 else -999.0)
    uerr = mp.mpf(0)
    for x in range(P):
        for i in range(3):
            for j in range(3):
                ip = mp.fsum(mp.conj(U[x][a][i]) * U[x][a][j] for a in range(3)) - (1 if i == j else 0)
                uerr = max(uerr, abs(ip))
    J = jacobian(core, U, g)
    Jd = np.array([[float(J[i, j]) for j in range(J.cols)] for i in range(J.rows)])
    sv = np.linalg.svd(Jd, compute_uv=False)
    gf = np.array([float(v) for v in g])
    Uf = np.array([[[complex(U[x][a][b]) for b in range(3)] for a in range(3)] for x in range(P)])
    unit_err = max(float(np.abs(Uf[x].conj().T @ Uf[x] - np.eye(3)).max()) for x in range(P))
    s = R.amplitudes(gf)
    ra, ru, pu = R.ray_stats(core, Uf)
    # exact-arithmetic-free sanity: residual in high precision at the end
    return {'log10_resid_history': hist, 'J_sigma_min': float(sv[-1]), 'J_rows': int(Jd.shape[0]),
            'J_cols': int(Jd.shape[1]), 'g': gf.tolist(), 'g_positive': bool(np.all(gf > 0)),
            'amp': s.tolist(), 'slack': float(s[1] + s[2] - 1), 's1/s3': float(1 / s[2]),
            'log_g_range': float(np.log(gf.max() / gf.min())), 'unitarity_err_double': unit_err, 'log10_unitarity_err_mp': float(mp.log10(uerr)) if uerr > 0 else -999.0,
            'min_ray_dist_all': float(ra), 'min_ray_dist_edges': float(ru), 'closest_pair': pu}


def main():
    import argparse
    ap = argparse.ArgumentParser()
    ap.add_argument('jsonl')
    ap.add_argument('state')
    ap.add_argument('--out', required=True)
    ap.add_argument('--only', default='')
    a = ap.parse_args()
    st = json.load(open(a.state))
    rows = [json.loads(l) for l in open(a.jsonl)]
    if a.only:
        keep = set(int(x) for x in a.only.split(','))
        rows = [r for r in rows if r['core'] in keep]
    out = []
    for r in sorted(rows, key=lambda r: r['core']):
        b = r['box_best']
        if not r['box_realized']:
            continue
        core = R.Core([tuple(map(tuple, e)) for e in st['cores'][r['core']]])
        Unp = np.array([[[z[0] + 1j * z[1] for z in row] for row in Ux] for Ux in b['U']])
        res = refine(core, Unp, np.array(b['g']))
        res['core'] = r['core']
        out.append(res)
        print(r['core'], 'hist', [round(h, 1) for h in res['log10_resid_history']], 'sigmin %.2e' % res['J_sigma_min'],
              'slack %.3f' % res['slack'], 'logg %.2f' % res['log_g_range'], 'ray_e %.1e ray_all %.1e' % (
                  res['min_ray_dist_edges'], res['min_ray_dist_all']), flush=True)
        json.dump(out, open(a.out, 'w'), indent=1)


if __name__ == '__main__':
    main()
