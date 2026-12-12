#!/usr/bin/env python3
"""High-precision (mpmath, 60 digits) refinement of double-precision realizations, state FIXED.

Mixed-precision Newton: residuals evaluated in mpmath from scratch (own loops: orthonormality
inside each Alice basis, G-adjacency phi_a^* G phi_b = 0 on every core edge), minimum-norm
correction from the double-precision Jacobian (region_real.Problem.jac without the two state
columns).  The state (s2, s3) is frozen at the double values found by the run (exact binary
values, so the triangle slack is known exactly).  If the residual falls to ~1e-50 this is strong
numerical evidence of an exact realization at that state.  It also reports, in high precision,
the least cross-setting ray distance 1 - |<u,v>|^2/(|u|^2|v|^2): an exact certificate that needs
distinct rays predicts that this stays at the noise level (~1e-50) after refinement; a refined
solution with residual ~1e-50 and all ray distances >> 1e-40 would contradict the certificate.

Usage: python -B hp_refine.py sample28.json delta_0.01 --cores 0,4,16,17 --out hp_refine.json
"""
import argparse
import json
import os
import sys

for _v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'MKL_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS'):
    os.environ[_v] = '1'
HERE = os.path.dirname(os.path.abspath(__file__))
sys.dont_write_bytecode = True
sys.path.insert(0, HERE)
import numpy as np  # noqa: E402
import mpmath as mp  # noqa: E402
from stress_c3 import make_problem, STATE, M, CG  # noqa: E402

mp.mp.dps = 60


def mp_residuals(X, g, P, edges):
    """Own residual list (complex mp numbers) from scratch: X[k] = 3 complex mp entries."""
    res = []
    for x in range(P):
        for i in range(3):
            for j in range(i, 3):
                a, b = X[3 * x + i], X[3 * x + j]
                res.append(('I', sum(mp.conj(a[k]) * b[k] for k in range(3)) - (1 if i == j else 0)))
    for (x, i), (y, j) in edges:
        a, b = X[3 * x + i], X[3 * y + j]
        res.append(('G', sum(mp.conj(a[k]) * g[k] * b[k] for k in range(3))))
    return res


def to_X(xr, nv):
    return [[mp.mpc(xr[3 * k + c], xr[3 * nv + 3 * k + c]) for c in range(3)] for k in range(nv)]


def refine(z, P, edges, delta, iters=8):
    pb = make_problem(P, edges, M, delta)
    nv = pb.nvec
    z = np.asarray(z, float)
    _, gd, _ = pb.split(z)
    g = [mp.mpf(1), mp.mpf(float(gd[1])), mp.mpf(float(gd[2]))]
    s2, s3 = mp.sqrt(g[1]), mp.sqrt(g[2])
    xr = [mp.mpf(float(t)) for t in z[:6 * nv]]
    hist = []
    for it in range(iters + 1):
        X = to_X(xr, nv)
        res = mp_residuals(X, g, P, edges)
        rmax = max(abs(v) for _, v in res)
        hist.append(float(mp.log10(rmax)) if rmax > 0 else -999.0)
        if it == iters or rmax < mp.mpf(10) ** -55:
            break
        # residual vector in region_real's row order (same equations: kind/ia/ib/off arrays)
        rv = np.zeros(pb.mcore)
        W = {0: [1, 1, 1], 1: g}
        for p in range(len(pb.kind)):
            a, b = X[pb.ia[p]], X[pb.ib[p]]
            w = W[int(pb.kind[p])]
            val = sum(mp.conj(a[k]) * w[k] * b[k] for k in range(3)) - pb.off[p]
            rv[pb.row_re[p]] = float(mp.re(val))
        nd_idx = np.nonzero(pb.nd)[0]
        for q, p in enumerate(nd_idx):
            a, b = X[pb.ia[p]], X[pb.ib[p]]
            w = W[int(pb.kind[p])]
            val = sum(mp.conj(a[k]) * w[k] * b[k] for k in range(3))
            rv[pb.row_im_nd[q]] = float(mp.im(val))
        zf = np.concatenate([np.array([float(t) for t in xr]), z[6 * nv:6 * nv + 2]])
        J = pb.jac(zf)[:pb.mcore, :6 * nv]
        dx = np.linalg.lstsq(J, rv, rcond=1e-12)[0]
        xr = [xi - mp.mpf(float(d)) for xi, d in zip(xr, dx)]
    X = to_X(xr, nv)
    # own final checks in high precision
    res = mp_residuals(X, g, P, edges)
    rI = max(abs(v) for k, v in res if k == 'I')
    rG = max([abs(v) for k, v in res if k == 'G'] or [mp.mpf(0)])
    dists = []
    for x in range(P):
        for y in range(x + 1, P):
            for i in range(3):
                for j in range(3):
                    a, b = X[3 * x + i], X[3 * y + j]
                    ip = sum(mp.conj(a[k]) * b[k] for k in range(3))
                    na = sum(abs(a[k]) ** 2 for k in range(3))
                    nb = sum(abs(b[k]) ** 2 for k in range(3))
                    dists.append((1 - abs(ip) ** 2 / (na * nb), [[x, i], [y, j]]))
    dists.sort(key=lambda t: t[0])
    ncoinc = sum(1 for d, _ in dists if d < mp.mpf(10) ** -40)
    return {'log10_maxres_history': hist, 'final_max_orthonormality_residual': mp.nstr(rI, 5),
            'final_max_edge_residual': mp.nstr(rG, 5), 's2': mp.nstr(s2, 20), 's3': mp.nstr(s3, 20),
            'triangle_slack': mp.nstr(s2 + s3 - 1, 12), 's1_over_s3': mp.nstr(1 / s3, 12),
            'coincident_pairs_below_1e-40': ncoinc,
            'smallest_ray_distances': [[mp.nstr(d, 5), pr] for d, pr in dists[:4]],
            'smallest_noncoincident_distance': mp.nstr(min([d for d, _ in dists if d >= mp.mpf(10) ** -40]
                                                           or [mp.mpf(-1)]), 5)}


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('results')
    ap.add_argument('key', help='orig | delta_0.01 | ...')
    ap.add_argument('--cores', default='')
    ap.add_argument('--iters', type=int, default=8)
    ap.add_argument('--out', required=True)
    a = ap.parse_args()
    st = json.load(open(STATE))
    d = json.load(open(a.results))
    want = {int(c) for c in a.cores.split(',') if c}
    delta = None if a.key == 'orig' else float(a.key.split('_')[1])
    out = []
    for row in d['rows']:
        k = row['core']
        if want and k not in want:
            continue
        r = row.get(a.key)
        if not r or not r.get('ok') or 'z' not in r:
            continue
        ce, Pc, _ = CG.compress([tuple(map(tuple, e)) for e in st['cores'][k]])
        rep = refine(r['z'], Pc, ce, delta, a.iters)
        rep.update({'core': k, 'key': a.key, 'settings': Pc, 'n_edges': len(ce)})
        out.append(rep)
        print(json.dumps(rep), flush=True)
        json.dump(out, open(a.out, 'w'), indent=1)


if __name__ == '__main__':
    main()
