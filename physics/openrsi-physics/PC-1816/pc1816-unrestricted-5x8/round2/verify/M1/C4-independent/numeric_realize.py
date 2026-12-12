#!/usr/bin/env python3
"""Numerical sanity check of the semantics (not a proof): try to realise each distinct certified
core as steered vectors, with my own parametrisation (G = diag(1, g1, g2) with every eigenvalue
ratio <= RATIO, Alice bases U_x = expm(i H_x)), minimising sum over edges of the squared cosine
|phi_u^* G phi_v|^2 / (phi_u^* G phi_u * phi_v^* G phi_v).  A certified core must not reach ~0 at a
well-conditioned G.  usage: numeric_realize.py RATIO STARTS SHARD NSHARDS"""
import os
for _v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS'):
    os.environ[_v] = '1'
import json
import sys
import time

import numpy as np
from scipy.linalg import expm
from scipy.optimize import least_squares

E = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round2/steered/exact5x8'
OUT = os.path.dirname(os.path.abspath(__file__))


def herm(p):
    H = np.zeros((3, 3), complex)
    H[0, 0], H[1, 1], H[2, 2] = p[0], p[1], p[2]
    H[0, 1] = p[3] + 1j * p[4]
    H[0, 2] = p[5] + 1j * p[6]
    H[1, 2] = p[7] + 1j * p[8]
    H[1, 0], H[2, 0], H[2, 1] = np.conj(H[0, 1]), np.conj(H[0, 2]), np.conj(H[1, 2])
    return H


def make(edges, ratio):
    parts = sorted({w[0] for e in edges for w in e})
    pi = {x: k for k, x in enumerate(parts)}
    L = np.log(ratio) / 2.0

    def unpack(z):
        t = L * np.tanh(z[:2])
        g = np.array([1.0, np.exp(t[0]), np.exp(t[1])])
        U = [expm(1j * herm(z[2 + 9 * k: 11 + 9 * k])) for k in range(len(parts))]
        return g, U

    def res(z):
        g, U = unpack(z)
        out = []
        for (x, i), (y, j) in edges:
            a = U[pi[x]][:, i]
            b = U[pi[y]][:, j]
            num = np.vdot(a, g * b)
            den = np.sqrt(np.vdot(a, g * a).real * np.vdot(b, g * b).real)
            r = num / den
            out += [r.real, r.imag]
        return np.array(out)

    return res, unpack, 2 + 9 * len(parts)


def main():
    ratio = float(sys.argv[1])
    starts = int(sys.argv[2])
    shard, nsh = int(sys.argv[3]), int(sys.argv[4])
    st = json.load(open(os.path.join(E, 'state_5x8_final.json')))
    cores = st['cores']
    todo = [k for k in range(len(cores)) if k != 13 and k % nsh == shard]   # 13 duplicates 12
    out = []
    for k in todo:
        edges = [tuple(map(tuple, e)) for e in cores[k]]
        res, unpack, n = make(edges, ratio)
        rng = np.random.default_rng(1000 + k)
        best = None
        t0 = time.time()
        for s in range(starts):
            z0 = rng.normal(size=n) * np.r_[1.5, 1.5, np.full(n - 2, 1.5)]
            try:
                sol = least_squares(res, z0, method='trf', max_nfev=3000, xtol=1e-15, ftol=1e-15, gtol=1e-15)
            except Exception:
                continue
            f = float(np.sum(sol.fun ** 2))
            if best is None or f < best[0]:
                g, _ = unpack(sol.x)
                best = (f, (g / g.min()).max())
        out.append({'core': k, 'edges': len(edges), 'min_sum_sq_cos': best[0], 'G_ratio_at_min': best[1],
                    'seconds': round(time.time() - t0, 1)})
        print(json.dumps(out[-1]), flush=True)
    json.dump(out, open(os.path.join(OUT, f'numeric_realize_r{int(ratio)}_s{shard}.json'), 'w'), indent=1)


if __name__ == '__main__':
    main()
