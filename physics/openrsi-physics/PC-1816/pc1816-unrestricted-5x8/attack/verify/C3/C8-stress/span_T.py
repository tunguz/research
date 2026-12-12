#!/usr/bin/env python3
"""Is the diagonal family diag(a, b, a) inside the span of the 6 eligible
special-line projectors of T = {197, 6, 19, 237} (eis21_23:S5), and for which
b/a are the coefficients nonnegative?  Linear algebra only (lstsq / NNLS);
also tests the stored W point and G = I.
Usage: python -B span_T.py OUTJSON"""
import json
import os
import sys

import numpy as np
from scipy.optimize import nnls

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import c8_lib as L  # noqa: E402


def vecH(M):
    return np.concatenate([M.real.ravel(), M.imag.ravel()])


def main():
    outp = sys.argv[1]
    nm = 'eis21_23:S5'
    T = [197, 6, 19, 237]
    al = L.load_cfg(nm)
    r = L.load_res(nm)
    GW = L.wpoint_G(r)
    gens = L.Gens(al, GW)
    E = gens.E_of(T)
    Ls = [g for g in range(gens.nl) if (E >> g) & 1]
    Ps = [g - gens.nl for g in range(gens.nl, gens.ng) if (E >> g) & 1]
    A = np.array([vecH(np.outer(gens.lines[g], gens.lines[g].conj())) for g in Ls]).T
    out = {'lines': Ls, 'planes': Ps, 'rank_of_projectors': int(np.linalg.matrix_rank(A, tol=1e-10)),
           'line_vectors': [[[float(z.real), float(z.imag)] for z in gens.lines[g]] for g in Ls]}
    rows = []
    for ratio in [1.0, 0.999, 0.995, 0.99, 0.9847, 0.98, 0.97, 0.95, 0.9, 0.8, 0.5, 1.01, 1.05]:
        G = np.diag([1.0, ratio, 1.0]).astype(complex)
        G = 3 * G / np.trace(G).real
        x, res = nnls(A, vecH(G))
        xl, resl, rk, sv = np.linalg.lstsq(A, vecH(G), rcond=None)
        rows.append({'b_over_a': ratio, 'nnls_resid': float(res), 'lstsq_resid': float(np.linalg.norm(A @ xl - vecH(G))),
                     'nnls_coeffs': x.tolist()})
    out['diag_family'] = rows
    x, res = nnls(A, vecH(GW))
    out['W_point'] = {'b_over_a': float((GW[1, 1] / GW[0, 0]).real), 'nnls_resid': float(res), 'coeffs': x.tolist()}
    json.dump(out, open(outp, 'w'), indent=1)
    print(json.dumps(out)[:2500])


if __name__ == '__main__':
    main()
