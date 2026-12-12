#!/usr/bin/env python3
"""Context only (numerical): the C4 'area fractions' are tied to the chosen chart
(x, y) = (s2/s1, s3/s1) with Lebesgue measure.  Same exclusion sets under two other
natural measures on two-qutrit Schmidt spectra:
  haar    : Haar-random pure states in C^3 (x) C^3 (singular values of a complex Ginibre 3x3)
  simplex : Schmidt probabilities g = s^2 uniform (Dirichlet(1,1,1)) on the simplex
Writes results/context_measures.json.
"""
import json
import os

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))


def fractions(S, m):
    S = -np.sort(-S, axis=1)
    L = S[:, 0] ** 2 > 4 * np.maximum(S[:, 1] ** 2, S[:, 2] ** 2)
    I = S[:, 0] >= S[:, 1] + S[:, 2]
    II = S[:, 0] > 2 * m * S[:, 2]
    return dict(L=float(L.mean()), i=float(I.mean()), ii=float(II.mean()),
                ii_minus_i=float((II & ~I).mean()))


def main():
    rng = np.random.default_rng(2026)
    n = 1_000_000
    Z = rng.standard_normal((n, 3, 3)) + 1j * rng.standard_normal((n, 3, 3))
    S_haar = np.linalg.svd(Z, compute_uv=False)
    G = rng.dirichlet([1, 1, 1], n)
    S_simp = np.sqrt(G)
    out = {'n': n}
    for m in (13, 15):
        out['haar_m%d' % m] = fractions(S_haar, m)
        out['simplex_m%d' % m] = fractions(S_simp, m)
    json.dump(out, open(os.path.join(HERE, 'results', 'context_measures.json'), 'w'), indent=1)
    print(json.dumps(out, indent=1))


if __name__ == '__main__':
    main()
