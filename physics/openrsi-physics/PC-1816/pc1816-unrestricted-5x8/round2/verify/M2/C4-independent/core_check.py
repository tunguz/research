#!/usr/bin/env python3
"""Core of claim C4: edges (0,0)-(2,2), (0,1)-(2,2), (0,2)-(1,0), (0,2)-(1,2), (1,1)-(2,2).
Exact argument (own derivation): with K = G^{-1} > 0 and X_x^* K X_x = I for each setting x,
X_x^{-1} = X_x^* K, so any w with w^* X_{x,i} = w^* X_{x,j} = 0 (i != j) satisfies
w^* = (w^* X_{x,k}) X_{x,k}^* K, i.e. w is proportional to K X_{x,k} (k the third index).
Hence X22 = l K X02 (l != 0), X02 = m K X11 (m != 0), and X11^* X22 = l m ||K X11||^2 != 0,
contradicting the fifth edge.  No distinct-ray assumption is used.
Below: a numerical sanity check of the two pole steps and of the forced nonzero inner product."""
import json
import numpy as np

rng = np.random.default_rng(12345)


def rand_herm_pd(n=3):
    A = rng.normal(size=(n, n)) + 1j * rng.normal(size=(n, n))
    return A @ A.conj().T + 0.05 * np.eye(n)


def k_orthonormal_completion(K, first):
    """K-orthonormal basis whose LAST vector is proportional to `first`."""
    vs = [first] + [rng.normal(size=3) + 1j * rng.normal(size=3) for _ in range(2)]
    out = []
    for v in vs:
        for u in out:
            v = v - (u.conj() @ K @ v) * u
        v = v / np.sqrt((v.conj() @ K @ v).real)
        out.append(v)
    return [out[1], out[2], out[0]]


worst_pole, min_ratio = 0.0, np.inf
for _ in range(2000):
    K = rand_herm_pd()
    Y = k_orthonormal_completion(K, rng.normal(size=3) + 1j * rng.normal(size=3))  # setting 1
    Y0, Y1, Y2 = Y[0], Y[2], Y[1]          # any order; Y1 is the vertex (1,1)
    # (0,2) orthogonal to (1,0),(1,2): null space of [Y0, Y2]^*
    ns = np.linalg.svd(np.array([Y0.conj(), Y2.conj()]))[2][-1].conj()
    pole = K @ Y1
    worst_pole = max(worst_pole, 1 - abs(ns.conj() @ pole) / np.linalg.norm(pole))
    X = k_orthonormal_completion(K, ns)      # setting 0 with X[2] ~ (0,2)
    ns2 = np.linalg.svd(np.array([X[0].conj(), X[1].conj()]))[2][-1].conj()   # forced (2,2)
    ratio = abs(Y1.conj() @ ns2) / (np.linalg.norm(Y1) * np.linalg.norm(ns2))
    min_ratio = min(min_ratio, ratio)
res = {'trials': 2000, 'max_pole_misalignment': worst_pole,
       'min_normalised_|X11^* X22|': min_ratio,
       'label': 'numerical sanity only; the exact argument is in the docstring'}
print(json.dumps(res, indent=1))
json.dump(res, open('core_check.json', 'w'), indent=1)
