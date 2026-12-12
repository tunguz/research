#!/usr/bin/env python3
"""Explicit realization of the forged-certificate graph (P=3):
   edges (1,0)-(0,1), (1,0)-(0,2), (2,0)-(0,0), (2,0)-(0,2), (1,0)-(2,0).
Model of check_certificates.py: K Hermitian PD; each setting a K-orthogonal basis of nonzero
vectors; edge (u,v) means u^* v = 0.  We take K = X0 = [[2,0,1],[0,2,1],[1,1,3]] (PD,
X0_01 = 0, e0 and e1 not eigenvectors), setting 0 = columns of X0^(-1/2), (1,0) = X0^(1/2) e0, (2,0) = X0^(1/2) e1,
and complete settings 1 and 2 to K-orthonormal bases.  Also reports pairwise ray distinctness.
"""
import itertools
import json

import numpy as np

X0 = np.array([[2, 0, 1], [0, 2, 1], [1, 1, 3]], dtype=complex)
w, U = np.linalg.eigh(X0)
Xh = U @ np.diag(np.sqrt(w)) @ U.conj().T          # X0^(1/2)
Xmh = U @ np.diag(1 / np.sqrt(w)) @ U.conj().T     # X0^(-1/2)
K = X0


def k_complete(v, rng):
    """K-orthonormal basis whose first vector is v / ||v||_K (Gram-Schmidt in the K inner product)."""
    basis = [v / np.sqrt((v.conj() @ K @ v).real)]
    while len(basis) < 3:
        x = rng.normal(size=3) + 1j * rng.normal(size=3)
        for b in basis:
            x = x - (b.conj() @ K @ x) * b
        basis.append(x / np.sqrt((x.conj() @ K @ x).real))
    return basis


rng = np.random.default_rng(7)
V = {}
for i in range(3):
    V[(0, i)] = Xmh[:, i]
for i, b in enumerate(k_complete(Xh @ np.array([1, 0, 0], dtype=complex), rng)):
    V[(1, i)] = b
for i, b in enumerate(k_complete(Xh @ np.array([0, 1, 0], dtype=complex), rng)):
    V[(2, i)] = b
edges = [((1, 0), (0, 1)), ((1, 0), (0, 2)), ((2, 0), (0, 0)), ((2, 0), (0, 2)), ((1, 0), (2, 0))]
setting_res = max(abs(V[(x, i)].conj() @ K @ V[(x, j)]) for x in range(3) for i in range(3) for j in range(3) if i != j)
edge_res = max(abs(V[u].conj() @ V[v]) for u, v in edges)
norms = {str(k): float(np.linalg.norm(v)) for k, v in V.items()}
# ray distinctness: |<u,v>|/(|u||v|) < 1 - 1e-9 for all pairs
overlap = max(abs(V[a].conj() @ V[b]) / (np.linalg.norm(V[a]) * np.linalg.norm(V[b]))
              for a, b in itertools.combinations(sorted(V), 2))
# coordinates of K in the K-orthonormal basis of setting 0: E^{-1} K E with E = columns of setting 0
E = np.column_stack([V[(0, i)] for i in range(3)])
N = np.linalg.inv(E) @ K @ E
print(json.dumps({'K_eigenvalues': w.tolist(), 'max_setting_K_inner_product': float(setting_res),
                  'max_edge_inner_product': float(edge_res), 'min_vector_norm': min(norms.values()),
                  'max_normalized_overlap_between_distinct_vertices': float(overlap),
                  'matrix_of_K_in_reference_coordinates_X01': complex(N[0, 1]).__repr__()}, indent=1))
