#!/usr/bin/env python3
"""Explicit realization of the 6-edge numerical core no. 12 of this track at a state that
violates the triangle condition s1 < s2 + s3 (so the core is blocked only by the region).

Core (settings A, B, C = 0, 1, 2; edges = Hermitian orthogonality of steered vectors,
settings K-orthonormal, K = G^{-1}):  A1-B1, A1-B2, A1-C2, B0-C1, B2-C1, B2-C2.
Pole rule: A1 ∝ K B0, C1 ∝ K B1, B2 ∝ K C0; the remaining edge A1-C2 then says
B0 ∈ span{K^{-1} B2, K B1}.  With p = B2, q = K B1 (p ⊥ q) this is solvable iff
    f(p, q) = (q^* K^{-1} p)(p^* K q) = |p|^2 |q|^2.
Exact instance: K = [[1, 2/3, √3/2], [2/3, 1, √3/2], [√3/2, √3/2, 1]] (positive definite,
leading minors 1, 5/9, 1/18), p = e1, q = e2 gives f = 1 (sympy, exact).  The remaining
vectors follow by linear algebra; residuals are checked numerically below.
Schmidt amplitudes ∝ eigenvalues(K)^(-1/2) ≈ (1, 0.438, 0.157): s2 + s3 - s1 ≈ -0.405.
"""
import json
import os
import sys

import numpy as np
import sympy as sp

HERE = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/attack/state/cegar5x8'
OUT = os.path.dirname(os.path.abspath(__file__))

if __name__ == '__main__':
    st = json.load(open(os.path.join(HERE, 'results', 'state.json')))
    core = sorted(tuple(sorted(map(tuple, e))) for e in st['cores'][12])
    want = sorted([((0, 1), (1, 1)), ((0, 1), (1, 2)), ((0, 1), (2, 2)), ((1, 0), (2, 1)), ((1, 2), (2, 1)),
                   ((1, 2), (2, 2))])
    assert core == want, core
    r3 = sp.sqrt(3)
    Ks = sp.Matrix([[1, sp.Rational(2, 3), r3 / 2], [sp.Rational(2, 3), 1, r3 / 2], [r3 / 2, r3 / 2, 1]])
    f = sp.simplify(Ks.inv()[1, 0] * Ks[0, 1])
    minors = [sp.simplify(Ks[:k, :k].det()) for k in (1, 2, 3)]
    assert f == 1 and all(mm > 0 for mm in minors)
    K = np.array(Ks.evalf(30).tolist(), dtype=float)
    Ki = np.linalg.inv(K)
    kn = lambda v: v / np.sqrt(np.real(np.conj(v) @ K @ v))
    perp = lambda a, b: np.conj(np.cross(K @ a, K @ b))       # K-orthogonal to a and b
    p, q = np.array([1., 0, 0]), np.array([0., 1, 0])
    B2, B1 = kn(p), kn(Ki @ q)
    M = np.array([[np.conj(B1) @ K @ (Ki @ p), np.conj(B1) @ K @ q],
                  [np.conj(B2) @ K @ (Ki @ p), np.conj(B2) @ K @ q]])
    xy = np.linalg.svd(M)[2][-1].conj()
    B0 = kn(xy[0] * (Ki @ p) + xy[1] * q)
    C1, C0 = kn(K @ B1), kn(Ki @ B2)
    C2 = kn(perp(C0, C1))
    A1 = kn(K @ B0)
    v = np.array([0., 0, 1])
    A0 = kn(v - A1 * (np.conj(A1) @ K @ v))
    A2 = kn(perp(A0, A1))
    S = {0: [A0, A1, A2], 1: [B0, B1, B2], 2: [C0, C1, C2]}
    gram = max(np.abs(np.array([[np.conj(a) @ K @ b for b in S[x]] for a in S[x]]) - np.eye(3)).max() for x in S)
    edge = max(abs(np.conj(S[u[0]][u[1]]) @ S[w[0]][w[1]]) for u, w in want)
    ev = np.linalg.eigvalsh(K)
    s = np.sort(1 / np.sqrt(ev))[::-1]
    s = s / s[0]
    out = {'core_index': 12, 'edges': want, 'f_exact': str(f), 'K_leading_minors': [str(mm) for mm in minors],
           'K_char_poly': str(sp.factor(Ks.charpoly().as_expr())),
           'max_K_orthonormality_defect': float(gram), 'max_edge_residual': float(edge),
           'schmidt_amplitudes_s1_1': s.tolist(), 'triangle_slack_s2+s3-s1': float(s[1] + s[2] - 1),
           's1/s3': float(1 / s[2])}
    print(json.dumps(out, indent=1))
    json.dump(out, open(os.path.join(OUT, 'rerun_core12_outside_region.json'), 'w'), indent=1)
