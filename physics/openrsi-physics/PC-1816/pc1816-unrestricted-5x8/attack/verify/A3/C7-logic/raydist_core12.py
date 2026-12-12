#!/usr/bin/env python3
"""Least ray distance across settings in the exact core-12 realization (same construction as
exact_core12.py, evaluated in floating point); rays of steered vectors coincide iff the
corresponding Alice rays phi coincide.  Distance = 1 - |<u,v>|^2/(|u|^2|v|^2)."""
import json, os
import numpy as np
OUT = os.path.dirname(os.path.abspath(__file__))
if __name__ == '__main__':
    r3 = np.sqrt(3.0)
    K = np.array([[1, 2/3, r3/2], [2/3, 1, r3/2], [r3/2, r3/2, 1]])
    Ki = np.linalg.inv(K)
    e1, e2, e3 = np.eye(3)
    B2 = e1; B1 = Ki @ e2
    M = np.array([[B1 @ K @ (Ki @ B2), B1 @ K @ (K @ B1)], [B2 @ K @ (Ki @ B2), B2 @ K @ (K @ B1)]])
    xy = np.linalg.svd(M)[2][-1]
    B0 = xy[0] * (Ki @ B2) + xy[1] * (K @ B1)
    C0 = Ki @ B2; C1 = K @ B1; C2 = Ki @ np.cross(C0, C1)
    A1 = K @ B0; A0 = Ki @ np.cross(A1, e3); A2 = Ki @ np.cross(A0, A1)
    S = {'A': [A0, A1, A2], 'B': [B0, B1, B2], 'C': [C0, C1, C2]}
    d = []
    for X in S:
        for Y in S:
            if X < Y:
                for i, u in enumerate(S[X]):
                    for j, v in enumerate(S[Y]):
                        d.append((1 - (u @ v) ** 2 / ((u @ u) * (v @ v)), '%s%d~%s%d' % (X, i, Y, j)))
    d.sort()
    out = {'least_ray_distances_across_settings': [(float(a), b) for a, b in d[:4]]}
    print(json.dumps(out, indent=1))
    json.dump(out, open(os.path.join(OUT, 'raydist_core12.json'), 'w'), indent=1)
