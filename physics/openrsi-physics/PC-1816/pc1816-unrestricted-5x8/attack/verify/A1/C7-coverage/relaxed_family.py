#!/usr/bin/env python3
"""Explicit families on the relaxed set R = {n in H: sum_k (n.a_k)^+ <= r} vs the true bad set B.
F1: two up-vectors (s1/2)(+-sin b, 0, cos b), down-vector -(s1 cos b - D) z, horizontal pair +-h x
    (h = s1(1-cos b)/2) fixing the total length; q split equally over the two up-vectors for B.
F2: same with the horizontal pair along y.
Writes results/relaxed_family.json."""
import json, os
import numpy as np
import badset as bs
HERE = os.path.dirname(os.path.abspath(__file__))
G = bs.hemisphere_grid(400000)
out = []
for s in ([1.0, 1.0, 0.05], [1.0, 0.6, 0.05], [1.0, 1.0, 1/13]):
    s = np.array(s); r = s[2]; D = s[0] - s[1]; l = s[0] / 2; t = r / s[0]
    for axis in ('x', 'y'):
        best = (0, None, None)
        rows = []
        for b in np.linspace(0, 0.6, 61):
            down = s[0] * np.cos(b) - D; h = s[0] * (1 - np.cos(b)) / 2
            if down < 0: continue
            a = [[l*np.sin(b), 0, l*np.cos(b)], [-l*np.sin(b), 0, l*np.cos(b)], [0, 0, -down]]
            if h > 1e-12:
                a += ([[h, 0, 0], [-h, 0, 0]] if axis == 'x' else [[0, h, 0], [0, -h, 0]])
            a = np.array(a)
            q = np.zeros(len(a)); q[0] = q[1] = r / 2
            assert bs.check_config(a, q, s)
            R = bs.relaxed_measure_grid(a, q, G, r) / t
            B = bs.bad_measure_exact(a, q, 8192) / t
            rows.append((float(b), R, B))
            if R > best[0]: best = (R, float(b), B)
        rec = dict(s=s.tolist(), horizontal_axis=axis, max_R_ratio=best[0], at_beta=best[1], B_ratio_there=best[2],
                   max_B_ratio=max(x[2] for x in rows))
        print(rec, flush=True); out.append(rec)
json.dump(out, open(os.path.join(HERE, 'results', 'relaxed_family.json'), 'w'), indent=1)
