#!/usr/bin/env python3
"""Relaxed set R vs true B for two up-vectors tilted +-b, with the frame constraint restored by a
VERTICAL pair (+L/2 z extra up-vector, -L/2 z merged into the down-vector), L = s1(1-cos b).
q for B: all of r split equally on the two tilted up-vectors (variant e) or on all three up-vectors (variant a).
Writes results/relaxed_family2.json."""
import json, os
import numpy as np
import badset as bs
H = os.path.dirname(os.path.abspath(__file__))
G = bs.hemisphere_grid(400000)
out = []
for s in ([1.0, 1.0, 0.05], [1.0, 0.6, 0.05], [1.0, 1.0, 1/13]):
    s = np.array(s); r = s[2]; D = s[0] - s[1]; t = r / s[0]
    rows = []
    for b in np.linspace(0, 0.4, 81):
        L = s[0] * (1 - np.cos(b)); l = s[0] / 2
        a = np.array([[l*np.sin(b), 0, l*np.cos(b)], [-l*np.sin(b), 0, l*np.cos(b)], [0, 0, L/2],
                      [0, 0, -(s[0]*np.cos(b) - D + L/2)]])
        qe = np.array([r/2, r/2, 0, 0]); qa = np.array([r, r, L/l*r if l>0 else 0, 0]) ; qa = qa / qa.sum() * r
        assert bs.check_config(a, qe, s) and bs.check_config(a, qa, s)
        rows.append((float(b), bs.relaxed_measure_grid(a, qe, G, r) / t,
                     bs.bad_measure_exact(a, qe, 8192) / t, bs.bad_measure_exact(a, qa, 8192) / t))
    R = max(rows, key=lambda x: x[1])
    rec = dict(s=s.tolist(), max_R_ratio=R[1], at_beta=R[0], max_B_ratio_variant_e=max(x[2] for x in rows),
               max_B_ratio_variant_a=max(x[3] for x in rows),
               R_ratio_at_beta_eq_t=[x[1] for x in rows if abs(x[0] - round(t / 0.005) * 0.005) < 1e-9][:1])
    print(rec, flush=True); out.append(rec)
json.dump(out, open(os.path.join(H, 'results', 'relaxed_family2.json'), 'w'), indent=1)
