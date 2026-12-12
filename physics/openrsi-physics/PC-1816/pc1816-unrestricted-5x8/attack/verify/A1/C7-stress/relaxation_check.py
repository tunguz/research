#!/usr/bin/env python3
"""Check the track's remark: the pointwise relaxation {n in H : sum_i (p_i n.h_i)^+ <= s3} can exceed s3/s1
(two nearly parallel axes at s1 = s2 = 1: atoms +-e1, +-e2 with p = 1/2, e_{1,2} = (+-sin(t/2), 0, cos(t/2))),
while the TRUE bad set of the same atoms (thresholds chosen optimally) stays <= s3/s1.
Prints the relaxation measure vs (s3/s1)/cos(t/2), and the true bad set of the cheapest frame with these
four directions (LP over thresholds is trivial: thresholds t_i, cost sum p_i t_i = s3)."""
import numpy as np, sys, os, json
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, os.path.join(HERE, 'repro'))
import frames as F
G = F.hemisphere_grid(1000000, rotate=0.5)
out = []
for c in (0.05, 0.15, 0.3):
    for half in (0.5 * np.arcsin(c), np.arcsin(c), 0.2, 0.5):
        e1 = np.array([np.sin(half), 0, np.cos(half)]); e2 = np.array([-np.sin(half), 0, np.cos(half)])
        relax = np.mean(0.5 * (np.abs(G @ e1) + np.abs(G @ e2)) <= c)
        # true bad sets for thresholds (T on +e1,+e2; S on -e1,-e2), cost (2T + 2S)/2 = T + S = c
        best = 0.0
        for T in np.linspace(0, c, 41):
            S = c - T
            bad = np.mean((G @ e1 <= T) & (G @ e2 <= T) & (-(G @ e1) <= S) & (-(G @ e2) <= S))
            best = max(best, bad)
        out.append(dict(c=c, half_angle=float(half), relaxation=float(relax), predicted=float(c / np.cos(half)),
                        relax_over_c=float(relax / c), best_true_bad_over_c=float(best / c)))
        print(out[-1], flush=True)
json.dump(out, open(os.path.join(HERE, 'results', 'relaxation_check.json'), 'w'), indent=1)
