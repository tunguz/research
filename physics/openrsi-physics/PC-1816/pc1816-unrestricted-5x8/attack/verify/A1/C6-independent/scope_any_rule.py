#!/usr/bin/env python3
"""Scope check (exact): the floor 2 s1/trD - 1 is a bound for the MAX-overlap selection
(any selected vector with c >= s1/trD), not for an arbitrary strict-majority selection.
D = diag(3,1,1): t = 3/5, floor = 1/5.  Frame: (10,+-9,0) w=1/162, (1,0,+-1) w=1/2,
(1,0,0) w = 3 - 200/162 - 1.  Writes results/scope_any_rule.json."""
import json, os
from fractions import Fraction as Fr
HERE = os.path.dirname(os.path.abspath(__file__))
rows = [(Fr(1, 162), (10, 9, 0)), (Fr(1, 162), (10, -9, 0)), (Fr(1, 2), (1, 0, 1)),
        (Fr(1, 2), (1, 0, -1)), (Fr(3) - Fr(200, 162) - 1, (1, 0, 0))]
S = [[sum(w * v[a] * v[b] for w, v in rows) for b in range(3)] for a in range(3)]
c = [Fr(v[0] ** 2, sum(x * x for x in v)) for _, v in rows]
t = Fr(3, 5); floor = 2 * t - 1
u, v = rows[0][1], rows[1][1]
nip = Fr(sum(a * b for a, b in zip(u, v)), sum(a * a for a in u))   # equal norms
out = dict(resolves_diag311=(S == [[3, 0, 0], [0, 1, 0], [0, 0, 1]]), weights_positive=all(w > 0 for w, _ in rows),
           c_values=[str(x) for x in c], floor=str(floor),
           strict_pair=['(10,9,0)', '(10,-9,0)'], strict_pair_normalized_inner=str(nip),
           below_floor=bool(nip < floor), max_c_vector='(1,0,0) with c=1')
print(out)
json.dump(out, open(os.path.join(HERE, 'results', 'scope_any_rule.json'), 'w'), indent=1)
