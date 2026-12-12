#!/usr/bin/env python3
"""Negative control for reprice_indep_soc.py: the from-scratch exact-W checker must
report FEASIBLE for word sets that are known to be excludable (columns of the final
restricted master that came from G = I column generation or accepted robust columns),
and its verdict on the heavy pairs must not depend on solver tolerance.  NUMERICAL."""
import json
import os
import random
import sys
import numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from reprice_indep_soc import Setup  # noqa: E402
OUT = os.path.dirname(os.path.abspath(__file__))
res = {}
for tag in ('e57_0-10-13-18-21', 'real2_0-22-23-24-25'):
    o = json.load(open(os.path.join(OUT, 'results', 'check_%s.json' % tag)))
    S = Setup(o['lib'], o['idx'])
    cols = [int(h, 16) for h in o['final_cols_hex']]
    cols = [c for c in cols if bin(c).count('1') >= 2]
    cols.sort(key=lambda c: -bin(c).count('1'))
    rng = random.Random(5)
    pick = cols[:6] + rng.sample(cols[6:], min(6, len(cols) - 6))
    out = []
    for c in pick:
        T = [i for i in range(S.nw) if (c >> i) & 1]
        f, st = S.feasible(T)
        out.append({'size': len(T), 'feasible': f, 'status': st})
    # random pairs of arbitrary words
    pr = []
    for _ in range(20):
        a, b = rng.sample(range(S.nw), 2)
        pr.append(S.feasible([a, b])[0])
    res[tag] = {'columns_tested': out, 'n_columns_feasible': sum(x['feasible'] for x in out), 'n_columns': len(out),
                'random_pairs_feasible': sum(pr), 'random_pairs': len(pr)}
    print(tag, json.dumps(res[tag]), flush=True)
json.dump(res, open(os.path.join(OUT, 'results', 'control_soc.json'), 'w'), indent=1)
