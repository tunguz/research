#!/usr/bin/env python3
"""Which words are tight at I/3 (s* = 0 to 1e-6) in the independent primal SDP of
numeric_primal.py; compare with the orbits of (0,0,0,0,0,0) and (0,0,0,1,0,0)."""
import itertools, json, os
import numpy as np
import numeric_primal as NP
OUT = os.path.dirname(os.path.abspath(__file__))
orb = json.load(open(os.path.join(OUT, 'orbits.json')))
words = list(itertools.product(range(3), repeat=6))
G0 = np.eye(3) / 3
tight = sorted(w for w in words if abs(NP.s_star(G0, w)[0]) < 1e-6)
expect = sorted(tuple(w) for w in orb['orbit_000000'] + orb['orbit_000100'])
res = {'n_tight': len(tight), 'equals_union_of_two_orbits': tight == expect}
print(res)
json.dump(res, open(os.path.join(OUT, 'tight_words.json'), 'w'), indent=1)
