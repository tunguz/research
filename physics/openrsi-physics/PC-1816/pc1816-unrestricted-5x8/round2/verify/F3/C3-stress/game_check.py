#!/usr/bin/env python3
"""Exhaustive classical check of the explicit 6x12 game at G = I built from the
exact POVMs in upper.json (outcome vectors u_{y,b} in Z[w]^3, rational weights
c_{y,b} > 0, sum_b c_{y,b} u u^dag/|u|^2 = I checked exactly in check_upper.py).
p(a, b | x, y) = c_{y,b} |<a, u_{y,b}>|^2 / (3 |u_{y,b}|^2) for Alice steered ray a,
so p > 0 iff <a, u_{y,b}> != 0 (exact test).  The game predicate is the support.
A deterministic classical strategy wins iff for some Alice word w, every Bob
setting y has an outcome b compatible with every w_x.  Count such words."""
import json, os, sys, itertools
from fractions import Fraction as Fr
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import exact_model as EM
Mo = EM.Model(EM.build_config())
up = json.load(open(os.path.join(HERE, 'upper.json')))
povms = []
for col in up['columns']:
    vecs = [tuple((z[0], z[1]) for z in v) for v in col['outcome_vectors']]
    cs = [Fr(c) for c in col['coeffs']]
    assert all(c > 0 for c in cs)
    acc = [Fr(0)] * 9
    for c, v in zip(cs, vecs):
        h = EM.herm9_outer(v)
        acc = [a + c * x for a, x in zip(acc, h)]
    assert acc == EM.IDENT9, 'POVM does not sum to I'
    povms.append(vecs)
# compatibility table: comp[y][b] = set of slots s with <ray_s, u_{y,b}> != 0
comp = [[frozenset(s for s, a in enumerate(Mo.rays) if not EM.eiszero(EM.vdot(a, u))) for u in P] for P in povms]
win = 0
for w in Mo.words:
    slots = [x * 3 + o for x, o in enumerate(w)]
    ok = True
    for y in range(len(povms)):
        if not any(all(s in comp[y][b] for s in slots) for b in range(len(povms[y]))):
            ok = False
            break
    if ok:
        win += 1
res = {'bob_settings': len(povms), 'outcomes_per_setting': [len(P) for P in povms], 'alice_words': len(Mo.words),
       'classically_winnable_words': win, 'classical_value_below_1': win == 0,
       'note': 'exact: Eisenstein-integer incidences, rational POVM weights'}
json.dump(res, open(os.path.join(HERE, 'game_check.json'), 'w'), indent=1)
print(json.dumps(res))
