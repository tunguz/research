"""Check that the CG dual (cg_sub_02456.json best.mu and the rerun) equals the
weighting of cert_P435.json divided by 24, orbit by orbit, and that the orbit
representatives / sizes are as stated (1/6, 5/6, 1, 1/6, 1/24 on the orbits of
(0,0,0,0,0,0), (0,0,0,0,0,2), (0,0,0,1,0,0), (0,0,0,1,0,1), (0,0,0,1,0,2))."""
import json
import os
import sys
from fractions import Fraction

TR = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round2/e57/unresolved'
sys.path.insert(0, TR)
import core  # noqa: E402

eng = core.Engine()
P = json.load(open(TR + '/cert_P435.json'))
widx = {tuple(w): i for i, w in enumerate(eng.C.words)}
wt = {widx[tuple(w)]: x for w, x in zip(P['test_set'], P['weights'])}
claimed = {(0, 0, 0, 0, 0, 0): Fraction(1, 6), (0, 0, 0, 0, 0, 2): Fraction(5, 6), (0, 0, 0, 1, 0, 0): Fraction(1),
           (0, 0, 0, 1, 0, 1): Fraction(1, 6), (0, 0, 0, 1, 0, 2): Fraction(1, 24)}
out = {'orbits': []}
ok = True
covered = set()
for rep, val in claimed.items():
    o = eng.orbits[eng.worb[widx[rep]]]
    ws = set(wt.get(w) for w in o)
    covered |= set(o)
    good = ws == {int(val * 24)}
    ok &= good
    out['orbits'].append({'rep': rep, 'orbit_index': eng.worb[widx[rep]], 'size': len(o), 'P435_weights': sorted(ws), 'claimed_x24': int(val * 24), 'match': good})
ok &= covered == set(wt)
out['test_set_equals_union_of_5_orbits'] = covered == set(wt)
tot = sum(Fraction(x, 24) for x in wt.values())
out['sum'] = str(tot)
for name, path in (('track', TR + '/cg_sub_02456.json'), ('rerun', 'cg_rerun_02456.json')):
    if not os.path.exists(path):
        continue
    d = json.load(open(path))
    mu = d['best'].get('mu')
    if mu is None:
        continue
    dev = max(abs(mu[w] - wt.get(w, 0) / 24) for w in range(eng.nb))
    out['max_dev_' + name] = dev
    ok &= dev < 1e-6
out['all_ok'] = bool(ok)
print(json.dumps(out, indent=1, default=str))
json.dump(out, open('check_weights.json', 'w'), indent=1, default=str)
