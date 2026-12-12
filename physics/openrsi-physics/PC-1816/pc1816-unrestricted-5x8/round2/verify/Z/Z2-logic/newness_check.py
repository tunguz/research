#!/usr/bin/env python3
"""Quick 'new class' sanity check (skeptic Z2): compare a unitary/antiunitary
invariant (number of distinct bases; sorted rounded |<a,b>|^2 over all ray
pairs) of the three class representatives with EVERY stored configuration of
round one (attack/povm/families/data/cfg_*.json, any name, evaluated or not)
that is not a Z6c configuration.  Equal invariants are necessary for
equivalence, so no match => not equivalent to any stored round-one
configuration.  Floating point (rounding 1e-6)."""
import glob
import itertools
import json
import os

import numpy as np

PC = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8'
HERE = os.path.dirname(os.path.abspath(__file__))


def distinct(al):
    out = []
    for B in al:
        Bn = [np.array([complex(*t) for t in v]) for v in B]
        Bn = [v / np.linalg.norm(v) for v in Bn]
        if not any(all(any(abs(abs(np.vdot(u, v)) - 1) < 1e-7 for v in C) for u in Bn) for C in out):
            out.append(Bn)
    return out


def inv(al):
    R = [v for B in al for v in B]
    return (len(al), tuple(sorted(round(abs(np.vdot(a, b)) ** 2, 6) for a, b in itertools.combinations(R, 2))))


cfgs = {}
for f in glob.glob(PC + '/attack/povm/families/data/cfg_*.json'):
    for c in json.load(open(f)):
        cfgs.setdefault(c['name'], c)
reps = ['eis21_23:Z6c_13_o6', 'eis21_23:Z6c_25_o6', 'eis19_16:Z6c_15_o6']
ri = {r: inv(distinct(cfgs[r]['alice'])) for r in reps}
res = {r: [] for r in reps}
n7 = 0
nz = 0
for n, c in cfgs.items():
    al = distinct(c['alice'])
    if len(al) != 7:
        continue
    if ':Z6c_' in n:
        nz += 1
    else:
        n7 += 1
    I = inv(al)
    for r in reps:
        if I == ri[r] and n != r:
            res[r].append(n)
print('stored configurations: %d; with 7 distinct bases: %d non-Z6c, %d Z6c' % (len(cfgs), n7, nz))
for r in reps:
    print(r, 'invariant matches (other names):', res[r])
json.dump({'n_stored': len(cfgs), 'n7_nonZ6c': n7, 'n7_Z6c': nz, 'matches': res},
          open(os.path.join(HERE, 'newness_check.json'), 'w'), indent=1)
