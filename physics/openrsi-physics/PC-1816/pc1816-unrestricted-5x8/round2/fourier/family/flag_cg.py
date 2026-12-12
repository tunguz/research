#!/usr/bin/env python3
"""Deeper look at a flagged point of W (a point whose pairwise-incompatible
word-set bound was <= T(m)): long column generation with Farley bounds over
all Bob POVMs at that G, a larger independent-set search, and an integer
cover over the generated columns (an attempt at a T(m)-setting cover).
Numerical (Clarabel SDP, HiGHS LP/MILP).
Usage: flag_cg.py NAME POINT [minutes] [--seedI]
  --seedI: seed the pool with every projective candidate mask of G = I that is
           still POVM-feasible at this G (closure taken at G).
"""
import json
import os
import sys
import time
import warnings

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, 'lib'))
sys.path.insert(0, HERE)
warnings.filterwarnings('ignore')


def main():
    import fam_common as FC
    import run_eval as RE
    import cgpt
    nm, label = sys.argv[1], sys.argv[2]
    minutes = float(sys.argv[3]) if len(sys.argv) > 3 else 25
    seeded = '--seedI' in sys.argv
    files = ['points2_near.jsonl', 'points2_near_b.jsonl', 'points2.jsonl', 'points2b.jsonl']
    rec = None
    for fn in files:
        p = os.path.join(HERE, 'data', fn)
        if os.path.exists(p):
            for l in open(p):
                r = json.loads(l)
                if r['name'] == nm and r['point'] == label:
                    rec = r
    assert rec is not None, 'point not found'
    specs = {}
    for f in ('cfg_mubF6.json', 'cfg_mubF12_s3.json'):
        for c in json.load(open(os.path.join(HERE, 'data', f))):
            specs[c['name']] = c['alice']
    al = FC.distinct_bases(RE.to_alice(specs[nm]))
    C = FC.Config(al)
    G = np.array([[complex(*z) for z in row] for row in rec['G']])
    tag = nm.replace(':', '_').replace('|', '-') + '_' + label + ('_seedI' if seeded else '')
    t0 = time.time()
    with open(os.path.join(HERE, 'logs', 'flag_%s.log' % tag), 'w') as log:
        r = cgpt.run_point(C, G, minutes=minutes, budget=3000, ndives=40, seed=1, log=log,
                           indep_tries=(40 if seeded else 400), indep_tmax=(10.0 if seeded else 90.0), skip_cg_above=None,
                           feasible_icols=seeded)
    r.update({'name': nm, 'point': label, 'm': C.m, 'target': RE.target_for(C.m), 'G': rec['G'],
              'eig': rec['eig'], 'minutes_cap': minutes, 'wall': round(time.time() - t0, 1),
              'label': 'numerical (Clarabel SDP, HiGHS LP/MILP)'})
    json.dump(r, open(os.path.join(HERE, 'data', 'flag_%s.json' % tag), 'w'), indent=1)
    print(json.dumps({k: v for k, v in r.items() if k not in ('int_cover_hex', 'indep_set', 'G')}))


if __name__ == '__main__':
    main()
