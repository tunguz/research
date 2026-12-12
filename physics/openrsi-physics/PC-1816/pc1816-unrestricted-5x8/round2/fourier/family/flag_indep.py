#!/usr/bin/env python3
"""Longer search for pairwise-incompatible word sets at a flagged point of W
(complement to flag_cg.py; numerical, Cone SDP verdicts).
Usage: flag_indep.py NAME POINT SECONDS SEED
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
    import povm_check as PC
    import cgpt
    nm, label, secs, seed = sys.argv[1], sys.argv[2], float(sys.argv[3]), int(sys.argv[4])
    rec = None
    for fn in ('points2_near.jsonl', 'points2_near_b.jsonl'):
        for l in open(os.path.join(HERE, 'data', fn)):
            r = json.loads(l)
            if r['name'] == nm and r['point'] == label:
                rec = r
    specs = {c['name']: c['alice'] for c in json.load(open(os.path.join(HERE, 'data', 'cfg_mubF6.json')))}
    C = FC.Config(FC.distinct_bases(RE.to_alice(specs[nm])))
    G = np.array([[complex(*z) for z in row] for row in rec['G']])
    G = 3 * G / np.trace(G).real
    cone = PC.Cone(C, G)
    el = cgpt.elig_table(C, cone)
    t0 = time.time()
    S, ntries = cgpt.indep_bound(cone, el, len(C.words), np.random.default_rng(seed), tries=10 ** 6, tmax=secs)
    out = {'name': nm, 'point': label, 'seed': seed, 'seconds': secs, 'tries': ntries, 'indep_lb': len(S),
           'indep_set': S, 'sdps': len(cone.cache), 'time': round(time.time() - t0, 1)}
    tag = nm.replace(':', '_').replace('|', '-') + '_' + label
    json.dump(out, open(os.path.join(HERE, 'data', 'flag_indep_%s_s%d.json' % (tag, seed)), 'w'), indent=1)
    print(json.dumps({k: v for k, v in out.items() if k != 'indep_set'}))


if __name__ == '__main__':
    main()
