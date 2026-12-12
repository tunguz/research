#!/usr/bin/env python3
"""Compare the reproduced chk600.npz / chk_pool.jsonl with the track's
closed_600.npz / pool600_wtest.jsonl (matched by canonical packed bytes)."""
import json
import os
from collections import Counter

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
LAND = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round2/fourier/landscape'


def load(npz, jl):
    d = np.load(npz)
    keys = [r.tobytes() for r in d['packed']]
    recs = {}
    for l in open(jl):
        r = json.loads(l)
        recs[keys[r['i']]] = r
    return keys, d['sizes'], recs


def main():
    kA, sA, rA = load(os.path.join(LAND, 'closed_600.npz'), os.path.join(LAND, 'pool600_wtest.jsonl'))
    kB, sB, rB = load(os.path.join(HERE, 'chk600.npz'), os.path.join(HERE, 'chk_pool.jsonl'))
    res = {'n_track': len(kA), 'n_repro': len(kB), 'same_rep_set': set(kA) == set(kB),
           'n_records_track': len(rA), 'n_records_repro': len(rB)}
    diff = []
    for k in rA:
        a, b = rA[k], rB.get(k)
        if b is None:
            diff.append(('missing', a['size']))
            continue
        if (a.get('meetsW'), a.get('status', a.get('why'))) != (b.get('meetsW'), b.get('status', b.get('why'))):
            diff.append((a['size'], a.get('meetsW'), a.get('status', a.get('why')), b.get('meetsW'), b.get('status', b.get('why'))))
    res['n_decision_differences'] = len(diff)
    res['differences'] = diff[:50]
    res['repro_counts'] = {str(k): v for k, v in Counter((r.get('meetsW'), r.get('status', r.get('why', ''))) for r in rB.values()).items()}
    res['repro_meeting_sizes'] = sorted((r['size'] for r in rB.values() if r.get('meetsW') or r.get('meetsW') is None), reverse=True)
    res['repro_max_size_meeting'] = max(r['size'] for r in rB.values() if r.get('meetsW'))
    json.dump(res, open(os.path.join(HERE, 'compare_repro.json'), 'w'), indent=1)
    print(json.dumps(res, indent=1))


if __name__ == '__main__':
    main()
