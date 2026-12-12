#!/usr/bin/env python3
"""C6 coverage check 5: at G = I/3, for every larger-W orbit whose stored
I/3 pairwise-incompatible set has more than T(m) words, certify T(m)+1 of them
with this folder's independent distance certificates (an independent check of
the G = I exclusion for those orbits; the others rely on round-one CG/Farley
values or on task 1 / the variable-state kit).  Label: numerical with margins.
"""
import json
import os
import sys
import time

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import pair_recheck as PR  # noqa: E402
import subset_all as SA  # noqa: E402


def main():
    recs = {}
    for fn in ('points2.jsonl', 'points2b.jsonl'):
        for line in open(os.path.join(PR.FAM, 'data', fn)):
            r = json.loads(line)
            if r['point'] == 'I3':
                r['src'] = fn
                if r['name'] not in recs or r['indep_lb'] > recs[r['name']]['indep_lb']:
                    recs[r['name']] = r
    out = []
    t0 = time.time()
    for nm, r in sorted(recs.items()):
        if r['indep_lb'] <= r['target']:
            out.append({'name': nm, 'point': 'I3', 'stored_size': r['indep_lb'], 'target': r['target'],
                        'ok': None, 'note': 'stored I/3 set too small (<= T(m)); relies on round-one / task-1 bound'})
            continue
        G = np.eye(3) / 3
        res = SA.job((nm, 'I3', G, r['indep_set'], r['target'], r['src']))
        out.append(res)
        print('%.0fs %s ok=%s cert=%d/%d min_d=%s fails=%d' % (time.time() - t0, nm, res['ok'], res['certified_size'],
                                                             res['need'], res['min_d_cert'], res['failed_pairs_seen']), flush=True)
        json.dump(out, open(os.path.join(HERE, 'subset_I3.json'), 'w'), indent=1)
    json.dump(out, open(os.path.join(HERE, 'subset_I3.json'), 'w'), indent=1)
    print('done', sum(1 for x in out if x['ok']), 'certified of', len(out), flush=True)


if __name__ == '__main__':
    os.environ.setdefault('OMP_NUM_THREADS', '1')
    os.environ.setdefault('OPENBLAS_NUM_THREADS', '1')
    os.environ.setdefault('VECLIB_MAXIMUM_THREADS', '1')
    main()
