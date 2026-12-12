#!/usr/bin/env python3
"""Write a state file with only the archived cores confirmed unrealizable over the region.

Confirmed = no start (200 random + polishing) reached squared residual < region_real.TOL
strictly inside the admissible region.  Usage:
  python make_confirmed.py P4B11 ../../../nonmax/results/cegar_P4B11_state.json results/P4B11_region_state.json
"""
import json
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import region_real as RR  # noqa: E402

if __name__ == '__main__':
    tag, src, dst = sys.argv[1:4]
    table = json.load(open(os.path.join(HERE, 'results', f'{tag}_table.json')))
    cores = json.load(open(src))['cores']
    keep, drop = [], []
    for k, C in enumerate(cores):
        r = table[str(k)]
        if (not r['realizable_in_region']) and r['best_residual2'] >= RR.TOL:
            keep.append(k)
        else:
            drop.append(k)
    out = {'cores': [cores[k] for k in keep], 'found': [],
           'provenance': {'source': os.path.relpath(src, HERE), 'kept_indices': keep, 'dropped_indices': drop,
                          'criterion': f'not realized over the exact admissible region (m = {table[str(keep[0])]["m"] if keep else "?"}), '
                                       f'200 random starts + polishing, tol {RR.TOL}'}}
    json.dump(out, open(dst, 'w'))
    print(f'kept {len(keep)} cores, dropped {drop}')
