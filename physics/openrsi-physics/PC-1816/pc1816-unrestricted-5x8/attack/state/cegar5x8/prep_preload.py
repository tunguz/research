#!/usr/bin/env python3
"""Select the archived steered-basis cores that track A2 confirmed unrealizable over the
admissible Schmidt region, and label each one exact / numerical.

Inputs (read-only):
  ../cores/core_table.json                       A2's per-core table (165 cores)
  ../../../nonmax/results/cegar_B8_state.json    archived 5x8 cores (137)
  ../../../nonmax/results/cegar_P4B11_state.json archived 4x11 cores (28)
  ../../../followup/check_metric_power_cores.py  Astra's exact checker (find_obstruction)

A core is preloaded iff A2 reports realizable_in_region == False and its least squared
residual over the region is >= region_real.TOL (5x8 cores tested with m = 13; 4x11 cores
with m = 15, whose region contains the m = 13 region, so they remain valid for 5x8).

Exact label: find_obstruction(5, core, POWER_LIMIT, distinct_rays=True) returns a
contradiction (the archived SAT model already assumes globally distinct rays: its rules
1 and 3 need it).  'exact_coincident' additionally records whether the certificate
survives with coincident rays allowed (distinct_rays=False).

Output: preload_cores.json
"""
import json
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.normpath(os.path.join(HERE, '../../..'))
sys.dont_write_bytecode = True
sys.path.insert(0, os.path.join(ROOT, 'followup'))
sys.path.insert(1, os.path.join(ROOT, 'attack/state/cores'))
from check_metric_power_cores import find_obstruction  # noqa: E402
import region_real as RR  # noqa: E402

POWER_LIMIT = 6


def canon_core(C):
    return sorted(tuple(sorted((tuple(u), tuple(v)))) for u, v in C)


if __name__ == '__main__':
    table = json.load(open(os.path.join(ROOT, 'attack/state/cores/core_table.json')))['cores']
    arch = {'5x8': json.load(open(os.path.join(ROOT, 'nonmax/results/cegar_B8_state.json')))['cores'],
            '4x11': json.load(open(os.path.join(ROOT, 'nonmax/results/cegar_P4B11_state.json')))['cores']}
    out, dropped = [], []
    mismatch = 0
    for r in table:
        src, k = r['source'], r['index']
        C = arch[src][k]
        if canon_core(C) != canon_core(r['edges']):
            mismatch += 1
        confirmed = (not r['realizable_in_region']) and r['min_residual2_over_region'] >= RR.TOL
        if not confirmed:
            dropped.append([src, k])
            continue
        ob_d = find_obstruction(5, C, POWER_LIMIT, True)
        ob_c = find_obstruction(5, C, POWER_LIMIT, False)
        out.append({'source': src, 'index': k, 'edges': C, 'n_edges': len(C),
                    'settings_used': len({u[0] for e in C for u in e}),
                    'm_tested': r['m'], 'A2_min_residual2': r['min_residual2_over_region'],
                    'A2_active': r['active_at_minimizer'],
                    'exact': ob_d is not None, 'exact_coincident': ob_c is not None,
                    'certificate': None if ob_d is None else {k2: (list(v) if isinstance(v, tuple) else v)
                                                              for k2, v in ob_d.items()},
                    'kind': 'exact' if ob_d is not None else 'numerical'})
    res = {'description': 'Archived cores confirmed unrealizable over the admissible region by track A2 '
                          '(realizable_in_region False and min residual^2 >= TOL); exact = metric-power '
                          f'contradiction (power limit {POWER_LIMIT}, distinct rays)',
           'power_limit': POWER_LIMIT, 'tol': RR.TOL, 'cores': out, 'dropped': dropped,
           'edge_list_mismatches_vs_archive': mismatch}
    json.dump(res, open(os.path.join(HERE, 'preload_cores.json'), 'w'), indent=0)
    for src in ('4x11', '5x8'):
        rows = [c for c in out if c['source'] == src]
        print(f'{src}: preloaded {len(rows)}; exact (distinct rays) {sum(c["exact"] for c in rows)}, '
              f'exact with coincident rays allowed {sum(c["exact_coincident"] for c in rows)}; '
              f'settings used: { {p: sum(c["settings_used"] == p for c in rows) for p in (2, 3, 4, 5)} }')
    print(f'dropped: {dropped}; edge-list mismatches vs archive: {mismatch}')
