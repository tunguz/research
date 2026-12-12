#!/usr/bin/env python3
"""Summarize a cegar5x8 state file: counts, exact/numerical split, timing, residuals.

Usage: python -B summarize.py results/state.json [--out results/summary.json]
"""
import argparse
import collections
import json
import os
import statistics
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.normpath(os.path.join(HERE, '../../..'))
sys.dont_write_bytecode = True
sys.path.insert(0, os.path.join(ROOT, 'followup'))
from check_metric_power_cores import find_obstruction  # noqa: E402


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('state')
    ap.add_argument('--preload', default=os.path.join(HERE, 'preload_cores.json'))
    ap.add_argument('--out', default=None)
    a = ap.parse_args()
    st = json.load(open(a.state))
    pre = json.load(open(a.preload))['cores']
    info = st['core_info']
    new = list(zip(st['cores'], info))
    ex = [(C, i) for C, i in new if i['kind'] == 'exact']
    nu = [(C, i) for C, i in new if i['kind'] != 'exact']
    # independent re-check of every exact label with Astra's default power limit 4
    re4 = sum(find_obstruction(5, C, 4, True) is not None for C, _ in ex)
    re_c = sum(find_obstruction(5, C, 6, False) is not None for C, _ in ex)
    nu_ex = sum(find_obstruction(5, C, 6, True) is not None for C, _ in nu)
    out = {
        'unsat': bool(st.get('unsat', False)),
        'found_realizable': len(st.get('found', [])),
        'found_game': any(f.get('survivors', 1) == 0 for f in st.get('found', [])),
        'preloaded': {'total': len(pre), 'exact': sum(c['exact'] for c in pre),
                      'exact_coincident_allowed': sum(c['exact_coincident'] for c in pre),
                      'numerical': sum(not c['exact'] for c in pre),
                      'by_source': dict(collections.Counter(c['source'] for c in pre))},
        'new_cores': {'total': len(new), 'exact': len(ex), 'numerical': len(nu),
                      'exact_recheck_power4_distinct': re4,
                      'exact_also_with_coincident_rays': re_c,
                      'numerical_with_metric_power_cert (should be 0)': nu_ex,
                      'exact_by_settings': dict(sorted(collections.Counter(i['settings_used'] for _, i in ex).items())),
                      'numerical_by_settings': dict(sorted(collections.Counter(i['settings_used'] for _, i in nu).items())),
                      'exact_by_final_rule': dict(collections.Counter((i.get('certificate') or {}).get('rule')
                                                                      for _, i in ex)),
                      'exact_edges_median': statistics.median([i['n_edges'] for _, i in ex]) if ex else None,
                      'numerical_edges_median': statistics.median([i['n_edges'] for _, i in nu]) if nu else None,
                      'redo_count': sum(bool(i.get('redo')) for _, i in nu)},
    }
    if nu:
        res = sorted(i['residual2'] for _, i in nu)
        out['numerical_residual2'] = {'min': res[0], 'median': statistics.median(res), 'max': res[-1],
                                      'below_1e-14': sum(r < 1e-14 for r in res),
                                      'below_1e-16': sum(r < 1e-16 for r in res)}
        # least residual^2 expressed as 2 * s3^e at the 2m edge s3 = 1/26 (A2: core 0 of 4x11 has f = 2 s3^6)
        import math
        out['numerical_residual_exponent_e_in_2*(1/26)^e'] = dict(sorted(collections.Counter(
            round(math.log(r / 2) / math.log(1 / 26), 1) for r in res).items()))
        out['numerical_confirm_stage'] = dict(collections.Counter(i.get('confirm_stage', 2) for _, i in nu))
        out['numerical_active_at_best'] = dict(collections.Counter(
            '+'.join(i.get('active') or []) or 'interior' for _, i in nu))
        out['numerical_core_time_s'] = {'median': statistics.median(i['core_time'] for _, i in nu),
                                        'total': sum(i['core_time'] for _, i in nu)}
    out['runs'] = [{'start': r['start'], 'elapsed_s': r.get('elapsed_s'), 'stats': r.get('stats')}
                   for r in st.get('runs', [])]
    out['events'] = st.get('events', [])
    print(json.dumps(out, indent=1))
    if a.out:
        json.dump(out, open(a.out, 'w'), indent=1)


if __name__ == '__main__':
    main()
