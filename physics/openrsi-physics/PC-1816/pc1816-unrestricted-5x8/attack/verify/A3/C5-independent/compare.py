#!/usr/bin/env python3
"""Compare the independent minimizer results (mlm_runs.jsonl) with the profile claimed in C5.

Usage: python -B compare.py STATE.json results/mlm_runs.jsonl results/compare.json
"""
import json
import math
import statistics
import sys
from collections import Counter


def main():
    st = json.load(open(sys.argv[1]))
    runs = [json.loads(l) for l in open(sys.argv[2])]
    main_ = {r['core']: r for r in runs if r['tag'] == 'main'}
    rows = []
    for k, r in sorted(main_.items()):
        info = st['core_info'][k]
        rep = info['residual2']
        rows.append({'core': k, 'reported_f': rep, 'reported_active': info['active'],
                     'mine_f': r['best_f'], 'mine_active': r['info']['active'],
                     'ratio_mine_over_reported': r['best_f'] / rep,
                     'mine_s2_s3': [r['info']['s2'], r['info']['s3']],
                     'realized_inside': r['realized_inside'], 'n_starts': r['n_starts'],
                     'confirm_stage': info.get('confirm_stage')})
    f = sorted(x['mine_f'] for x in rows)
    rat = sorted(x['ratio_mine_over_reported'] for x in rows)
    same = [x for x in rows if x['mine_active'] == x['reported_active']]
    out = {
        'n_cores_done': len(rows),
        'any_realized_inside': [x['core'] for x in rows if x['realized_inside']],
        'mine_f_min_med_max': [f[0], statistics.median(f), f[-1]] if f else None,
        'reported_f_min_med_max_same_cores': (lambda g: [g[0], statistics.median(g), g[-1]])(
            sorted(x['reported_f'] for x in rows)) if rows else None,
        'ratio_mine_over_reported_min_med_max': [rat[0], statistics.median(rat), rat[-1]] if rat else None,
        'n_mine_lower_by_factor_2_or_more': sum(r < 0.5 for r in rat),
        'cores_mine_lower_by_factor_2': [(x['core'], x['reported_f'], x['mine_f'], x['mine_active'])
                                         for x in rows if x['ratio_mine_over_reported'] < 0.5],
        'n_within_factor_2': sum(0.5 <= r <= 2 for r in rat),
        'n_mine_higher_by_factor_2_or_more': sum(r > 2 for r in rat),
        'mine_active_hist': dict(Counter('+'.join(x['mine_active']) or 'interior' for x in rows)),
        'reported_active_hist_same_cores': dict(Counter('+'.join(x['reported_active']) for x in rows)),
        'n_same_active_set': len(same),
        'mine_on_2m_edge': sum('2m' in x['mine_active'] for x in rows),
        'active_mismatches': [(x['core'], x['reported_active'], x['mine_active'], x['reported_f'], x['mine_f'])
                              for x in rows if x['mine_active'] != x['reported_active']],
        'mine_exponent_hist': dict(sorted(Counter(round(math.log(v / 2) / math.log(1 / 26), 1) for v in f).items())),
        'mine_exponent_windows': {
            '[5.95,6.05)': sum(5.95 <= math.log(v / 2) / math.log(1 / 26) < 6.05 for v in f),
            '[5.85,6.45)': sum(5.85 <= math.log(v / 2) / math.log(1 / 26) < 6.45 for v in f),
            '[7.95,8.05)': sum(7.95 <= math.log(v / 2) / math.log(1 / 26) < 8.05 for v in f),
            '[7.25,8.45)': sum(7.25 <= math.log(v / 2) / math.log(1 / 26) < 8.45 for v in f)},
    }
    # scaling test
    sc = {}
    for r in runs:
        if r['tag'] == 'scale':
            sc.setdefault(r['core'], {})[r['m']] = (r['best_f'], r['info']['active'], r['info']['s3'])
    scal = {}
    for k, d in sc.items():
        if k in main_:
            d[13] = (main_[k]['best_f'], main_[k]['info']['active'], main_[k]['info']['s3'])
        ms = sorted(d)
        pts = [(math.log(1 / (2 * m)), math.log(d[m][0])) for m in ms if d[m][0] > 0]
        slopes = [(pts[i + 1][1] - pts[i][1]) / (pts[i + 1][0] - pts[i][0]) for i in range(len(pts) - 1)]
        scal[k] = {'by_m': {m: {'f': d[m][0], 'active': d[m][1], 's3': d[m][2],
                                'f_over_2c^6': d[m][0] / (2 * (1 / (2 * m)) ** 6),
                                'f_over_2c^8': d[m][0] / (2 * (1 / (2 * m)) ** 8)} for m in ms},
                   'local_exponents': slopes,
                   'reported_exponent_at_m13': math.log(st['core_info'][k]['residual2'] / 2) / math.log(1 / 26)}
    out['scaling'] = scal
    out['rows'] = rows
    json.dump(out, open(sys.argv[3], 'w'), indent=1)
    print(json.dumps({k: v for k, v in out.items() if k not in ('rows',)}, indent=1, default=str))


if __name__ == '__main__':
    main()
