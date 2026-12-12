#!/usr/bin/env python3
"""C7 bookkeeping audit (read-only on all A2/follow-up files; writes only into this folder).

Checks
  1. table rows <-> archived state-file cores: same index, same edge list;
  2. re-runs followup/check_metric_power_cores.find_obstruction (power limit 4, both
     variants) on the archived cores and compares with the flags stored in core_table.json
     and with the follow-up README counts (7/28, 25/137 distinct; 6/28, 15/137 coincident);
  3. realizable flags and min residuals (any sub-TOL value anywhere in results/*.json?);
  4. counts of LM-best minimizers with least ray distance < 1e-8 (per-shape tables and
     core_table.json, which overwrites dmin by NaN when a fixed-state scan won);
  5. residual minima of certified vs uncertified cores (does the residual discriminate?).
"""
import json
import math
import os
import sys

sys.dont_write_bytecode = True
ROOT = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8'
CORES = os.path.join(ROOT, 'attack/state/cores')
OUT = os.path.join(ROOT, 'attack/verify/A2/C7-logic')
sys.path.insert(0, os.path.join(ROOT, 'followup'))
import check_metric_power_cores as MP  # noqa: E402

SRC = {'4x11': ('P4B11', os.path.join(ROOT, 'nonmax/results/cegar_P4B11_state.json'), 4),
       '5x8': ('B8', os.path.join(ROOT, 'nonmax/results/cegar_B8_state.json'), 5)}


def walk(obj, path=''):
    if isinstance(obj, dict):
        for k, v in obj.items():
            yield from walk(v, f'{path}/{k}')
    elif isinstance(obj, list):
        for i, v in enumerate(obj):
            yield from walk(v, f'{path}[{i}]')
    else:
        yield path, obj


def main():
    ct = json.load(open(os.path.join(CORES, 'core_table.json')))['cores']
    report = {}
    for shape, (tag, path, P) in SRC.items():
        cores = json.load(open(path))['cores']
        table = json.load(open(os.path.join(CORES, 'results', f'{tag}_table.json')))
        rows = [r for r in ct if r['source'] == shape]
        rep = {'n_state_cores': len(cores), 'n_table_rows': len(table), 'n_core_table_rows': len(rows)}
        # 1. index / edge alignment
        mism = []
        for r in rows:
            k = r['index']
            if r['edges'] != cores[k] or table[str(k)]['edges_original'] != cores[k]:
                mism.append(k)
        rep['edge_list_mismatches'] = mism
        # 2. certificates
        cd = {k: MP.find_obstruction(P, cores[k], 4, True) for k in range(len(cores))}
        cc = {k: MP.find_obstruction(P, cores[k], 4, False) for k in range(len(cores))}
        dist = sorted(k for k, v in cd.items() if v is not None)
        coin = sorted(k for k, v in cc.items() if v is not None)
        rep['certified_distinct'] = dist
        rep['certified_coincident'] = coin
        rep['n_certified_distinct'] = len(dist)
        rep['n_certified_coincident'] = len(coin)
        rep['coincident_subset_of_distinct'] = set(coin) <= set(dist)
        flag_mism = [r['index'] for r in rows
                     if r['exact_metric_power_certificate_distinct_rays'] != (r['index'] in dist)
                     or r['exact_metric_power_certificate_coincident_allowed'] != (r['index'] in coin)]
        rep['certificate_flag_mismatches_vs_recomputed'] = flag_mism
        rep['certificate_rules_distinct'] = {k: cd[k]['rule'] for k in dist}
        rep['certificate_rules_coincident'] = {k: cc[k]['rule'] for k in coin}
        # power-limit sensitivity of the counts
        sens = {}
        for pl in (1, 2, 3, 4, 6, 8):
            sens[pl] = [sum(MP.find_obstruction(P, c, pl, True) is not None for c in cores),
                        sum(MP.find_obstruction(P, c, pl, False) is not None for c in cores)]
        rep['counts_by_power_limit_[distinct,coincident]'] = sens
        # 3. realizability flags and residuals
        rep['realizable_in_region_true'] = [r['index'] for r in rows if r['realizable_in_region']]
        rep['table_realizable_true'] = [k for k, r in table.items() if r['realizable_in_region']]
        rep['min_residual2_over_region_min'] = min(r['min_residual2_over_region'] for r in rows)
        rep['min_residual2_region_LM_min'] = min(r['min_residual2_region_LM'] for r in rows)
        rep['contradictions_coincident_cert_and_realized'] = [r['index'] for r in rows
                                                              if r['realizable_in_region'] and r['index'] in coin]
        # 4. ray coincidences at the LM-best point
        dm_tab = {int(k): r['best']['min_ray_distance_across_settings'] for k, r in table.items()}
        dm_ct = {r['index']: r['min_ray_distance_across_settings'] for r in rows}
        rep['n_dmin_lt_1e-8_LMbest_table'] = sum(1 for v in dm_tab.values() if v < 1e-8)
        rep['n_dmin_lt_1e-8_core_table'] = sum(1 for v in dm_ct.values() if v < 1e-8)
        rep['core_table_dmin_nan'] = [k for k, v in dm_ct.items() if isinstance(v, float) and math.isnan(v)]
        rep['dmin_LMbest_of_nan_rows'] = {k: dm_tab[k] for k in rep['core_table_dmin_nan']}
        rep['dmin_LMbest_lt_1e-8'] = sorted(k for k, v in dm_tab.items() if v < 1e-8)
        # distinct-only certified cores: is the LM-best point (nearly) coincident?
        donly = sorted(set(dist) - set(coin))
        rep['distinct_only_certified'] = {k: {'dmin_LMbest': dm_tab[k],
                                              'min_res2': next(r['min_residual2_over_region'] for r in rows if r['index'] == k)}
                                          for k in donly}
        # 5. residual minima: certified-coincident vs uncertified
        res = {r['index']: r['min_residual2_over_region'] for r in rows}
        cert_res = sorted((res[k], k) for k in coin)
        unc_res = sorted((res[k], k) for k in res if k not in dist)
        rep['certified_coincident_min_res2_sorted'] = cert_res
        rep['uncertified_min_res2_smallest5'] = unc_res[:5]
        rep['uncertified_min_res2_median'] = unc_res[len(unc_res) // 2]
        rep['certified_coincident_min_res2_median'] = cert_res[len(cert_res) // 2]
        report[shape] = rep
    # any recorded residual below TOL anywhere in results/?
    low = []
    for fn in sorted(os.listdir(os.path.join(CORES, 'results'))):
        if not fn.endswith('.json'):
            continue
        d = json.load(open(os.path.join(CORES, 'results', fn)))
        for p, v in walk(d):
            if isinstance(v, (int, float)) and not isinstance(v, bool) and ('resid' in p.lower() or 'cost' in p.lower()) \
                    and 0 <= v < 1e-20:
                low.append((fn, p, v))
    report['recorded_residual_values_below_1e-20'] = low[:50]
    report['n_recorded_residual_values_below_1e-20'] = len(low)
    json.dump(report, open(os.path.join(OUT, 'bookkeeping_report.json'), 'w'), indent=1, default=str)
    for shape in SRC:
        print(f'== {shape}')
        for k, v in report[shape].items():
            print(f'  {k}: {v}')
    print('n recorded residual values < 1e-20:', len(low))
    for x in low[:20]:
        print('  ', x)


if __name__ == '__main__':
    main()
