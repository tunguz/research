#!/usr/bin/env python3
"""Merge per-core tables into core_table.json and print a markdown summary.

Adds the exact metric-power certificates of ../../../followup/check_metric_power_cores.py
(imported read-only; distinct-ray and coincident-ray variants) as a cross-check: a core
certified exactly impossible must never be reported realizable by the numerics.
"""
import json
import os
import sys

import numpy as np

HERE = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/attack/state/cores'
FOLLOWUP = os.path.normpath(os.path.join(HERE, '../../../followup'))
NONMAX = os.path.normpath(os.path.join(HERE, '../../../nonmax'))
sys.dont_write_bytecode = True
sys.path.insert(0, FOLLOWUP)
import check_metric_power_cores as MP  # noqa: E402

SRC = {'P4B11': (os.path.join(NONMAX, 'results/cegar_P4B11_state.json'), 4, 15, '4x11'),
       'B8': (os.path.join(NONMAX, 'results/cegar_B8_state.json'), 5, 13, '5x8')}


def extra_minima(tag, k, m):
    """Least squared residual for core k over the other runs (inside the closed region only)."""
    best = []
    h = 1.0 / (2 * m)
    f = os.path.join(HERE, 'results', f'{tag}_extra_table.json')
    if os.path.exists(f):
        r = json.load(open(f)).get(str(k))
        if r:
            best.append((r['best_residual2'], f'extra {r["starts"]} starts'))
    f = os.path.join(HERE, 'results', f'{tag}_deep_polish.json')
    if os.path.exists(f):
        for lab, d in json.load(open(f)).get(str(k), {}).items():
            best.append((d['history'][-1]['residual2'], f'deep polish ({lab})'))
    f = os.path.join(HERE, 'results', f'{tag}_edge_scan.json')
    if os.path.exists(f):
        d = json.load(open(f)).get(str(k))
        if d:
            for key, c in d['scan'].items():
                s2, s3 = map(float, key.split(','))
                if s3 >= h - 1e-9 and s2 + s3 >= 1 - 1e-6 and s3 <= s2 <= 1:
                    best.append((c, f'fixed-state scan at s=(1,{s2:.6f},{s3:.6f})'))
            best.append((d['trf_from_best']['residual2'], 'TRF from best'))
    return best


def main():
    merged = {'description': 'Archived steered-basis cores re-tested over the exact admissible Schmidt region '
                             '(s1 < s2 + s3, s1 <= 2 m s3); see REPORT.md', 'cores': []}
    for tag, (path, P, m, shape) in SRC.items():
        f = os.path.join(HERE, 'results', f'{tag}_table.json')
        if not os.path.exists(f):
            continue
        table = json.load(open(f))
        cores = json.load(open(path))['cores']
        for k in range(len(cores)):
            r = table.get(str(k))
            if r is None:
                continue
            others = extra_minima(tag, k, m)
            allmin = min([(r['best_residual2'], 'region LM (200 starts + polish)')] + others)
            cd = MP.find_obstruction(P, cores[k], 4, True)
            cc = MP.find_obstruction(P, cores[k], 4, False)
            b = dict(r['best'])
            if allmin[1].startswith('fixed-state scan'):
                # the least value was found at a fixed state: report that state
                s2, s3 = map(float, allmin[1].split('(1,')[1].rstrip(')').split(','))
                hh = 1.0 / (2 * m)
                act = [n for n, ok in (('triangle', s2 + s3 - 1 < 1e-6), ('2m', s3 - hh < 1e-6),
                                       ('g1=g2', 1 - s2 < 1e-6), ('g2=g3', s2 - s3 < 1e-6)) if ok]
                b.update({'active': act, 'amplitudes_s1_1': [1.0, s2, s3],
                          'schmidt_probabilities': (np.array([1, s2 * s2, s3 * s3]) / (1 + s2 * s2 + s3 * s3)).tolist(),
                          'g1/g2': 1 / s2 ** 2, 'g2/g3': (s2 / s3) ** 2, 'triangle_slack': s2 + s3 - 1,
                          'bound_slack_2m': s3 - hh, 'min_ray_distance_across_settings': float('nan')})
            merged['cores'].append({
                'source': shape, 'index': k, 'm': m, 'settings_used': r['P'], 'n_edges': r['n_edges'],
                'edges': r['edges_original'],
                'min_residual2_over_region': allmin[0], 'min_found_by': allmin[1],
                'min_residual2_region_LM': r['best_residual2'],
                'stage1_min': r['stage1']['min'], 'stage1_median': r['stage1']['median'],
                'starts': r['starts'], 'stage1_nfev': r['stage1_nfev'], 'polished': r['polish'],
                'polish_nfev': r['polish_nfev'],
                'active_at_minimizer': b['active'],
                'amplitudes_s1_1': b['amplitudes_s1_1'], 'schmidt_probabilities': b['schmidt_probabilities'],
                'g1/g2': b['g1/g2'], 'g2/g3': b['g2/g3'], 'triangle_slack': b['triangle_slack'],
                'bound_slack_2m': b['bound_slack_2m'],
                'min_ray_distance_across_settings': b['min_ray_distance_across_settings'],
                'minimizer_inside_archived_box': r['minimizer_inside_archived_box'],
                'polished_endpoints': r['polished_endpoints'],
                'realizable_in_region': r['realizable_in_region'], 'verdict': r['verdict'],
                'exact_metric_power_certificate_distinct_rays': cd is not None,
                'exact_metric_power_certificate_coincident_allowed': cc is not None,
                'z_best': r['z_best']})
    json.dump(merged, open('/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/attack/verify/A2/C7-logic/core_table_replay.json', 'w'), indent=1)
    rows = merged['cores']
    print(f'{len(rows)} cores merged')
    for shape in ('4x11', '5x8'):
        rs = [r for r in rows if r['source'] == shape]
        if not rs:
            continue
        real = [r for r in rs if r['realizable_in_region']]
        bad = [r for r in real if r['exact_metric_power_certificate_coincident_allowed']]
        act = {}
        for r in rs:
            key = '+'.join(x for x in r['active_at_minimizer'] if x in ('triangle', '2m')) or 'none'
            act[key] = act.get(key, 0) + 1
        res = np.array([r['min_residual2_over_region'] for r in rs])
        print(f'\n## {shape} cores (m = {rs[0]["m"]}): {len(rs)} tested, realizable in region: {len(real)} '
              f'{[r["index"] for r in real]}; contradictions with exact certificates: {len(bad)}')
        print(f'active region constraints at minimizer: {act}')
        print(f'min residual^2: smallest {res.min():.2e}, median {np.median(res):.2e}, largest {res.max():.2e}; '
              f'< 1e-14: {[r["index"] for r in rs if r["min_residual2_over_region"] < 1e-14]}')
        low = [(r['index'], r['min_residual2_over_region'], r['min_found_by']) for r in rs
               if r['min_residual2_over_region'] < r['min_residual2_region_LM'] * 0.999]
        print(f'minimum lowered by the extra methods: {[(i, f"{c:.2e}", by) for i, c, by in low]}')
        print('| core | P | edges | min res^2 | active | s=(1,s2,s3) | g2/g3 | dmin | in old box | exact cert (dist/coinc) | verdict |')
        print('|---|---|---|---|---|---|---|---|---|---|---|')
        for r in rs:
            s = r['amplitudes_s1_1']
            print(f'| {r["index"]} | {r["settings_used"]} | {r["n_edges"]} | {r["min_residual2_over_region"]:.2e} | '
                  f'{",".join(r["active_at_minimizer"]) or "-"} | (1, {s[1]:.4f}, {s[2]:.4f}) | {r["g2/g3"]:.1f} | '
                  f'{r["min_ray_distance_across_settings"]:.1e} | {r["minimizer_inside_archived_box"]} | '
                  f'{int(r["exact_metric_power_certificate_distinct_rays"])}/'
                  f'{int(r["exact_metric_power_certificate_coincident_allowed"])} | {r["verdict"]} |')


if __name__ == '__main__':
    main()
