#!/usr/bin/env python3
"""Numerical-detail check of C4's last sentence: per-core lowest values for the 10 cores, and the
edge-scan points that summarize_tables.py drops (keys rounded to 6 decimals vs a 1e-9 tolerance)."""
import json, os
HERE = os.path.dirname(os.path.abspath(__file__))
CORES = os.path.normpath(os.path.join(HERE, '../../../state/cores'))
T = {r['index']: r for r in json.load(open(os.path.join(CORES, 'core_table.json')))['cores'] if r['source'] == '4x11'}
es = json.load(open(os.path.join(CORES, 'results/P4B11_edge_scan.json')))
ten = [5, 6, 8, 10, 13, 15, 16, 17, 24, 27]
h = 1 / 30
out = {'summarizer_filter': {'key_s3': 0.033333, 'threshold_h_minus_1e-9': h - 1e-9,
                             'passes': 0.033333 >= h - 1e-9}, 'cores': {}}
for k in ten:
    d = {'table_min': T[k]['min_residual2_over_region'], 'found_by': T[k]['min_found_by'],
         'active': T[k]['active_at_minimizer'], 'state': T[k]['amplitudes_s1_1']}
    if str(k) in es:
        on_edge = {key: v for key, v in es[str(k)]['scan'].items() if key.endswith(',0.033333')}
        kmin = min(on_edge, key=on_edge.get)
        d['edge_scan_on_2m_edge_min'] = on_edge[kmin]
        d['edge_scan_on_2m_edge_argmin_s2'] = float(kmin.split(',')[0])
        d['edge_scan_on_edge_range'] = [min(on_edge.values()), max(on_edge.values())]
        d['ratio_scan_over_table'] = on_edge[kmin] / T[k]['min_residual2_over_region']
        d['below_edge_s3_0.02'] = {key: v for key, v in es[str(k)]['scan'].items() if key.endswith(',0.020000')}
    out['cores'][str(k)] = d
lows = {k: min(v['table_min'], v.get('edge_scan_on_2m_edge_min', 1)) for k, v in out['cores'].items()}
out['range_table'] = [min(v['table_min'] for v in out['cores'].values()), max(v['table_min'] for v in out['cores'].values())]
out['range_lowest_found_incl_edge_scan'] = [min(lows.values()), max(lows.values())]
json.dump(out, open(os.path.join(HERE, 'results', 'numeric_details.json'), 'w'), indent=1)
print(json.dumps(out['summarizer_filter']), out['range_table'], out['range_lowest_found_incl_edge_scan'])
for k in ('13', '15', '16'):
    d = out['cores'][k]
    print(k, '%.4e' % d['table_min'], '%.4e' % d['edge_scan_on_2m_edge_min'], d['edge_scan_on_2m_edge_argmin_s2'], ['%.4e' % x for x in d['edge_scan_on_edge_range']], '%.4f' % d['ratio_scan_over_table'], d['below_edge_s3_0.02'])
