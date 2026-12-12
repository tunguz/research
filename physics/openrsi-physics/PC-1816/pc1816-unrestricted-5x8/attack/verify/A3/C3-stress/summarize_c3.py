#!/usr/bin/env python3
"""Aggregate the C3 stress results into summary_c3.json (light, single process)."""
import json
import os

HERE = os.path.dirname(os.path.abspath(__file__))


def load(name):
    p = os.path.join(HERE, name)
    return json.load(open(p)) if os.path.exists(p) else None


def main():
    s28 = load('sample28.json')
    neg = load('negctl_coinc_true.json')
    r0, r1 = load('rest230_s0.json'), load('rest230_s1.json')
    rest = (r0['rows'] if r0 else []) + (r1['rows'] if r1 else [])
    out = {}
    if s28:
        rows = s28['rows']
        out['sample28'] = {
            'tested': len(rows), 'cores': [r['core'] for r in rows],
            'realized_orig_region': sum(r['orig']['ok'] for r in rows),
            'realized_slack_ge_1e-4': sum(r['delta_0.0001']['ok'] for r in rows),
            'realized_slack_ge_1e-3': sum(r['delta_0.001']['ok'] for r in rows),
            'realized_slack_ge_1e-2': sum(r['delta_0.01']['ok'] for r in rows),
            'all_realizations_have_coincident_cross_setting_pair': all(
                r[k]['verify']['n_coincident_pairs'] >= 1 for r in rows for k in ('orig', 'delta_0.01') if r[k]['ok']),
            'max_polar_edge_residual': max(r[k]['verify']['polar_edge_max'] for r in rows
                                           for k in ('orig', 'delta_0.0001', 'delta_0.001', 'delta_0.01')),
            'orig_realizations_with_slack_below_1e-5': [r['core'] for r in rows
                                                        if r['orig']['verify']['triangle_slack'] < 1e-5],
            'delta_1e-2_realizations_with_identical_bases': {
                r['core']: r['delta_0.01']['verify']['identical_settings'] for r in rows
                if r['delta_0.01']['verify']['identical_settings']},
            'delta_1e-2_n_coincident_pairs': {r['core']: r['delta_0.01']['verify']['n_coincident_pairs'] for r in rows},
        }
    if neg:
        rows = neg['rows']
        out['negative_control_exact_coincident_true'] = {
            'tested': len(rows), 'realized': sum(r['orig']['ok'] for r in rows),
            'least_residual2': min(r['orig']['cost'] for r in rows), 'time_s': neg['time_s']}
    if rest:
        ok = [r for r in rest if r['orig']['ok']]
        fail = [r for r in rest if not r['orig']['ok']]
        out['remaining_230_distinct_ray_exact_cores'] = {
            'tested': len(rest),
            'realized_orig_region': len(ok),
            'realized_slack_ge_1e-2': sum(r['delta_0.01']['ok'] for r in rest),
            'all_realizations_have_coincident_cross_setting_pair': all(
                r['orig']['verify']['n_coincident_pairs'] >= 1 for r in ok),
            'max_polar_edge_residual_realized': max(r['orig']['verify']['polar_edge_max'] for r in ok),
            'not_realized': [{'core': r['core'], 'it': r['it'], 'rule': r['rule'], 'n_edges': r['n_edges'],
                              'best_residual2': r['orig']['cost'],
                              'best_state': r['orig'].get('state_info', {}).get('amplitudes_s1_1'),
                              'active': r['orig'].get('state_info', {}).get('active')} for r in fail],
            'it_range_tested': [min(r['it'] for r in rest), max(r['it'] for r in rest)],
        }
    for name in ('deep_fail_193_big.json', 'deep_fail_s1b.json', 'deep_fail_s0.json'):
        d = load(name)
        if d:
            out[name[:-5]] = [{'core': r['core'],
                               'region_big_ok': r.get('region_big', {}).get('ok'),
                               'region_big_residual2': r.get('region_big', {}).get('cost'),
                               'region_big_state': r.get('region_big', {}).get('state_info'),
                               'unrestricted_ok': r['unrestricted']['ok'],
                               'unrestricted_residual2': r['unrestricted']['cost'],
                               'unrestricted_state_sorted': r['unrestricted'].get('amplitudes_sorted_s1_1'),
                               'unrestricted_in_region': r['unrestricted'].get('in_region_m13'),
                               'unrestricted_n_coincident': r['unrestricted'].get('n_coincident_pairs')} for r in d]
    cp = load('coinc_power_check.json')
    if cp:
        out['coincident_checker_higher_limits'] = {
            'cores': [r['core'] for r in cp],
            'certified_with_coincident_rays_at_any_limit_up_to_24': [
                r['core'] for r in cp if any(v[0] for k, v in r.items() if k.startswith('coincident'))],
            'distinct_ray_certificate_reconfirmed_limit6': all(r['distinct_limit6'] for r in cp)}
    hp = load('hp_refine.json')
    if hp:
        out['hp_refine'] = [{'core': r['core'], 'log10_maxres_history': r['log10_maxres_history'],
                             'triangle_slack': r['triangle_slack'],
                             'coincident_pairs_below_1e-40': r['coincident_pairs_below_1e-40'],
                             'smallest_noncoincident_distance': r['smallest_noncoincident_distance']} for r in hp]
    json.dump(out, open(os.path.join(HERE, 'summary_c3.json'), 'w'), indent=1)
    print(json.dumps(out, indent=1)[:6000])


if __name__ == '__main__':
    main()
