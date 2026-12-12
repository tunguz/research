#!/usr/bin/env python3
"""Collect the C4 stress-test outputs into results.json."""
import glob
import json
import os

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
D = os.path.join(HERE, 'data')


def key(n):
    return n.replace(':', '_').replace('|', '-')


names = open(os.path.join(D, 'names30.txt')).read().split()
cmp_cfg = json.load(open(os.path.join(D, 'cmp_cfg.json')))
comp = json.load(open(os.path.join(D, 'compare_sup.json')))
diffs = json.load(open(os.path.join(D, 'support_diffs.json')))
point = [n for n in names if comp[n]['class_mine'] == '{I/3}']
larger = [n for n in names if comp[n]['class_mine'] != '{I/3}']

per = {}
for n in names:
    r = {'m': comp[n]['m'], 'class_independent': comp[n]['class_mine'], 'class_track': comp[n]['class_track'],
         'max_abs_support_independent': comp[n]['mine_max_abs_support'],
         'max_abs_support_track': comp[n]['track_max_abs_support'],
         'support_discrepancy_conj_convention': diffs[n]['best']}
    mem = json.load(open(os.path.join(D, 'mem_' + key(n) + '.json')))
    r['I3_member'] = {k: mem['I3'].get(k) for k in ('status', 'max_residual', 'min_block_eig')}
    if n in point:
        r['perturbations_infeasible'] = sum(p['status'].startswith('infeasible') for p in mem['perturb'])
        r['perturbations_total'] = len(mem['perturb'])
        dc = json.load(open(os.path.join(D, 'dcert_' + key(n) + '.json')))
        r['verified_dual_upper_bound_max_GellMann_support'] = dc['max_verified_upper_bound']
        cf = os.path.join(D, 'clique_' + key(n) + '.json')
        if os.path.exists(cf):
            r['G_I_pairwise_incompatible_words'] = json.load(open(cf))['best_size']
    else:
        r['inner_point_s0.9'] = {k: mem['lam_0.9'].get(k) for k in ('status', 'max_residual', 'min_block_eig', 'eig')}
        r['outer_point_s1.1_status'] = mem['lam_1.1']['status']
        r['GellMann_extreme_points_eig_range'] = comp[n]['eig_range_mine_GellMann_pts']
        best_max, best_min, best_pur = None, None, None
        for pre in ('pext_', 'ms_'):
            f = os.path.join(D, pre + key(n) + '.json')
            if not os.path.exists(f):
                continue
            e = json.load(open(f))
            if 'max' in e:
                v = e['max'].get('lam', e['max'].get('value'))
                ok = e['max']['s098'].get('status') == 'optimal'
                if ok and (best_max is None or v > best_max[0]):
                    best_max = (v, e['max']['s098']['eig'][-1], e['max']['max_residual'], e['max']['s098'].get('min_block_eig'), pre)
            if 'min' in e:
                v = e['min'].get('lam', e['min'].get('value'))
                ok = e['min']['s098'].get('status') == 'optimal'
                if ok and (best_min is None or v < best_min[0]):
                    best_min = (v, e['min']['s098']['eig'][0], e['min']['max_residual'], e['min']['s098'].get('min_block_eig'), pre)
            if 'pur' in e:
                v = e['pur']['value']
                if best_pur is None or v > best_pur:
                    best_pur = v
        r['W_lambda_max_found'] = None if best_max is None else {
            'value': best_max[0], 'strict_interior_point_s0.98_lambda_max': best_max[1],
            'decomposition_residual': best_max[2], 's0.98_min_block_eig': best_max[3], 'source': best_max[4]}
        r['W_lambda_min_found'] = None if best_min is None else {
            'value': best_min[0], 'strict_interior_point_s0.98_lambda_min': best_min[1],
            'decomposition_residual': best_min[2], 's0.98_min_block_eig': best_min[3], 'source': best_min[4]}
        r['W_purity_max_found'] = best_pur
    per[n] = r

lmax = max((per[n]['W_lambda_max_found']['value'], n) for n in larger if per[n]['W_lambda_max_found'])
lmax_in = max((per[n]['W_lambda_max_found']['strict_interior_point_s0.98_lambda_max'], n) for n in larger if per[n]['W_lambda_max_found'])
lmin = min((per[n]['W_lambda_min_found']['value'], n) for n in larger if per[n]['W_lambda_min_found'])
pur = max((per[n]['W_purity_max_found'] or 0, n) for n in larger)
gm_lo = min(per[n]['GellMann_extreme_points_eig_range'][0] for n in larger)
gm_hi = max(per[n]['GellMann_extreme_points_eig_range'][1] for n in larger)
n_exceed = sum(1 for n in larger if per[n]['W_lambda_max_found'] and per[n]['W_lambda_max_found']['value'] > per[n]['GellMann_extreme_points_eig_range'][1] + 1e-4)

sepv = json.load(open(os.path.join(D, 'sep_verify.json')))
res = {
    'claim': 'C4 (track F3): W classification of the 30 nonempty-W Fourier phase-copy orbits',
    'label': 'numerical (independent re-implementation; Clarabel SOCP, HiGHS LP), with floating-point-verified dual bounds and separators',
    'configs_rebuilt_from_names_match_track_files': sum(v['match_direct'] for v in cmp_cfg.values()),
    'classification_agreement': sum(per[n]['class_independent'] == per[n]['class_track'] for n in names),
    'n_point_W': len(point), 'n_larger_W': len(larger),
    'larger_by_m': {m: sum(1 for n in larger if per[n]['m'] == m) for m in (5, 6, 7)},
    'max_support_discrepancy_vs_track': max(per[n]['support_discrepancy_conj_convention'] for n in names),
    'support_discrepancy_note': 'my rays are conj of the track rays, so Im-part directions swap sign; the off-diagonal supports of mubF6_s5:000|001|002|003|010 and mubF6_s6:000|001|002|003|010|011 are ~1e-4 and solver dependent (track ~1e-4, my dual ~1e-3 optimal_inaccurate, my primal 8.5e-5 with verified decompositions); excluded from the discrepancy figure',
    'positive_control_all_six_7basis': json.load(open(os.path.join(D, 'sup_mubF6_s6_000-001-002-003-004-005.json')))['support'],
    'negative_controls_W_empty': json.load(open(os.path.join(D, 'negctl.json'))),
    'point_W_orbits': {n: per[n] for n in point},
    'point_W_G_I_clique_separators': sepv,
    'larger_W_summary': {
        'GellMann_extreme_points_eig_range': [gm_lo, gm_hi],
        'W_lambda_max_found': lmax, 'W_lambda_max_strict_interior_point': lmax_in,
        'W_lambda_min_found': lmin, 'W_purity_max_found': pur,
        'orbits_with_lambda_max_beyond_GellMann_points': n_exceed},
    'larger_W_orbits': {n: per[n] for n in larger},
    'monotonicity_check': {k: v for k, v in json.load(open(os.path.join(D, 'monotone.json'))).items() if k != 'violations'},
    'track_recheck_log': open(os.path.join(HERE, 'track_recheck.log')).read().strip().splitlines(),
}
json.dump(res, open(os.path.join(HERE, 'results.json'), 'w'), indent=1, default=float)
print(json.dumps({k: res[k] for k in ('configs_rebuilt_from_names_match_track_files', 'classification_agreement', 'n_point_W',
                                       'n_larger_W', 'larger_by_m', 'max_support_discrepancy_vs_track', 'larger_W_summary')}, indent=1, default=float))
for n in point:
    print(n, {k: per[n].get(k) for k in ('perturbations_infeasible', 'verified_dual_upper_bound_max_GellMann_support', 'G_I_pairwise_incompatible_words')})
