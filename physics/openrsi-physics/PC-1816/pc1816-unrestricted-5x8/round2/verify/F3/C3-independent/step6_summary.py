#!/usr/bin/env python3
"""Collect the step outputs into results.json and export the 12 exact Bob
POVMs (line vectors in Z[w], w = exp(2 pi i/3), entry p + q w stored as
[p, q]; effect = c * v v^H / (v^H v))."""
import json, os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import c3lib as L
from step3_exact_cover import exact_rays, cross_conj

if __name__ == '__main__':
    g = L.Geometry()
    R = exact_rays()
    s0 = json.load(open('step0_geometry.json'))
    s1 = json.load(open('step1_cover.json'))
    s2c = json.load(open('step2_dual_CLARABEL.json'))
    s2s = json.load(open('step2_dual_SCS.json'))
    s3 = json.load(open('step3_exact_cover.json'))
    s4 = json.load(open('step4_controls.json'))
    s5 = json.load(open('step5_exact_separators.json'))
    povms = []
    for col in s3['columns']:
        effs = []
        for j, c in zip(col['lines'], col['coefficients']):
            v = cross_conj(R[g.incid[j][0]], R[g.incid[j][1]])
            effs.append({'coef': c, 'v_Zw': [[str(x.a), str(x.b)] for x in v],
                         'annihilated_alice_slots': [[int(s) // 3, int(s) % 3] for s in g.incid[j]]})
        povms.append({'column': col['col'], 'excluded_words': col['excluded_exact'], 'effects': effs})
    res = {
        'claim': 'C3 (track F3): at G = I, mubF6_s5:000|001|002|004|010 has fractional cover exactly 12 and an integer cover with 12 POVM settings',
        'verdict': 'confirmed (not refuted, not overstated); both bounds re-verified, in fact in exact arithmetic',
        'geometry': {k: s0[k] for k in ('rays_match_track_config_up_to_phase', 'n_lines', 'n_planes', 'incidence_hist',
                                        'min_nonzero_overlap', 'max_zero_overlap', 'coincident_ray_pairs')},
        'upper_bound': {
            'label': 'exact (Z[w] arithmetic) construction; POVMs located numerically',
            'columns': len(s3['columns']), 'sizes': s1['sizes'],
            'every_povm_sums_to_I_exactly': all(c['sum_equals_I_exactly'] for c in s3['columns']),
            'all_coefficients_positive': all(c['all_positive'] for c in s3['columns']),
            'each_column_inside_exact_exclusion_set': all(c['column_subset_of_excluded'] for c in s3['columns']),
            'union_of_exact_exclusions_is_all_729_words': s3['union_exact_is_all_729'],
            'float_check_union': s1['union_of_povm_exclusions_is_all'],
            'povm_shape': '4 rank-one effects per setting: coefficients 1, 2/3, 2/3, 2/3 on special lines'},
        'lower_bound': {
            'dual': 'track dual mu (30 words, numerators over 18, total 216/18 = 12), read as input',
            'cg_float_dual_equals_exact_numerators': s2c['cg_dual_matches_exact_numerators'],
            'my_dfs_pricing_clarabel': {k: s2c[k] for k in ('violations', 'nodes', 'stats', 'farley_bound', 'max_feasible_numerator_found')},
            'my_dfs_pricing_scs': {k: s2s[k] for k in ('violations', 'nodes', 'stats', 'farley_bound', 'max_feasible_numerator_found')},
            'exact_separator_check': s5,
            'label': 'exact: 1124 infeasible generator sets, each with a Q(w)-rational separator verified in exact arithmetic; '
                     'no feasible word set of weight > 1'},
        'controls': s4,
        'not_done': ['did not run the track scripts (t1_check.py would overwrite the track data file)',
                     'did not re-run column generation from scratch (the dual is verified directly instead)'],
        'exact_povms': povms}
    json.dump(res, open('results.json', 'w'), indent=1)
    print(json.dumps({k: v for k, v in res.items() if k not in ('exact_povms', 'controls', 'lower_bound')}, indent=1))
    print(json.dumps(res['lower_bound']['exact_separator_check']['stats']))
