#!/usr/bin/env python3
"""Verifier C3: aggregate all checks into results.json."""
import glob
import json
import os

HERE = os.path.dirname(os.path.abspath(__file__))
os.chdir(HERE)


def load(f):
    return json.load(open(f)) if os.path.exists(f) else None


res = {'claim': 'C3 (track M1, numerical): 5-setting loop did not converge; 56 rounds / 170 candidates / ~88 min; '
                'every candidate numerically unrealizable (real3, SMAX 7); 170 numerical cores without saturating; '
                'formula with 29 certified + 141 provisional blocks still SAT',
       'counts_check': load('counts_check.json'),
       'embed_sanity': load('embed_sanity.json'),
       'sat_recheck_glucose4': None, 'numerical_recheck': {}, 'nearmiss': {}}
sr = load('sat_recheck_glucose4.json')
if sr:
    fm = sr.get('final_model', {})
    res['sat_recheck_glucose4'] = {k: v for k, v in sr.items() if k != 'final_model'}
    res['sat_recheck_glucose4']['final_model_summary'] = {k: v for k, v in fm.items() if k not in ('edges', 'groups')}
    res['sat_recheck_glucose4']['final_model_edges'] = fm.get('edges')
    res['sat_recheck_glucose4']['final_model_groups'] = fm.get('groups')
recs = []
for f in ['num_prov_shard0.json', 'num_prov_shard1.json']:
    d = load(f)
    if d:
        recs += d['records']
res['numerical_recheck']['provisional_active'] = {
    'n_tested': len(recs), 'n_realizable': sum(r['realizable'] for r in recs),
    'starts_per_core': 32, 'box': 'g_max/g_min <= e^7 = 1096.6 (hard bounds, trf)',
    'n_best_at_box_boundary': sum(1 for r in recs if r['ratio_at_best'] > 1096.0),
    'min_best_maxres': min((r['best_maxres'] for r in recs), default=None),
    'interior_small_residual': [r for r in recs if r['ratio_at_best'] < 1096.0 and r['best_maxres'] < 1e-4]}
for f in ['num_pos_ctrl.json', 'num_exact_ctrl.json']:
    d = load(f)
    if d:
        rr = d['records']
        res['numerical_recheck'][f[:-5]] = {'n': len(rr), 'n_realizable': sum(r['realizable'] for r in rr),
                                            'starts': d['starts'], 'records': rr}
for f in sorted(glob.glob('nearmiss_*.json')):
    d = load(f)
    res['nearmiss'][f] = {'label': d['label'], 'rmax': d['rmax'], 'n_stages': len(d['stages']),
                          'first_stage': d['stages'][0], 'last_stage': d['stages'][-1], 'polish': d['polish']}
pr = load('probe_prov68.json')
det = load('probe_prov68_detail.json')
wit = load('prov68_realization_r400.json')
res['prov68'] = {
    'finding': 'provisional block 68 (12 edges, 5 settings, minimal numerical core from round 22, not a whole '
               'candidate) is numerically REALIZABLE inside the admissible region, with distinct rays',
    'probe_runs': pr['runs'] if pr else None,
    'realizations_found': det['summary']['n_realizations'] if det else None,
    'ratios_sample': det['summary']['ratios'] if det else None,
    'max_cross_overlap_min_over_realizations': det['summary']['min_over_realizations_of_max_cross_overlap'] if det else None,
    'witness_file': 'prov68_realization_r400.json',
    'witness_summary': {k: v for k, v in (wit or {}).items() if not k.startswith('alice')},
    'its_candidate': 'not realizable by my realizer (best max residual ~0.32 for ratio bounds 676 .. 1e5)'}
ex = load('explore68.json')
if ex:
    res['explore68'] = {'sat_calls': ex.get('sat_calls'), 'n_tested': len(ex['tested']),
                        'n_realizable': sum(r['realizable'] for r in ex['tested']),
                        'tested_summary': [{k: v for k, v in r.items() if k not in ('S', 'groups')} for r in ex['tested']]}
res['prov68']['conditioning'] = load('prov68_jacobian.json')
res['prov68']['triangle_condition'] = {
    'unconstrained_realizations_box676': load('tri_check_prov68.json'),
    'ravi_search_with_triangle_inequality': {k: v for k, v in (load('prov68_triangle.json') or {}).items()},
    'ravi_search_positive_control_prov123_minus_edge9': open('tri_pos123.log').read() if os.path.exists('tri_pos123.log') else None,
    'reading': 'every realization of block 68 found violates the state condition s1 < s2 + s3 (max margin -0.21); '
               'with the triangle inequality built in (Ravi parametrisation, 150 starts) none was found, while the same '
               'search realizes a positive control in 8 starts: block 68 is realizable in the track\'s stated region '
               '(SMAX 7 box, ratio <= 676) but apparently not in the full admissible region'}
sm = load('num_satmodel.json')
res['final_sat_model_realizability'] = sm['records'] if sm else None
json.dump(res, open('results.json', 'w'), indent=1)
print('written results.json')
