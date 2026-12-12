#!/usr/bin/env python3
"""Assemble results.json for skeptic C6-stress (track F3, claim C6)."""
import json
import os

HERE = os.path.dirname(os.path.abspath(__file__))


def jl(fn):
    p = os.path.join(HERE, fn)
    return [json.loads(l) for l in open(p)] if os.path.exists(p) else []


pv = jl('pairverify_tight_3.jsonl') + jl('pairverify_rest_3.jsonl')
probe = jl('probe_points.jsonl')
pos_cab = json.load(open(os.path.join(HERE, 'poscontrol_cab.json')))
pos_7 = json.load(open(os.path.join(HERE, 'poscontrol_seven.json')))
flag = json.load(open(os.path.join(HERE, 'flagcheck.json')))
cc15 = json.load(open(os.path.join(HERE, 'crosscheck15.json')))
orb = json.load(open(os.path.join(HERE, 'orbits.json')))
tg = json.load(open(os.path.join(HERE, 'tightgreedy.json')))
res = {
    'claim': 'C6 (track F3, negative-search): no game with product < 45 found at G = I and the 353 tested points of W; '
             'no orbit has a tested minimum <= T(m); the only integer cover away from I/3 (flagged point) needed 21 settings.',
    'checks': {
        'resummarize': 'summarize.py copied (summarize_copy.py) and re-run on F3 data; table and counts identical to F3 results.json; '
                       'flag_min_le_T false for all 24 larger-W orbits (logs/summarize_copy.log, results_resummarized.json).',
        'records': '365 raw point records, 353 distinct (orbit, point, near) keys (12 exact duplicates), none with an error or outside W '
                   'by F3 SOCP status (logs/data_checks.log, point_margins.json).',
        'orbit_enumeration': {'result': orb, 'note': 'independent brute-force orbit count (rays compared numerically): '
                              'N=6 sizes 2-6: 3/6/11/13/17 orbits, N=12 size 3: 50 orbits; every orbit has exactly one F3 name '
                              '(incl. the skipped F1/F2 orbit). Label: exact combinatorics with float ray identification.'},
        'pair_reverification': {
            'method': 'pairverify.py: rays rebuilt from orbit names (agree with F3 cfg for 24/24 orbits); per pair, cutting-plane LP '
                      '(HiGHS) for a dual separator Z, then Z + delta I checked directly against every line and shared plane; '
                      'certified iff tr(Z\'G) < -1e-9. Label: numerical (float-checked certificates).',
            'records': len(pv), 'pairs': sum(r['pairs'] for r in pv), 'certified': sum(r['certified'] for r in pv),
            'excludable_found': sum(len(r['excludable']) for r in pv), 'unclear': sum(len(r['unclear']) for r in pv),
            'points_with_unclear_pairs': [(r['name'], r['point'], r['size'], r['certified_bound'], r['T']) for r in pv if r['unclear'] or r['excludable']],
            'min_margin_after': min(r['margin_after'] for r in pv),
            'points_with_margin_after_le_0': [(r['name'], r['point'], r['certified_bound'], r['T']) for r in pv if r['margin_after'] <= 0],
            'tight_points (margin<=3)': [(r['name'], r['point'], r['size'], r['certified'], r['pairs'], r['T'], r['worst_certified_margin']) for r in pv if r['size'] - r['T'] <= 3]},
        'flagged_point': {
            'name': 'mubF6_s6:000|001|002|004|010|011', 'point': 'D210_t0.10',
            'f3_9_word_set_pairs_certified': '%d/%d' % (flag['certified'], flag['pairs']),
            'independent_greedy_certified_set_size': flag['extra_greedy_best'],
            'crosscheck_of_that_set_with_F3_Cone': {'pairs': len(cc15), 'my_certified': sum(o['mine'] == 'certified' for o in cc15),
                                                    'F3_Cone_feasible': sum(o['f3_cone_feasible'] for o in cc15),
                                                    'min_primal_residual_my_cone': min(o['my_primal_resid'] for o in cc15),
                                                    'min_primal_residual_F3_generators': min(o['f3_primal_resid'] for o in cc15 if o['f3_primal_resid'] is not None)},
            'f3_cg_runs': 'flag_*_D210_t0.10.json: Farley 9.82 (iteration 8, exact pricing), CG incomplete, integer cover 24; '
                          'flag_*_seedI.json: Farley 9.33, CG incomplete, integer cover 21. So two integer covers were computed; '
                          '21 is an upper bound over generated columns, not a proven minimum. results.json method note still says '
                          '"Farley bound 8.0" (stale).'},
        'positive_controls_G_eq_I': {
            'cabello_true_9': [{k: v for k, v in o.items() if k not in ('set', 'sizes')} for o in pos_cab],
            'seven_basis_true_7': [{k: v for k, v in o.items() if k not in ('set', 'sizes')} for o in pos_7],
            'note': 'pairwise-incompatible sets never exceed the known cover number (mine: max 9 for Cabello, 6 for the seven-basis; F3 code: 8 and 5).'},
        'f3_verifiers_rerun': {'verify_t1_exact.py': 'separators 1356 verified, >= 12 settings at G = I (logs/verify_t1_exact_rerun.log)',
                               'verify_wcert_fourier.py': '69 verified, 0 failed, 69 negative controls rejected (logs/verify_wcert_fourier_rerun.log)'},
        'tight_points_stronger_greedy': {'note': 'independent certified greedy, 25 s per point, at the 7 tested points with F3 margin <= 2',
                                         'per_point': [(o['name'], o['point'], o['f3_indep_lb'], o['bound']) for o in tg]},
        'untested_state_probe': {
            'note': 'random convex combinations of 2-3 W extreme points (2% inward) of the four tightest m=7 orbits, scale s in {0.15,0.4,0.8}; '
                    'greedy certified pairwise-incompatible sets, 25 s per point. Outside the claim scope (claim is about tested points).',
            'points': len(probe), 'min_bound': min((p['bound'] for p in probe), default=None),
            'points_with_bound_le_6': [(p['name'], p['point'], p['bound']) for p in probe if p['bound'] <= 6],
            'per_point': [(p['name'], p['point'], [round(x, 4) for x in p['eig']], p['bound']) for p in probe]}},
    'not_checked': ['round-one I/3 lower bounds (Farley bounds of incomplete CG, e.g. 6.43, 6.95, 7.33, 8.25 for m = 7) were taken as given',
                    'W membership of the tested points (F3 SOCP) was not re-derived',
                    'the W = {I/3} classification of 6 orbits (numerical) was not re-derived'],
}
json.dump(res, open(os.path.join(HERE, 'results.json'), 'w'), indent=1)
print(json.dumps({k: (v if k != 'per_point' else '...') for k, v in res['checks']['untested_state_probe'].items() if k != 'per_point'}))
print('pairs', res['checks']['pair_reverification']['pairs'], 'certified', res['checks']['pair_reverification']['certified'])
