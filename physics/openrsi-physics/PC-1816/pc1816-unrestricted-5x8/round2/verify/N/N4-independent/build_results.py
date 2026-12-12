#!/usr/bin/env python3
"""Collect verifier N4's outputs into results.json."""
import glob
import json
import os

HERE = os.path.dirname(os.path.abspath(__file__))


def load(p):
    p = os.path.join(HERE, p)
    return json.load(open(p)) if os.path.exists(p) else None


def main():
    ex = load('exact_check_wcerts.json')
    sets = load('sets_check.json')
    dead = load('dead_at_I_e57_1-4-11-12-16-17.json')
    wpt = load('wpoint_e57_1-4-11-12-16-17_CLARABEL.json')
    shapes = {}
    for p in sorted(glob.glob(os.path.join(HERE, 'wshape_*.json'))):
        r = json.load(open(p))
        shapes[os.path.basename(p)] = {'lib': r['lib'], 'idx': r['idx'], 'solver': r['solver'],
                                       'max_lambda_min': r['max_lambda_min']['value'],
                                       'max_lambda_min_status': r['max_lambda_min']['status'],
                                       'max_support_over_16_gellmann_directions': r['max_support'],
                                       'statuses': sorted({s['status'] for s in r['supports']})}
    cg = []
    if os.path.exists(os.path.join(HERE, 'cg_round_one_code.jsonl')):
        cg = [json.loads(l) for l in open(os.path.join(HERE, 'cg_round_one_code.jsonl')) if l.strip()]
    gpt = load('wpoint_gauss2_1-9-23-37-39_CLARABEL.json')
    out = {
        'verifier': 'N4-independent', 'claim': 'N4',
        'labels': 'exact = exact arithmetic (Fractions over Q(sqrt3)(i)); numerical = CVXPY SDP (Clarabel/SCS) or LP',
        'exact_certificate_recheck': {
            'label': 'exact',
            'checker': 'exact_check.py (own code: single field Q(sqrt3)(i), canonicalised rays, '
                       'PSD-on-a^perp via all principal minors of P H P, P = |a|^2 I - a a^dag)',
            'library_crosscheck_vs_round_one_float_library': None if ex is None else ex['library_rays_bases'],
            'n_checked': None if ex is None else ex['n'], 'n_ok': None if ex is None else ex['n_ok'],
            'time_s': None if ex is None else ex['time_s']},
        'set_identities_from_round_one_files': sets,
        'counterexample_dead_at_I_but_W_nonempty': {
            'config': ['e57', [1, 4, 11, 12, 16, 17]],
            'round_one_status': 'dead at G = I: 8 unexcludable words, exact Q(omega) certificates by round-one '
                                'skeptic C2/C8-logic (attack/verify/C2/C8-logic/out/dead_cert_qw_e57_1-4-11-12-16-17.json); '
                                'listed by C2 among the 314 orbits with bound > 7 (cg lb 12.5); not in C2 dead_list.txt',
            'dead_at_I_exact_recheck_here': None if dead is None else {
                'n_words_tested': dead['n_words_tested'], 'n_dead_words_exact': dead['n_dead_words_exact'],
                'words': [c['word'] for c in dead['certificates'] if c['exact_ok']]},
            'W_nonempty_numerical_here': None if wpt is None else {
                'max_lambda_min_over_W': wpt['max_lambda_min']['value'],
                'max_lambda_min_status': wpt['max_lambda_min']['status'],
                'points': wpt['points']},
            'in_track_N_wcerts': False},
        'W_shape_numerical': shapes,
        'covers_at_I_round_one_code_numerical': cg,
        'covers_at_I_round_one_code_failed': [{'lib': 'e57', 'idx': [0, 1, 10, 12, 14], 'claimed': 12,
            'result': "round one's column_generation raised RuntimeError('node limit') (2,000,000 nodes) in its first pricing round; not reproduced here",
            'log': 'cg_round_one_0-1-10-12-14_nodelimit.log'}],
        'cg_round_one_code_at_points_of_W_0-10-11-12-16_sampled': load('cg_points_e57_0-10-11-12-16.json'),
        'gauss2_1-9-23-37-39_numerical': gpt,
        'robust_bound_0-10-11-12-16_pairwise_numerical': load('pairs_robust_e57_0-10-11-12-16.json'),
        'nonempty_W_for_the_35_uncertified_of_314_numerical': [json.loads(l) for l in open(os.path.join(HERE, 'nonempty_35.jsonl')) if l.strip()]
            if os.path.exists(os.path.join(HERE, 'nonempty_35.jsonl')) else None,
        'not_checked': ['covers 19 and 12 for [0,10,11,12,13], [0,10,11,12,14] were not re-run here '
                        '(already reproduced by round one SCS and by track N with round one code)',
                        'cover 12 for [0,1,10,12,14]: round one code hit its node limit; not reproduced',
                        'no exact certificate of W-nonemptiness for e57 [1,4,11,12,16,17] (numerical only)'],
        'verdict': {'refuted': False, 'overstated': True,
                    'reason': 'first sentence holds for C2 dead lists (1,923 + 27) but not for every configuration '
                              'round one found dead at G = I: e57 [1,4,11,12,16,17] is dead at I (exact) with nonempty W (numerical)'},
    }
    json.dump(out, open(os.path.join(HERE, 'results.json'), 'w'), indent=1, default=list)
    print(json.dumps({k: (v if k != 'set_identities_from_round_one_files' else '...') for k, v in out.items()},
                     indent=1, default=list)[:5000])


if __name__ == '__main__':
    main()
