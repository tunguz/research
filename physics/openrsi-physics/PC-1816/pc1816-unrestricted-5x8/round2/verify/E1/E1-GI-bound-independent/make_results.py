#!/usr/bin/env python3
"""Aggregate the independent re-check results into results.json."""
import json
import os

HERE = os.path.dirname(os.path.abspath(__file__))


def load(name):
    p = os.path.join(HERE, name)
    return json.load(open(p)) if os.path.exists(p) else None


def main():
    out = {
        'claim_id': 'E1-GI-bound',
        'verifier': 'independent re-implementation (zgeom.py, check_bound.py); only numeric inputs of the '
                    'track files (bases, test sets, weights, integer matrices) were used',
        'model_rederived': (
            'If a nonzero Bob outcome F annihilates a ray of every word of T, let K be the rays it annihilates: '
            'two non-parallel rays in K force range(F) = their common perpendicular line (generator: one of the '
            'common perpendiculars of the C(18,2) ray pairs, same-basis pairs included, i.e. the 18 Alice rays '
            'themselves), otherwise F is PSD on a^perp for a ray a in every word. So G in cone(E(T)); at G = I, '
            'F = Bob POVM element and the steered rays are conj(u); global conjugation maps the problem to itself.'),
        'exact': {
            'library': load('res_cert_P435.json')['library'],
            'geometry': load('res_cert_P435.json')['geometry'],
            'P435': {k: load('res_cert_P435.json')[k] for k in
                     ['test_set', 'certificates', 'singletons_refuted', 'pairs', 'listed_incompatible_pairs',
                      'dfs', 'verdict']},
            'I36': {k: load('res_cert_I36.json')[k] for k in ['test_set', 'certificates', 'pairs', 'dfs', 'verdict']},
            'I41': {k: load('res_cert_I41.json')[k] for k in ['test_set', 'certificates', 'pairs', 'dfs', 'verdict']},
            'I72': {k: load('res_cert_I.json')[k] for k in ['test_set', 'certificates', 'pairs', 'dfs', 'verdict']},
            'orbits_and_test_sets': load('res_orbits.json'),
            'tight_frame_povms': load('res_frame_check.json'),
        },
        'controls': {
            'mutations': load('res_mutations.json'),
            'note': ('M2/M3 (+1 on one integer entry of every matrix) do not break the bound: the matrices have '
                     'slack (entries ~1e9); M1 (conjugated rays, matrices not conjugated), M4 (random half of the '
                     'matrices) and M5 (trace made >= 0) all break it; M1b (rays and matrices conjugated) '
                     'reproduces it.'),
        },
        'numerical': {
            'float_sign_check_P435': load('res_numcheck_cert_P435.json'),
            'float_sign_check_I41': load('res_numcheck_cert_I41.json'),
            'float_sign_check_I36': load('res_numcheck_cert_I36.json'),
            'float_sign_check_I72': load('res_numcheck_cert_I.json'),
            'sdp_distance_checks': load('res_sdp_check.json'),
            'sdp_all_refuted_sets': load('res_sdp_all.json'),
        },
        'not_reproduced': [
            'the track verifier closed-set enumeration statistics (565,175 / 355,255 / 3,127,627 closed sets; '
            '815 / 630 / 269,316 minimal targets): a different (bottom-up) enumeration was used here, which '
            'reaches the same conclusions; these counts are process statistics, not part of the claim',
            'column generation value 43.5 on the 126 words and the 49.5 upper value (numerical context, not part '
            'of this claim)',
            'maximality of the 41-clique (only the >= 41 bound from the listed 41 words was checked)',
        ],
    }
    json.dump(out, open(os.path.join(HERE, 'results.json'), 'w'), indent=1)
    print('written results.json')


if __name__ == '__main__':
    main()
