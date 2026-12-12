#!/usr/bin/env python3
"""Assemble results.json for the C3 stress verification from the component files."""
import json
import os

HERE = os.path.dirname(os.path.abspath(__file__))


def load(name):
    p = os.path.join(HERE, name)
    if not os.path.exists(p):
        return None
    if name.endswith('.jsonl'):
        return [json.loads(l) for l in open(p) if l.strip()]
    return json.load(open(p))


def main():
    up = load('upper.json')
    lo = load('lower_main.json')
    out = {
        'claim': 'C3 (track F3): at G = I, mubF6_s5:000|001|002|004|010 has fractional cover exactly 12 and an '
                 'integer cover with 12 POVM settings, so it needs exactly 12 Bob settings at the maximally '
                 'entangled state (upper bound numerical).',
        'verdict': 'confirmed; both bounds re-verified independently in exact arithmetic',
        'reproduction': load('repro_t1_check_mu.json'),
        'track_exact_verifier_log': open(os.path.join(HERE, 'track_verify_t1_exact.log')).read().strip().splitlines()[:2]
        if os.path.exists(os.path.join(HERE, 'track_verify_t1_exact.log')) else None,
        'model_consistency': None if up is None else {k: up[k] for k in (
            'config_matches_track_file', 'rays_pairwise_distinct', 'n_lines', 'n_planes', 'line_incidence_hist',
            'generator_masks_equal_track', 'line_masks_equal_track')},
        'upper_bound_exact': None if up is None else {
            'cover_size': up['cover_size'], 'cover_sizes': up['cover_sizes'],
            'cover_union_is_all_729': up['cover_union_is_all_729'],
            'all_columns_exact_rational_povm': up['all_columns_exact_povm'],
            'outcomes_per_column': [c['n_outcomes'] for c in up['columns']],
            'label': 'exact (rational weights on Eisenstein-integer special lines; identity and exclusions '
                     'checked in exact arithmetic)'},
        'explicit_game_classical_check': load('game_check.json'),
        'complementary_slackness': None if up is None else {
            'dual_support': up['dual_support'], 'dual_sum_times_18': up['dual_sum_times_18'],
            'cover_column_weights_times_18': up['cover_column_weights_times_18'],
            'support_word_cover_multiplicities': up['support_word_cover_multiplicities']},
        'lower_bound_exact_independent': None if lo is None else lo['summary'],
        'lower_bound_label': 'exact (independent code: exact Eisenstein incidences, exhaustive enumeration of '
                             'heavy closed sets, Q(w) separators checked in exact rationals)',
        'controls': {
            'lp_duality_perturbation': load('lower_controls.jsonl'),
            'certifier_negative_control': None if load('neg_control_certifier.json') is None else {
                k: v for k, v in load('neg_control_certifier.json').items() if k != 'cover_columns'},
            'cabello_positive_control': load('generic_cabello.json'),
            'seven_basis_positive_control': load('generic_m7.json'),
        },
        'notes': [
            'A first version of the separator SDP fixed tr Z = -1 together with -I <= Z <= I; that '
            'normalisation excludes valid separators and reported 1332 spurious "feasible?" verdicts '
            '(lower_main_buggy_normalisation.*). Corrected to tr Z <= -s; all 1356 then certified exactly. '
            'The negative control shows the corrected certifier does not certify feasible sets.',
            'Heavy closed sets: 95,814 here vs 95,815 in the track verifier, which also counts supp(mu) itself '
            '(the intersection of the empty family); minimal sets 1,356 in both.',
            'The full 94-iteration column generation (about 28 min) was not re-run; its outputs (dual, cover) '
            'were verified directly instead.',
            'Scope: G = I only (maximally entangled state); no statement about other states.',
        ],
    }
    json.dump(out, open(os.path.join(HERE, 'results.json'), 'w'), indent=1)
    print('written results.json')


if __name__ == '__main__':
    main()
