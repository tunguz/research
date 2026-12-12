#!/usr/bin/env python3
"""Assemble results.json for the independent verification of claim F2-1."""
import json
import os

D = os.path.dirname(os.path.abspath(__file__))


def load(name):
    p = os.path.join(D, name)
    return json.load(open(p)) if os.path.exists(p) else None


main = load('main_r020.json')
ctrl = {k: load('ctrl_%s.json' % k) for k in ('dropcuts', 'dropsep3', 'r1_4', 'bob7')}
other = {k: load('other_%s.json' % k) for k in ('ball_r006', 'ball_r008', 'ball_r010', 'bp_r015')}
sem = load('semantic.json')
reg = load('region_search.json')

res = {
    'claim': 'F2-1',
    'verdict': 'not refuted; exact certificate independently re-verified',
    'exact_recheck_r_1_5': {
        'label': 'exact (independent standalone checker indep_check.py, own arithmetic in (p + q sqrt(-3))/2 basis, '
                 'own configuration/lines/planes construction, PSD on planes via all principal minors of P K P, '
                 'cap by depth-first branch and bound with per-generator separator bitsets)',
        'result': {k: main[k] for k in ('rays', 'special_lines', 'line_incidence_hist', 'rays_among_lines', 'cuts',
                                        'invalid_cuts', 'separators_used', 'margin_failures',
                                        'min_margin_ratio_tr2_over_r2k0sq', 'weighted_words', 'total_weight', 'cap',
                                        'bnb_nodes', 'bob_times_cap', 'verdict', 'argmax_words')} if main else None,
    },
    'negative_controls_exact': {k: ({kk: v.get(kk) for kk in ('cap', 'bob_times_cap', 'margin_failures', 'verdict')}
                                    if v else None) for k, v in ctrl.items()},
    'other_certificates_exact': {k: ({kk: v.get(kk) for kk in ('radius_squared', 'cuts', 'separators_used', 'total_weight',
                                                              'cap', 'bob_times_cap', 'verdict')} if v else None)
                                 for k, v in other.items()},
    'ilp_cross_check_numerical': {
        'label': 'numerical (HiGHS MILP, integer data), different algorithm for the cap',
        'opt_value': 212, 'mip_gap': 0.0, 'argmax_weight': 212, 'argmax_unseparated_exact': True,
        'source': 'semantic_run1.log',
    },
    'orthonormal_triples_exact': sem['S3_orthonormal_triples'] if sem else None,
    'genuine_strategies_fixed_states_numerical': [
        {k: t[k] for k in ('G', 'radius', 'satisfies_cert_cuts', 'max_excludable_weight_lp_inner', 'nodes')}
        for t in (sem['S2_genuine'] if sem else [])],
    'region_search_numerical': reg,
    'notes': [
        'The 21 rays themselves are among the 90 special lines (perpendicular of the two other rays of a basis); '
        'without them C(T) would be incomplete. They are included by the track and by this check.',
        'No cross-basis orthogonality: line incidences are 75 x 2 (21 rays + 54), 12 x 4, 3 x 7 (sum of pairs 210).',
        'The ball margin is tight (min (TrK)^2 / (r^2 ||K_0||^2) = 1.0000063) but exact.',
        'All genuine excludable weighted-word sets found at states of ball n W\' weigh 185..199 <= cap 212.',
        'Logical chain re-derived: support predicate, deterministic classical strategies = words, '
        'rank-one refinement, completeness of generators, cut validity on W, Cauchy-Schwarz margin, '
        'mixed states via a pure component.',
        'Region search (S4) is an inner approximation (sampled plane terms, Clarabel status optimal only, '
        'cuts imposed with a 1e-9 margin), so its 197 is below the 199 found at the boundary point I/3 by S2; '
        'it is a consistency check, not a bound.',
    ],
}
json.dump(res, open(os.path.join(D, 'results.json'), 'w'), indent=1)
print('written')
