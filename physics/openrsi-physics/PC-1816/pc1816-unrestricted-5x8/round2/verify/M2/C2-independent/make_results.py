#!/usr/bin/env python3
"""Aggregate the C2 verification artefacts into results.json (verifier of claim C2, track M2)."""
import json
import os

HERE = os.path.dirname(os.path.abspath(__file__))


def load(name):
    p = os.path.join(HERE, name)
    return json.load(open(p)) if os.path.exists(p) else None


proofs = {
    'R2': 'exact (hand proof): u orthogonal to y0,y1,y2 (a basis of C^3) forces u = 0.',
    "R1'": ('exact (hand proof): a-b-c-d 4-cycle gives a,c in {b,d}^perp; if b,d independent this is a line, so a ~ c; '
            'else b ~ d. K-orthogonal nonzero vectors (same setting) are never proportional (y^*Ky > 0 = y^*Ky\'), so '
            'same-setting disjuncts are false and may be dropped; if both diagonals are same-setting the 4-cycle is impossible.'),
    "R3'": ('exact (two independent hand proofs). (a) Track route re-derived: x_i ~ K y_pi(i) (pole rule, '
            '(K y_l)^* y_j = y_l^* K y_j = 0); K-orthogonality of x gives y_a^* K^3 y_b = 0 (a != b); with '
            'w_j = K^{1/2} y_j orthonormal this is w_a^* K^2 w_b = 0, so K^2 = sum lambda_j w_j w_j^*, and by uniqueness of '
            'the PSD square root K = sum sqrt(lambda_j) w_j w_j^*; hence y_j ~ w_j are eigenvectors of K and x_i ~ K y_pi(i) ~ y_pi(i). '
            '(b) Independent route in Alice\'s picture (orthonormal bases Phi, Psi, e(u,v) <=> phi_u^* G phi_v = 0): '
            'M = Phi^* G Psi is invertible with zeros off the permutation pattern, so monomial; G^2 = G G^* = Phi (M M^*) Phi^* '
            'and G^2 = G^* G = Psi (M^* M) Psi^* with diagonal middles, so Phi and Psi are eigenbases of G^2, hence of G (G > 0); '
            'then 0 = phi_i^* G psi_j = g_i phi_i^* psi_j for j != pi(i), g_i > 0, so phi_i ~ psi_pi(i). Proportionality and '
            'eigen-property transfer to steered vectors because the steering map is invertible and commutes with G. '
            'Positivity of K is essential (K^2 diagonal does not imply K diagonal for indefinite K).'),
    'Q1': 'exact: u = lambda v != 0 gives u^* v = conj(lambda)|v|^2 != 0.',
    'Q2': 'exact: u ~ y_j and u ~ y_k would make y_j ~ y_k, impossible for K-orthogonal nonzero vectors.',
    'Q3': 'exact: proportionality is an equivalence relation on nonzero vectors (same-setting case excluded by Q2).',
    'Q4': 'exact: u = lambda v gives u^* w = conj(lambda) v^* w.',
    'Q5': ('exact: x_i ~ y_j, x_i\' ~ y_j\' (i != i\', j != j\') give the same plane; x_i\'\' and y_j\'\' both span its '
           'K-orthogonal complement (a line, K nondegenerate), so they coincide.'),
    'c0_specialisation': ('exact: with all c = 0, R1\' clauses lose their c-literals (no 4-cycle), R3\' clauses become the '
                          'hexagon ban, Q1-Q5 are satisfied; clause-set comparison with nonmax/graph_sat.py agrees for P = 3, 4, 5.'),
}

enc = load('encoding_compare.json')
ex = {s: load('results_exact_seed%d.json' % s) for s in (303, 404)}
tr4 = load('track_rules_test_P4_seed7.json')
tr5 = load('track_rules_test_P5_seed8.json')

tot_viol = {}
tot_cnt = {}
for s, r in ex.items():
    if r is None:
        continue
    for k, v in r['violations'].items():
        tot_viol[k] = tot_viol.get(k, 0) + v
    for k, v in r['counts'].items():
        tot_cnt[k] = tot_cnt.get(k, 0) + v

res = {
    'claim': 'C2 (track M2): which steered-basis rules survive with coincident rays (R2 unchanged, R1\', R3\', Q1-Q5, c=0 specialisation)',
    'verdict': {'refuted': False, 'overstated': False},
    'labels': {
        'hand_proofs': 'exact (derivation, re-done independently; R3\' by two routes)',
        'encoding_compare': 'exact (clause-set equality, my generator from the stated rules vs track cmodel.build vs archived graph_sat.py)',
        'exact_rules_check': 'consistency check in exact integer arithmetic (not a proof): 0 violations',
        'track_reproduction': 'numerical (track script re-run, output redirected here)',
    },
    'proofs': proofs,
    'encoding_compare': enc,
    'exact_rules_check': {
        'per_seed': {s: ({k: v for k, v in r.items() if k != 'examples'} if r else None) for s, r in ex.items()},
        'total_trials': sum(r['trials'] for r in ex.values() if r),
        'total_counts': tot_cnt,
        'total_violations': tot_viol,
    },
    'track_reproduction': {'P4_seed7_20000': tr4, 'P5_seed8_8000': tr5},
    'notes': [
        'Track evidence wording "every family\'s premises exercised" cannot hold literally for R2, Q1, Q2: their clauses are '
        'all-negative (forbidden patterns), so a fully exercised premise would itself be a violation; the track logs list '
        'premise counts only for R1, R3, Q3, Q4, Q5 (Q6). Cosmetic; does not affect the claim.',
        'The rules are necessary conditions only (soundness); completeness of the rule set is not claimed and was not tested.',
        'Rules 4-5 of the archived list (pole rule, positivity) also survive unchanged (they never assume distinct rays); C2 does not discuss them.',
    ],
}
json.dump(res, open(os.path.join(HERE, 'results.json'), 'w'), indent=1, default=str)
print(json.dumps({'total_trials': res['exact_rules_check']['total_trials'], 'total_violations': tot_viol,
                  'encoding_all_match': enc and enc.get('all_match'),
                  'track_P4': tr4 and tr4['violations'], 'track_P5': tr5 and tr5['violations']}))
