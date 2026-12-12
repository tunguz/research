#!/usr/bin/env python3
"""Assemble results.json for the C5 verification from the component outputs (own code)."""
import json, os
O = os.path.dirname(os.path.abspath(__file__))
L = lambda f: json.load(open(os.path.join(O, f)))
A, B, C, D, E, F = (L('a_closure_controls.json'), L('b_rup_controls.json'), L('c_lex_controls.json'),
                    L('d_semantics.json'), L('e_lex_forged_image.json'), L('f_exact_witness.json'))
valid_proofs = {
 'mutate_chain': 'VALID (vacuous): premise P((0,1),(0,2),-3) joins two outcomes of one setting; a = l K^-3 b with a^*K b = 0 would need b^*K^-2 b = 0, impossible for K > 0. Original clause was -P((0,2),(1,2),0) | -P((0,1),(0,2),-3) | P((0,1),(1,2),-3).',
 'mutate_perp': 'VALID (vacuous): with a=(2,1), d=(2,2), b=(0,2), c=(3,2): I(b,c) makes b, K^2 c independent, H(a,0,b,c,2) and H(d,-2,b,c,2) put a and K^-2 d on the same line, so a = l K^-2 d and a^*K d = conj(l) d^*K^-1 d != 0, contradicting K-orthonormality of setting 2. The premises are jointly unsatisfiable, so any conclusion is valid.',
 'mutate_eigR_wrong_eigenvector': 'VALID: E((0,2)) with the pair (0,0),(0,1) of the SAME setting. X2 eigenvector => X0, X1 lie in the K-invariant plane X2-perp; with Y = K^(1/2) X orthonormal there, X0^*K^n X1 = Y0^*K^(n-1) Y1, and for t != 0 Y0^*K^t Y1 = 0 iff Y0, Y1 are eigenvectors of K on that plane (or K is scalar there) -- independent of t. So R(X0,X1,-3) <=> R(X0,X1,-2).'}
res = {
 'claim': 'C5 (track M1): the checkers are discriminating',
 'checker_closure_7_controls_rejected': A['all_7_rejected'],
 'checker_closure_positive_control_accepted': A['positive_accepted'],
 'semantic_status_of_7_controls': {
   'mutate_trans': 'UNSOUND (exact rational witness, f_exact_witness.json; numerical too)',
   'mutate_pole': 'UNSOUND (exact rational witness)',
   'perp_without_independence': 'UNSOUND (exact rational witness, uses coincident rays, allowed under --no-distinct)',
   'eigR_without_E': 'UNSOUND (exact rational witness)',
   'mutate_perp': valid_proofs['mutate_perp'],
   'mutate_chain': valid_proofs['mutate_chain'],
   'mutate_eigR_wrong_eigenvector': valid_proofs['mutate_eigR_wrong_eigenvector']},
 'numerical_semantics_of_controls': {k: v['verdict'] for k, v in D['controls'].items()},
 'exact_witnesses': F,
 'random_mutation_campaign': {'n': len(D['campaign']), 'summary': D['campaign_summary'],
    'accepted_and_unsound': len(D['accepted_and_unsound']),
    'originals_with_spurious_witness': len(D['originals_with_witness']),
    'label': 'numerical (semantic search) + checker run on one-clause CNFs; restarts 6 per clause, so no-witness is not a proof of validity'},
 'lex_premise': {
    'own_invariance_original': all(C['own_invariance_original']),
    'own_invariance_after_deletion': {k: v['invariant'] for k, v in C['own_invariance_after_deletion'].items()},
    'runs': {k: (v['last_line'], v['invariance_line'], v['lazy_line']) for k, v in C['lex_premise_runs'].items() if v},
    'forged_image_controls': {k: E[k]['last_line'] for k in ('a_true_image', 'b_one_edge_changed', 'c_wrong_recorded_relabel')},
    'forged_image_as_expected': E['as_expected'],
    'note': 'the track forged-lazy control (and our analogue) fails only the count check len(lazy_images)==len(lazy); the lazy line even prints 1/1. The image check itself is exercised in e_lex_forged_image.json and works.'},
 'rup_checkers': {
    'P4B11_noclosure': {'sat': B['P4B11']['sat_check_noclosure'], 'drup_check': B['P4B11']['drup_check_noclosure']['tail'][-1],
                        'indep_rup': B['P4B11']['indep_rup_noclosure']['tail'][0], 'own_rup': B['P4B11']['own_rup_noclosure']},
    'P3coinc_noclosure': {'sat': B['P3coinc']['sat_check_noclosure'], 'drup_check': B['P3coinc']['drup_check_noclosure']['tail'][-1],
                          'indep_rup': B['P3coinc']['indep_rup_noclosure']['tail'][0], 'own_rup': B['P3coinc']['own_rup_noclosure']},
    'P3coinc_corruptions': {k: {'drup_check': v['drup_check']['tail'][-1], 'indep_rup': v['indep_rup']['tail'][-1][-60:],
                                'own': v['own']['status']} for k, v in B['P3coinc_corruptions'].items()},
    'nit': 'indep_rup.py exits with code 0 also when NOT VERIFIED (status only in the printed JSON)'},
 'not_checked': ['coinc_crosscheck_P3/P4.json (coverage cross-check of coincident_model; not a discrimination control, not re-derived here)'],
 'verdict': {'refuted': False, 'overstated': True,
   'reason': '3 of the 7 closure mutations described as unsound are semantically valid clauses; the checker rejects them only because they are not schema instances. All other parts reproduced with own inputs and own checkers.'}}
json.dump(res, open(os.path.join(O, 'results.json'), 'w'), indent=1, default=str)
print(json.dumps(res['verdict'], indent=1)); print(res['random_mutation_campaign']); print(res['lex_premise']['runs'])
