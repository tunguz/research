import json, os
H = os.path.dirname(os.path.abspath(__file__))
def J(p):
    try: return json.load(open(os.path.join(H, p)))
    except Exception as e: return {'missing': repr(e)}
def last_json_line(p):
    try:
        ls = [l for l in open(os.path.join(H, p)) if l.strip().startswith('{')]
        return json.loads(ls[-1]) if ls else None
    except Exception as e: return {'missing': repr(e)}
s1 = J('step1_pairs.json'); s3 = J('step3_columns_exactI.json'); s10 = J('step10_exact_W.json'); s11 = J('step11_exact_clique.json')
s13 = J('step13_exact_lb.json')
res = {
 'claim': 'N3', 'config': 'E57 [10,11,12,14,16,19] (bases D F, D = diag(1, z^p, z^q), z = exp(2 pi i/6), (p,q) in {(0,0),(0,1),(0,2),(0,4),(1,0),(1,3)})',
 'verdict': {'refuted': False, 'overstated': False},
 'W_equals_I3': {'label': 'exact', 'checker': 'verify_exact_n3.py (stdlib only)', 'checker_output': last_json_line('verify_exact_n3.log'),
                 'mutation_test': last_json_line('verify_exact_n3_mutate.log'),
                 'details': {'words_excludable_at_I_by_special_lines_only': 729 - s3.get('words_lp_infeasible_lines_only', -1),
                             'words_needing_generic_plane_vectors': 18, 'faces_rank': s10.get('rank_H'),
                             'note': 'the 18 plane-requiring words alone force W = {I/3}'}},
 'W_support_numerical_crosscheck': {'gen18_clarabel_max_abs': J('step4_wsupport_gen18_CLARABEL.json').get('max_abs_support'),
                                    'gen18_scs_max_abs': J('step4_wsupport_gen18_SCS.json').get('max_abs_support')},
 'cover_at_I': {
    'exact_lower_bound': s13.get('exact_lb'), 'exact_lower_bound_float': s13.get('exact_lb_float'),
    'exact_lower_bound_checker': 'verify_exact_lb.py (stdlib only)', 'checker_output': last_json_line('verify_exact_lb.log'),
    'checker_mutation_test_corrupted_certs': last_json_line('verify_exact_lb_mutate.log') or 'not finished within the wall-time cap (process stopped)',
    'checker_mutation_test_inflated_weights': last_json_line('verify_exact_lb_mutate_mu.log'),
    'n_exact_separating_certificates': s13.get('n_certs'),
    'upper_bound_numerical': {'n_columns': s3.get('n_cols'), 'max_column_distance_from_cone': s3.get('col_max_dist'), 'master_lp_simplex': s3.get('master_lp_simplex')},
    'upper_bound_partial_exact': {'columns_exactly_feasible_special_lines': J('step15_exact_upper.json').get('feasible_by_special_lines'),
                                  'columns_exactly_feasible_rank_one_planes': J('step15_exact_upper.json').get('feasible_by_step8_decomposition'),
                                  'columns_numerical_only': len(J('step15_exact_upper.json').get('not_certified', [])),
                                  'note': '72 two-word columns have rank-two plane terms; not rationalised (numerically feasible, residual <= 2.6e-10)',
                                  'exact_primal_sum': J('step15_exact_upper.json').get('primal_sum'),
                                  'exact_primal_covers_all_words': J('step15_exact_upper.json').get('primal_covers_all_words')},
    'relaxed_pricing_numerical': {'eps1e-6': J('step2_relaxed_eps1e-06.json'), 'eps0.01': J('step2_relaxed_eps0.01.json'),
                                  'random_orders': J('step12_random_order.json').get('runs')},
    'pairs_among_support': {'n_heavy_pairs': s1.get('n_heavy_pairs'), 'min_distance_heavy_pairs': (s1.get('heavy_pairs_min_dist') or [[None]*4])[0][3]},
    'clique_exact': {'label': 'exact', 'clique_size': s11.get('clique_size'), 'all_pairs_certified': s11.get('all_certified'), 'min_margin': s11.get('min_delta')}},
 'reproduction_of_track_run': last_json_line('repro/logs/unresolved_cg2.log') if False else [json.loads(l) for l in open(os.path.join(H, 'repro/logs/unresolved_cg2.log')) if l.startswith('{')][-1:],
 'positive_controls': {'cabello_at_I': J('step5_control_cabello.json').get('result'),
                       'fourier7_at_I': {'final': J('step5_control_fourier7.json').get('result'), 'last_iter': J('step5_control_fourier7.json').get('hist', [None])[-1], 'note': 'partial: master LP reached 7.0, final pricing round found nothing heavier than 1 but did not complete within 900 s'}},
 'generators_exact_vs_float': {'n_lines': s1.get('n_lines'), 'masks_equal': s1.get('float_masks_equal_as_sets'), 'word_order_match': s1.get('words_order_match')},
}
json.dump(res, open(os.path.join(H, 'results.json'), 'w'), indent=1, default=str)
print(json.dumps({k: res[k] for k in ('W_equals_I3',)}, default=str)[:1500])
print(json.dumps(res['cover_at_I']['checker_output']), json.dumps(res['positive_controls'], default=str)[:600])
