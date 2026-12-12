import json
J = lambda f: json.load(open(f))
pm = J('pairs_mine.json'); cm = J('clique_mine.json'); cu = J('clique_mine_unseeded.json'); c126 = J('check126.json')
up = J('umax_par.json'); cu2 = J('certcheck_umax.json'); cp_ = J('certcheck_pairs.json'); ch = J('certcheck_heavy.json')
ub = J('ub_full.json'); ubv = J('ub_verify.json'); mc = J('misc_checks.json'); pu = J('primal_used.json')
n0 = J('pairs_nosym_0.json'); n1 = J('pairs_nosym_1.json')
res = {
 'verifier': 'E1-numerics-independent', 'claim_id': 'E1-numerics', 'verdict': 'confirmed (not refuted, not overstated); upper end of the bracket can be sharpened',
 'method': 'own code only (e1lib.py): rays from the stated sixth-root exponents (cross-checked against search/library_sweep), own generator construction, own dual-cone oracle (HiGHS LP for line-only supports; SCS SOCP, second pass Clarabel SOCP with explicit verification of every separating certificate), own symmetry group (monomial sixth-root maps and conjugation), own enumeration algorithms',
 'checks': {
  'structure': {'label': 'numerical', 'lines': 108, 'line_incidences': {'2': 99, '4': 9}, 'planes': 18, 'symmetry_word_perms': 36, 'word_orbits': '28 (1x9, 14x18, 13x36)', 'orbit_reps_match_track': True},
  'pair_graph': {'label': 'numerical', 'pair_orbits': pm['pair_orbits'], 'incompatible_pairs': pm['incompatible'], 'compatible_pairs': pm['compatible'],
                 'edge_differences_vs_track_pairs_graph': pm['diff_vs_track'], 'second_pass_clarabel_verified_certs': cp_,
                 'no_symmetry_full_pass': {'pairs': n0['pairs'] + n1['pairs'], 'incompatible': n0['incompatible'] + n1['incompatible'],
                                            'mismatches': n0['mismatches_vs_symmetric_graph'] + n1['mismatches_vs_symmetric_graph']}},
  'max_clique': {'label': 'numerical (exact B&B on the numerically computed graph)', 'size': cm['max_clique_size'], 'complete': cm['complete'], 'nodes_seeded': cm['nodes'],
                 'unseeded': {'size': cu['max_clique_size'], 'complete': cu['complete'], 'nodes': cu['nodes']}, 'track_clique_valid': cm['track_clique_valid_in_my_graph']},
  'subproblem_126': {'label': 'numerical', 'words': c126['n_words'], 'weights_4_20_24_4_1_total': c126['total_weight'], 'incompatible_pairs_in_W0': c126['incompatible_pairs_in_W0'],
                     'first_exceed_heavy_cliques': c126['heavy_first_exceed'], 'inclusion_minimal_heavy': c126['heavy_minimal'], 'minimal_sizes': c126['heavy_minimal_sizes'],
                     'heavy_feasible': c126['heavy_feasible'], 'heavy_max_sdp_value': c126['heavy_max_sdp_value'], 'clarabel_verified': ch,
                     'primal_columns_verified': c126['primal_columns'] - c126['primal_columns_not_excludable'], 'primal_lp': c126['primal_lp'],
                     'max_unit_overlap_W0': mc['max_overlap_W0_unit'], 'cert_P435_weights_match_orbits': pu['cert_P435_weights_match'],
                     'conclusion': 'fractional cover of the 126 words = 43.5 (primal 43.5 from verified columns; dual weights 1/6,5/6,1,1/6,1/24 feasible: every excludable set has weight <= 24/24)'},
  'uniform_max': {'label': 'numerical (complete enumeration, verified float certificates)', 'closed_sets_support_ge_144': up['totals']['closed'],
                  'maximal_closed_sets_support_ge_145': up['totals']['maximal145'], 'feasible_among_them_SCS_HiGHS': up['totals']['maximal145_feasible'],
                  'max_oracle_value': up['max_value_over_maximal145'], 'clarabel_verified_pass': cu2,
                  'positive_control': 'serial run (logs/umax_serial_partial.log) found 3 feasible maximal support-144 sets in its first 750k closed sets',
                  'four_ray_tight_frames': '3, all on bases at positions 1,3,4,5 (E57 bases 11,14,16,19), weights 3/4 each, excluded set 144 words, feasible',
                  'uniform_bound': 729 / 144},
  'full_fractional_cover_upper_bound': {'label': 'numerical', 'restricted_lp_value': ubv['lp_value'], 'columns': ubv['n_cols'], 'columns_used': len(ubv['x']),
                  'rounded_weights_sum': ubv['rounded_sum'], 'rounded_min_coverage': ubv['rounded_min_coverage'],
                  'primal_decompositions_used_columns': {'max_residual': pu['max_residual'], 'most_negative_weight_or_eigenvalue': pu['most_negative']},
                  'note': 'columns = closures T_of(gens_of(T)) of the 297 cg_sub columns, each re-verified excludable at G=I by my oracle (SCS and Clarabel); they cover all 729 words with total weight 87/2, so the full fractional cover at G=I is 43.5 numerically, sharper than the stated bracket [43.5, 49.5]',
                  'round_one_49_5_source': 'attack/povm/survivors/logs/cgclosed.log iter 1 (LP 49.5000); C2 summary JSON/report list 56.0 (iter 0)'}},
 'files': ['e1lib.py', 'smoke.py', 'pairs_mine.py', 'pairs_nosym.py', 'clique_mine.py', 'clique_mine_unseeded.py', 'check126.py', 'umax.py', 'umax_par.py', 'certcheck.py',
           'ub_full.py', 'ub_verify.py', 'primal_used.py', 'misc_checks.py', 'logs/'],
 'caps_and_limits': 'all runs complete; no time-outs except the serial umax.py, which was stopped deliberately at 750k closed sets and replaced by the complete parallel run umax_par.py; floating point throughout (no exact arithmetic in this verification)'}
json.dump(res, open('results.json', 'w'), indent=1)
print(json.dumps(res['checks']['uniform_max'], indent=1)[:800])
