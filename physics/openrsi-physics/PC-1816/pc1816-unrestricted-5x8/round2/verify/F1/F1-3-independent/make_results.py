#!/usr/bin/env python3
"""Collect the verifier's outputs into results.json."""
import json, os
HERE = os.path.dirname(os.path.abspath(__file__))
L = lambda f: json.load(open(os.path.join(HERE, f)))
g1 = L('step1_group.json'); s2 = L('step2_points.json'); s3 = L('step3_minface.json')
eg = L('exact_g33.json'); em = L('exact_minface.json'); ef = L('exact_face.json')
s4 = L('step4_samples.json')['summary']
res = {
    'claim': 'F1-3 (geometry of W for the seven-basis Fourier configuration)',
    'verdict': 'confirmed; several numerical parts upgraded to exact',
    'symmetry_group': {
        'label': 'exact (enumeration + argument)',
        'order_roots6_12_36': [g1['group_order_roots6'], g1['group_order_roots12'], g1['group_order_roots36']],
        'order_exact_sympy': eg['exact_group_order'],
        'coordinate_permutations': g1['coordinate_permutations_in_group'],
        'only_basis_unbiased_to_all_others': g1['bases_unbiased_to_all_others'],
        'note': 'the standard basis is the only basis unbiased to all six others, so every symmetry fixes it and is monomial; '
                'monomial phases must be 6th roots for Fourier rays to map to Fourier rays',
        'fixed_space_dim_on_Hermitian': g1['fixed_space_dim'], 'fixed_space': 'diag(a,a,b)',
        'word_orbits': g1['n_word_orbits_full_group'], 'spec_matches_archived_config': g1['spec_rays_equal_my_rays_as_sets']},
    'G33_bounds_on_W': {
        'label': 'exact (sympy certificates in Q(sqrt3,i), group averaging)',
        'lower': {'word': eg['Z1_word'], 'Z': '[[-1,-1,0],[-1,0,0],[0,0,1]]', 'in_dual_cone': eg['Z1_in_dual_cone'],
                  'group_average': eg['Z1_group_average'], 'consequence': '(3 G33 - 1)/2 >= 0 on W'},
        'upper': {'word': eg['Z2_word'], 'Z': '[[0,0,-3-sqrt3 i],[0,4,0],[-3+sqrt3 i,0,-3]]', 'in_dual_cone': eg['Z2_in_dual_cone'],
                  '<Z,diag(.3,.3,.4)>': eg['<Z2,d334>'], 'group_average': eg['Z2_group_average'], 'consequence': '2 - 5 G33 >= 0 on W'}},
    'min_face_G33_eq_1/3': {
        'label': 'exact (complementary slackness on w0 and swap(w0))',
        'I3_in_K(w0)_exact': em['I3_decomposition_exact'],
        'w0_generators_force_G12_G23_0_G11_eq_G33': em['w0_generators_have_G12_G23_zero_and_G11_eq_G33'],
        'swap_w0_generators_force_G12_G13_0_G22_eq_G33': em['w0s_generators_have_G12_G13_zero_and_G22_eq_G33'],
        'numerical_lines_through_I3': {k: [v['t_min'], v['t_max']] for k, v in s3['lines_through_I3'].items()},
        'numerical_slack_scaling': {
            'lines_from_diag(g,g,1/3+eps)': {e: {k: v['t_max'] for k, v in r.items()} for e, r in s3['slack_lines'].items()},
            'golden_supports_l4_l5': {k: v['support_t'] for k, v in s3['golden'].items()},
            'note': 'G13/G23 extent = sqrt(2 eps) (sqrt(eps) on the symmetric base line), others linear in eps; '
                    'matches the track value 8.98e-5 = 2 Re G13 at slack 1e-9'}},
    'max_face_G33_eq_2/5': {
        'label': 'in-plane: exact; extents: exact upper bounds, attained numerically; shape: numerical',
        'span_{hZ2}+I_rank': eg['Z2_span_rank_with_I'], 'orthogonal_complement': 'Re G12, Im G12 only',
        'Re_G12_lower_bound_exact': ef['Re_G12_lower_bound'], 'Re_G12_upper_bound_exact': ef['Re_G12_upper_bound'],
        'certificates_in_dual_cone': {k: ef[k]['in_dual_cone'] for k in ('Za', 'Zac', 'Z8', 'Z2')},
        'r_theta_numerical': {k: v['r'] for k, v in s2['face_G33_0.4_rays_from_d334'].items() if k.startswith('G12_angle')},
        'off_plane_ray_exits_from_d334': {k: v['T'] for k, v in s2['face_G33_0.4_rays_from_d334'].items() if k.startswith('off_')}},
    'special_points': {
        'label': 'membership numerical (per-word SDP, max nu <= 2e-11); non-interior exact (<Z2,X> = 0)',
        'per_point': s2['points'], 'segment_rays_from_I3': s2['segment'],
        '<Z2,X>': {'d334': eg['<Z2,d334>'], 'X0': ef['<Z2,X0>'], 'X8': ef['<Z2,X8>'], 'X10': ef['<Z2,X10>']},
        '<Za,X0>': ef['<Za,X0>'], '<Z8,X8>': ef['<Z8,X8>']},
    'track_samples_w_map': {'label': 'numerical re-check of the 250 archived maximisers', **s4},
}
res['track_samples_w_map']['note'] = ('247/250 maximisers have boundary multiplier |T-1| <= 7.5e-8 along the ray from I/3; '
    'records 14 and 21 are I/3 up to 1e-9 (T meaningless); record 13 (diag(3,4,4)/11) got T = 0.363 from one AlmostSolved '
    'ray-exit solve for word (1,1,1,1,1,1,1), whose cone has the whole segment [I/3,G] on its boundary (nu <= 8e-10 along it): '
    'a solver inaccuracy, the point itself has max nu = 8e-10, i.e. it is in W to solver precision')
if os.path.exists(os.path.join(HERE, 'step5_scs.json')):
    res['scs_crosscheck'] = {'label': 'numerical, second solver (SCS via CVXPY, complex PSD formulation)', **L('step5_scs.json')}
res['cluster_maximisers_up_to_symmetry'] = L('step6_cluster.json')
em2 = L('exact_membership.json')
res['exact_membership'] = {'label': 'exact (Q(omega) arithmetic: rounded+corrected decompositions, tight orbits on certificate kernels)',
    **{k: {kk: vv for kk, vv in v.items() if kk != 'records'} for k, v in em2.items()},
    'note': 'I/3, diag(3,3,4)/10 and diag(4,3,4)/11 are exactly in W; with <Z2,d334> = <Z2,X10> = 0 they are exact boundary points; '
            'X0 and X8 (entries in Q(sqrt21), Q(sqrt3)) were not done exactly: membership numerical (Clarabel and SCS), non-interior exact'}
res['overall_labels'] = {
    'group order 72, fixed set = segment': 'exact',
    'segment cap W = [0.3, 1/3]': 'exact (bounds by certificates, endpoints exact members)',
    'G33 in [1/3, 2/5] on W, both attained': 'exact',
    'I/3 unique point with G33 = 1/3 (exposed)': 'exact',
    'face G33 = 2/5 lies in the G12-plane through diag(.3,.3,.4)': 'exact',
    'face extents 0.0791 / 0.0464': 'exact upper bounds; attained numerically (X0, X8 in W to 1e-11, two solvers)',
    'rounded-triangle shape between the extremes': 'numerical (per-word ray exits, D3-symmetric to 1e-12)',
    'boundary points d334, X10': 'exact; X0, X8: exact non-interior + numerical membership',
    'sampled eigenvalues [0.2209, 0.4016], state conditions at samples': 'numerical re-check of the archived samples'}
json.dump(res, open(os.path.join(HERE, 'results.json'), 'w'), indent=1, default=str)
print(json.dumps(res['track_samples_w_map'], indent=1))
