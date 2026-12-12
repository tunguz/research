#!/usr/bin/env python3
"""Collect the verifier's outputs into results.json."""
import json, os
from collections import Counter
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__))


def J(f):
    p = os.path.join(HERE, f)
    return json.load(open(p)) if os.path.exists(p) else None


def L(f):
    p = os.path.join(HERE, f)
    return [json.loads(l) for l in open(p)] if os.path.exists(p) else []


def socp_summary(rs):
    s = np.array([r['s'] for r in rs])
    return {'n': len(rs), 'status': dict(Counter(r['status'] for r in rs)), 'min_s': float(s.min()),
            'n_s_below_1e-5': int((s < 1e-5).sum()), 'n_s_below_1e-4': int((s < 1e-4).sum()),
            'n_s_below_1e-3': int((s < 1e-3).sum()),
            'max_abs_primal_minus_dual': float(max(abs(r['obj_primal'] - r['obj_dual']) for r in rs)),
            'min_s_among_AlmostSolved': float(min([r['s'] for r in rs if r['status'] != 'Solved'] or [np.nan]))}


def cover_summary(d):
    if d is None:
        return None
    return {k: d[k] for k in ('status', 'nodes', 'pruned_light', 'n_gaps', 'oracle_sets_confirmed',
                              'oracle_sets_recorded', 'oracle_images', 'margin', 'threshold', 'time_s')}


rnd = L('random_minheavy_seed7.jsonl')
res = {
    'claim_id': 'F1-1',
    'label': 'numerical (independent re-check); combinatorial parts exact integer arithmetic',
    'setup_checks': {
        'configuration': 'standard basis + (1, w^j, z^b w^(2j))/sqrt3, b=0..5, z=exp(i pi/3), w=exp(2 pi i/3); rays = stored steered vectors',
        'generators': '90 lines (all pairwise common perpendiculars, incl. the 21 Alice rays) + 21 planes; identical to track (vector, incidence labels, hit counts)',
        'incidence_numerics': 'zero inner products <= 5e-16, nonzero >= 1/3',
        'group_order_found': 72, 'group_search': 'P diag(1,z2,z3), z in 36th roots of unity, with/without conjugation',
        'orbit_sizes': [72, 36, 72, 36], 'weights_num_over_2088': [93, 124, 29, 38], 'total_weight': '14616/2088 = 7',
        'track_mu_max_abs_diff': 4.1e-15, 'W_A_words': 108, 'W_A_group_invariant': True,
    },
    'socp_recheck_tau1_recorded_sets': socp_summary(L('socp_tau1.jsonl')),
    'socp_recheck_status_run_recorded_sets': socp_summary(L('socp_status.jsonl')),
    'coverage_dfs_weight_gt_1_full_oracle': cover_summary(J('cover_tau1.json')),
    'coverage_dfs_weight_gt_1_oracle_margin_1e-4': cover_summary(J('cover_tau1_margin1e-4.json')),
    'coverage_dfs_weight_gt_1_oracle_margin_1e-3': cover_summary(J('cover_tau1_margin1e-3.json')),
    'coverage_dfs_7over6_status_oracle': cover_summary(J('cover_status_7over6.json')),
    'fully_independent_dynamic_bnb_empty_start': (lambda d: None if d is None else dict(cover_summary(d), dyn=d.get('dyn'), dyn_margin=d.get('dyn_margin'), gaps=d.get('gaps')))(J('cover_dyn_empty.json')),
    'dynamic_bnb_leaf_socp_log': (lambda rs: {'n_leaf_socps': len(rs), 'accepted': sum(r['accepted'] for r in rs),
                                              'min_s': (min(r['s'] for r in rs) if rs else None),
                                              'weight_num_range': ([min(r['weight_num'] for r in rs), max(r['weight_num'] for r in rs)] if rs else None)})(L('cover_dyn_empty.json.dyn.jsonl')),
    'fully_independent_dynamic_bnb_7over6_empty_start': (lambda d: None if d is None else dict(cover_summary(d), dyn=d.get('dyn'), dyn_margin=d.get('dyn_margin')))(J('cover_dyn_empty_7over6.json')),
    'dynamic_bnb_7over6_leaf_socp_log': (lambda rs: {'n_leaf_socps': len(rs), 'accepted': sum(r['accepted'] for r in rs),
                                              'min_s': (min(r['s'] for r in rs) if rs else None)})(L('cover_dyn_empty_7over6.json.dyn.jsonl')),
    'note_dynamic_runs': 'both dynamic runs stopped at their wall-time caps (14 and 12 min): partial, no gap found',
    'gapsets_flagged_by_weakened_oracles_checked_directly': J('gapsets_check.json'),
    'negative_controls': {
        'empty_oracle': cover_summary(J('cover_negctrl_empty.json')),
        'drop_50pct': cover_summary(J('cover_negctrl_drop50pct.json')),
        'drop_2pct': cover_summary(J('cover_negctrl_drop2pct.json')),
    },
    'random_minimal_heavy_sets_oracle_free': {
        'n_distinct': len(rnd), 'status': dict(Counter(r['status'] for r in rnd)),
        'min_s': float(min(r['s'] for r in rnd)) if rnd else None,
        'weight_num_range': [min(r['weight_num'] for r in rnd), max(r['weight_num'] for r in rnd)] if rnd else None},
    'second_solver_crosscheck_smallest_margin': J('crosscheck_tau1_smallest.json'),
    'second_solver_crosscheck_critical_range': J('crosscheck_tau1_critical.json'),
    'not_done': ['exact (rational/algebraic) certificates for the SOCP infeasibility decisions',
                 'independent re-derivation of the 108-word choice of W_A (not needed: any word subset gives W subset W_A)',
                 'the landscape / fixed-G parts of the F1 report (not part of claim F1-1)'],
}
json.dump(res, open(os.path.join(HERE, 'results.json'), 'w'), indent=1, default=str)
print(json.dumps(res, indent=1, default=str)[:6000])
