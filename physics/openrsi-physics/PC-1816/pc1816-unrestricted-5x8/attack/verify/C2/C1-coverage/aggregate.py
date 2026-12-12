#!/usr/bin/env python3
"""Collect the C1 verification results into results_C1.json (machine-readable)."""
import json
import os

HERE = os.path.dirname(os.path.abspath(__file__))
SURV = os.path.abspath(os.path.join(HERE, '..', '..', '..', 'povm', 'survivors'))


def jl(p):
    p = os.path.join(HERE, p)
    return [json.loads(l) for l in open(p)] if os.path.exists(p) else []


orb = json.load(open(os.path.join(HERE, 'check_orbits_and_dead.json')))
cg = {tuple(r['idx']): r for r in map(json.loads, open(os.path.join(SURV, 'results', 'cg_e57_six.jsonl')))}
rob = [r for r in jl('robust_laneA.jsonl') + jl('robust_laneB.jsonl') if not r.get('err')]
controls = [r for r in rob if r['kind'] in ('real_analogue', 'cabello')]
e57 = [r for r in rob if r['kind'] == 'e57']
cmp_ = []
for r in e57:
    rec = cg[tuple(r['idx'])]
    cmp_.append({'idx': r['idx'], 'recorded_lb': rec['lb'], 'recheck_lb': r['lb'], 'recheck_status': r['status'],
                 'rescues': r['rescues'], 'solver_fails': r['solver_fails'], 'sdps': r['sdps'], 'time': r['time']})
proj = jl('proj_vs_povm.jsonl')
out = {
    'orbit_check': {k: orb[k] for k in ('rays', 'bases', 'ray_maps', 'basis_perms', 'subsets', 'orbits_union_find',
                                        'listed_reps', 'reps_distinct_orbits', 'every_orbit_has_a_rep', 'partition')},
    'dead_orbits_exact_recheck': {'valid': orb['dead_certified_exactly'], 'of': len(orb['dead_certificates'])},
    'positive_controls': [{k: r[k] for k in ('kind', 'lb', 'status', 'iters', 'sdps', 'rescues')} for r in controls],
    'robust_recheck_e57': {'n': len(cmp_), 'all_above_7': all(c['recheck_lb'] > 7 + 1e-6 for c in cmp_),
                           'min_recheck_lb': min((c['recheck_lb'] for c in cmp_), default=None),
                           'total_rescues': sum(c['rescues'] for c in cmp_),
                           'total_solver_fails': sum(c['solver_fails'] for c in cmp_),
                           'max_abs_diff_vs_recorded_when_both_stop_early': None,
                           'records': cmp_},
    'projective_vs_povm_consistency': {'n': len(proj), 'inconsistent': sum(r['INCONSISTENT'] for r in proj),
                                       'finite_lp_real': sum(1 for r in proj if r['lp_real_projective'] != float('inf')),
                                       'realizable_free_bases_tested': sum(r['realizable_free_masks_tested'] for r in proj),
                                       'oracle_false_negatives_on_them': sum(r['oracle_says_infeasible_on_realizable_free_basis'] for r in proj)},
}
json.dump(out, open(os.path.join(HERE, 'results_C1.json'), 'w'), indent=1)
print(json.dumps({k: v for k, v in out.items() if k != 'robust_recheck_e57'}, indent=1))
print(json.dumps({k: v for k, v in out['robust_recheck_e57'].items() if k != 'records'}, indent=1))
for c in cmp_:
    print(c['idx'], round(c['recorded_lb'], 4), round(c['recheck_lb'], 4), c['recheck_status'], c['rescues'], c['sdps'])
