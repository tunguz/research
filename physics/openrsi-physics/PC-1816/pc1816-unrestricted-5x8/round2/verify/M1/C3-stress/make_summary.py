#!/usr/bin/env python3
"""Collect the C3 stress-test outputs into results.json (verifier for track M1, claim C3)."""
import collections
import json
import math
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
M1 = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round2/steered/exact5x8'
sys.path.insert(0, M1)
import m1util as U  # noqa: E402


def load(name):
    p = os.path.join(HERE, name)
    return json.load(open(p)) if os.path.exists(p) else None


st = json.load(open(os.path.join(M1, 'state_5x8_final.json')))
rounds = st['rounds']
per = [len(r['candidates']) for r in rounds]
cres = [a[2] for r in rounds for c in r['candidates'] for a in c['attempts'] if a[0] == 'numerical test of candidate']
act = [p for p in st['provisional'] if p.get('superseded_by_exact') is None]
stats = {
    'rounds': len(rounds), 'candidates': sum(per), 'candidates_rounds_0_27_B8': sum(per[:28]),
    'candidates_rounds_28_55_B5': sum(per[28:]),
    'candidate_status': dict(collections.Counter(c['status'] for r in rounds for c in r['candidates'])),
    'realizable_recorded': len(st['realizable']),
    'candidate_numerical_test_all_false': all(not a[1] for r in rounds for c in r['candidates'] for a in c['attempts']
                                              if a[0] == 'numerical test of candidate'),
    'candidate_res2_min': min(cres), 'candidate_res2_max': max(cres),
    'provisional_total': len(st['provisional']), 'provisional_active': len(act),
    'active_by_settings': dict(sorted(collections.Counter(U.nparts(U.edges_from_json(p['blocked'])) for p in act).items())),
    'active_whole_candidate_blocks': sum(1 for p in act if p['blocked'] == p['candidate']),
    'whole_candidate_blocks_total': sum(1 for p in st['provisional'] if p['blocked'] == p['candidate']),
    'active_core_recheck_res2_decades': dict(sorted(collections.Counter(
        int(math.floor(math.log10(p['numcore_res2']))) for p in act
        if p['blocked'] != p['candidate'] and p.get('numcore_res2')).items())),
    'groups_per_candidate': dict(collections.Counter(len(c['groups']) for r in rounds for c in r['candidates'])),
    'smax_in_m1util': U.SMAX_NUM,
    'admissible_bound_check': {'m': 13, 'ratio_bound': 676, 'ln_ratio_bound': math.log(676),
                               'contained_in_box_|s_i|<7': math.log(676) < 7.0},
}

summary = {'claim': 'C3 (track M1, numerical)', 'verifier_folder': HERE, 'loop_state_reproduction': stats}
for name in ['lazy_cond_B8.json', 'lazy_cond_B5.json']:
    d = load(name)
    if d:
        summary[name] = {k: d[k] for k in ('mode', 'P', 'B', 'result', 'iterations', 'images_added', 'base_clauses',
                                          'lazy_cores', 'all_cores', 'seconds')}
        summary[name]['final_model_edges'] = len(d['final']['full_edges']) if d.get('final') else None
        summary[name]['final_groups'] = len(d['final']['groups']) if d.get('final') else None
        summary[name]['brute_force_embedded_cores'] = d['final']['brute_force_embedded_cores'] if d.get('final') else None
for name in ['num_stress_final_model.json', 'num_stress_whole_candidates.json', 'num_stress_sample_candidates.json',
             'num_stress_lowres_cores.json', 'smax_scan.json', 'num_stress_final_model_B5.json']:
    d = load(name)
    if d:
        summary[name] = {k: {kk: v[kk] for kk in ('edges', 'starts', 'nfev_extra', 'smax', 'best_res2_after_1000',
                                                  'best_res2_after_extra', 'realizable_TOL_1e-20')}
                         | {'best_s': v.get('best_analysis', {}).get('s'),
                            'best_ratio': v.get('best_analysis', {}).get('g_ratio'),
                            'max_cross_overlap': v.get('best_analysis', {}).get('max_cross_overlap')}
                         for k, v in d.items()}
d = load('admissible_check.json')
if d:
    summary['admissible_check.json'] = {k: ({kk: v[kk] for kk in ('best_res2', 'best_ratio', 'realizable_TOL_1e-20',
                                                                 'loop_recheck_res2_smax7')} if isinstance(v, dict) else v)
                                        for k, v in d.items()}
for name in ['positive_control.json', 'unit_brute.log']:
    p = os.path.join(HERE, name)
    if os.path.exists(p):
        summary[name] = json.load(open(p)) if name.endswith('.json') else open(p).read().strip()
d = load('continue_loop_B8.json')
if d:
    summary['continue_loop_B8.json'] = {k: d.get(k) for k in ('B', 'result', 'fresh_candidates', 'sat_calls', 'seconds',
                                                             'min_best_res2')}
    summary['continue_loop_B8.json']['realizable'] = len(d.get('realizable', []))
for K in (18,):
    d = load(f'probe_prov{K}.json')
    if d:
        summary[f'probe_prov{K}.json'] = [{'mode': r['mode'], 'seed': r['seed'], 'traj_first_last': [r['traj'][0], r['traj'][-1]],
                                           'ratio': r['ratio'], 'max_cross_overlap': r['max_cross_overlap']}
                                          for r in d['runs']]
json.dump(summary, open(os.path.join(HERE, 'results.json'), 'w'), indent=1)
print('written', os.path.join(HERE, 'results.json'))
