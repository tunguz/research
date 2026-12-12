#!/usr/bin/env python3
"""Collect the C6 stress-test results into results/summary_c6.json (data only)."""
import collections
import json
import math
import os
from fractions import Fraction

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, '..', '..', '..', '..'))
res = os.path.join(HERE, 'results')
mine = [json.loads(l) for l in open(os.path.join(res, 'c6_reps.jsonl'))]
track = {tuple(json.loads(l)['idx']): json.loads(l) for l in
         open(os.path.join(ROOT, 'attack', 'povm', 'survivors', 'results', 'e57_six.jsonl'))}
lb = {}
for r in mine:
    c = Fraction(r['cert_num'], r['cert_den'])
    k = math.ceil(c)
    if r.get('sat_le9') is False:
        k = max(k, 10)
    if r.get('sat_le10') is False:
        k = max(k, 11)
    lb[tuple(r['idx'])] = k
nine = [r['idx'] for r in mine if r.get('sat_le9_explicit')]
others = [r for r in mine if not r.get('sat_le9_explicit')]
sat = [json.loads(l) for l in open(os.path.join(res, 'sat_surv.jsonl'))] if os.path.exists(os.path.join(res, 'sat_surv.jsonl')) else []
repro = {tuple(json.loads(l)['idx']): json.loads(l) for l in open(os.path.join(HERE, 'repro', 'e57_six_repro.jsonl'))}
rdiff = sum(1 for k in repro for f in ['min_cons', 'min_real', 'surv6_cons'] if repro[k].get(f) != track[k].get(f))
out = {
    'orbits': json.load(open(os.path.join(HERE, 'orbits_check.json'))),
    'reps_evaluated': len(mine),
    'maximal_mask_sets_equal_track': sum(1 for r in mine if r['masks_equal_track'] is True),
    'max_abs_lp_difference_vs_track': max(abs(r['lp'] - track[tuple(r['idx'])]['lp_cons']) for r in mine),
    'exact_lower_bound_hist (ceil rational LP dual, raised by SAT where checked)': sorted(collections.Counter(lb.values()).items()),
    'reps_with_explicit_exact_9_cover': nine,
    'others_count': len(others),
    'others_min_exact_lower_bound': min(lb[tuple(r['idx'])] for r in others),
    'others_min_rational_lp_bound_excluding_123456': min(r['cert_float'] for r in others if r['idx'] != [1, 2, 3, 4, 5, 6]),
    'rep_123456': {'lp': [r for r in mine if r['idx'] == [1, 2, 3, 4, 5, 6]][0]['lp'],
                   'cadical_seqcounter_le10': [r for r in mine if r['idx'] == [1, 2, 3, 4, 5, 6]][0]['sat_le10'],
                   'second_solvers': json.load(open(os.path.join(res, 'xcheck_123456.json')))},
    'maxcov6_milp_status_counts (0 = optimal, gap 0)': dict(collections.Counter(r['maxcov6_status'] for r in mine)),
    'surv6_min': min(r['surv6'] for r in mine),
    'surv6_reps_attaining_min': [r['idx'] for r in mine if r['surv6'] == min(x['surv6'] for x in mine)],
    'surv6_identical_to_track': sum(1 for r in mine if r['surv6'] == track[tuple(r['idx'])]['surv6_cons']),
    'sat_survivor_crosscheck': {'reps_checked': len(sat),
                                'all_le9_unsat': all(s['sat_leave_le9'] is False for s in sat),
                                'exact_value_checks (s*<=12)': [(s['idx'], s['milp_surv6'], s.get('sat_leave_le_s-1'), s.get('sat_leave_le_s')) for s in sat if 'sat_leave_le_s' in s]},
    'track_script_reproduction': {'reps': len(repro), 'field_differences(min_cons,min_real,surv6)': rdiff},
    'explicit9': {k: {kk: vv for kk, vv in v.items() if not kk.startswith('bob_vectors')}
                  for k, v in json.load(open(os.path.join(res, 'explicit9.json'))).items()},
    'probe_domination': json.load(open(os.path.join(res, 'probe_domination.json'))),
}
json.dump(out, open(os.path.join(res, 'summary_c6.json'), 'w'), indent=1)
print(json.dumps({k: v for k, v in out.items() if k not in ('explicit9', 'probe_domination', 'orbits')}, indent=1)[:4000])
