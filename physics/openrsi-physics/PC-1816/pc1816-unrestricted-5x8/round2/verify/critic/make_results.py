#!/usr/bin/env python3
"""Assemble the completeness critic's machine-readable summary (results.json)."""
import json, os
HERE = os.path.dirname(os.path.abspath(__file__))
p68 = {}
try:
    d = json.load(open(os.path.join(HERE, 'prov68_condi.json')))
    p68 = {'witness_control': d.get('witness_control'),
           'box_mode(ratio<=676, no condition (i))': {k: d['box'][k] for k in ('starts', 'n_realizable(maxres<1e-9)', 'best')},
           'admissible_mode((i) + T5 k=5)': {k: d['adm'][k] for k in ('starts', 'n_realizable(maxres<1e-9)', 'best', 'maxres_quantiles')},
           'seconds': d.get('seconds')}
except Exception as e:
    p68 = {'status': 'not available: %r' % (e,)}
nm = json.load(open(os.path.join(HERE, 'm1_nearmiss_condition_i.json')))
def stat(stage):
    rs = [r for r in nm if r['stage'] == stage]
    return {'n': len(rs), 'violate_condition_i': sum(r['cond_i_margin'] < 0 for r in rs),
            's3_over_s1_le_2_over_19': sum(r['s3_over_s1'] <= 2 / 19 for r in rs),
            'satisfy_i_and_T5': sum((r['cond_i_margin'] > 0 and r['s3_over_s1'] > 2 / 19) for r in rs),
            'max_s3_over_s1': max(r['s3_over_s1'] for r in rs)}
out = {
  'role': 'round-two completeness critic (quick checks only; 1 process; <= 40 min)',
  'spot_checks': {
    'M1_prov68_condition_i': {
      'label': 'numerical',
      'question': 'Is provisional block 68 (12 edges, 5 settings), which the M1-C3 skeptic found realizable in the box g_max/g_min <= 676, realizable when G satisfies condition (i) s1 < s2+s3 and K-T5 (k=5)?',
      'script': 'prov68_condi.py', 'log': 'prov68_condi.log', 'data': 'prov68_condi.json',
      'result': p68},
    'M1_nearmiss_vs_state_conditions': {
      'label': 'numerical (re-reading the M1-C3 skeptic near-miss files)',
      'source': 'round2/verify/M1/C3-independent/nearmiss_prov*_r1096.json',
      'first_stage': stat('first_stage'), 'last_stage': stat('last_stage'), 'polish': stat('polish'),
      'data': 'm1_nearmiss_condition_i.json'},
    'N_vs_E2_ambiguous_orbits': {
      'label': 'file check',
      'finding': 'anystate/results/classify_e57_seven.jsonl marks [0,1,4,10,11,12,14] and [1,2,10,11,13,17,20] as W larger (max_abs_support 3.83e-5 and 3.43e-5), whereas the E2-C4 skeptic bounds their supports by 3.3e-7 and 5.1e-7 with dual certificates.'},
    'F1_clique_at_I3': {
      'label': 'file check',
      'finding': 'fourier/landscape/point_clique.json: I3 clique [4,24,36,396,737,1081,1379], lower_bound 7, clique_search_complete true (numerical); Z5 reports only 5 exact pairwise-incompatible words for the same class at I/3; F2-1 (exact ball radius 1/5 around I/3) already gives >= 7 exactly at I/3.'},
    'F1_uniform_bound_margins': {
      'label': 'file check',
      'finding': 'verify/F1/F1-1-stress: all 5098 recorded pruning decisions carry float-verified dual separating certificates (worst repaired s = -9.08e-5); verify/F1/F1-1-independent: min SOCP distance 9.84e-6 (4 sets below 1e-5), coverage DFS at oracle margin 1e-3 leaves 20 gaps. Exactification is feasible but needs high-precision rounding.'},
  },
}
json.dump(out, open(os.path.join(HERE, 'results_spotchecks.json'), 'w'), indent=1)
print(json.dumps(out['spot_checks']['M1_nearmiss_vs_state_conditions'], indent=1))
print(json.dumps(out['spot_checks']['M1_prov68_condition_i']['result'], indent=1)[:2000])
