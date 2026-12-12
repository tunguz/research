#!/usr/bin/env python3
"""Collect the verification outputs into results.json."""
import json
import os

HERE = os.path.dirname(os.path.abspath(__file__))


def load(fn):
    p = os.path.join(HERE, fn)
    return json.load(open(p)) if os.path.exists(p) else None


ic = load('indep_check_results.json')
summary = {}
for tag, r in (ic or {}).items():
    summary[tag] = {k: v for k, v in r.items() if k != 'pairs'}
    summary[tag]['failed_pairs'] = [p for p in r['pairs'] if not p['ok']]
res = {
    'claim_id': 'Z2',
    'claim': ('classes 152 (eis21_23:Z6c_13_o6, 2 configs) >= 9, 157 (eis21_23:Z6c_25_o6, 2 configs) >= 8, '
              '98 (eis19_16:Z6c_15_o6, 1 config) >= 8 Bob settings at every state'),
    'exact_independent_check': {
        'label': 'exact (independent standalone re-check, own Q(omega) arithmetic, different PSD/PD tests)',
        'script': os.path.join(HERE, 'indep_check.py'),
        'per_class': summary,
    },
    'negative_controls': load('negative_controls.json'),
    'certificate_margins_numerical': load('margins.json'),
    'bookkeeping_fingerprint_numerical': load('fingerprint_results.json'),
    'e57_overlap_check_numerical': load('e57_overlap_check.json'),
    'numerical_primal_consistency': load('numerical_consistency.json'),
    'class_member_maps_exact': load('members_exact.json'),
    'notes': ['c152 lmin point of the track pointsG file is I/3 itself, so the c152 numerical run is duplicated',
              'track scripts were not executed; only their JSON inputs were read',
              'negative-control perturbations drop_last_word / wrong_word / bump_pair_entry can legitimately keep a valid certificate (slack); neg_pair, cert reuse for another pair and len(H) != len(words) are always rejected'],
}
ok = all(s.get('all_pairs_ok') and s.get('claimed_bound_matches') and s.get('exact_equals_stored_config')
         for s in summary.values()) and len(summary) == 3
res['verdict'] = {
    'all_three_bounds_exactly_reverified': ok,
    'refuted': False if ok else None,
}
json.dump(res, open(os.path.join(HERE, 'results.json'), 'w'), indent=1, default=str)
print(json.dumps(res['verdict']))
