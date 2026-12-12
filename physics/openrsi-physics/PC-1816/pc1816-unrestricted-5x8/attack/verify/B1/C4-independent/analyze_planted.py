#!/usr/bin/env python3
"""Summarize planted soundness controls with the correct failure criteria.

Failure (would refute soundness):
  coincident mode: any false derived fact or any contradiction (mine or Astra's);
  distinct mode on configurations with all rays distinct across settings:
      any false derived fact or any contradiction;
  fact-set disagreement between the two implementations at the fixpoint.
Expected and NOT a failure: distinct mode on configurations that do have
coincident rays (assumption violated) -- reported as a negative control.
"""
import json
import sys
from collections import Counter

recs = []
for p in sys.argv[1:]:
    recs.extend(json.load(open(p)))
fail = []
rules = {'coincident': Counter(), 'distinct_on_distinct': Counter()}
neg = {'configs_with_coincident_rays': 0, 'distinct_mode_contradiction': 0, 'distinct_mode_false_facts': 0}
nontriv = Counter()
kinds = Counter()
for r in recs:
    kinds[(r['Kkind'], 'real' if r['real'] else 'complex')] += 1
    c = r['coincident']
    d = r['distinct']
    if c['false_facts_mine'] or c['false_facts_astra'] or c['my_contradiction'] or c['astra_contradiction'] \
            or not c['facts_equal']:
        fail.append((r['seed'], 'coincident'))
    rules['coincident'].update(c['rules_used'])
    nontriv['coinc_nontrivial_O'] += c['nontrivial_O']
    nontriv['coinc_P_shift_nonzero'] += c['P_shift_nonzero']
    if r['coincident_rays']:
        neg['configs_with_coincident_rays'] += 1
        neg['distinct_mode_contradiction'] += d['my_contradiction'] and d['astra_contradiction']
        neg['distinct_mode_false_facts'] += bool(d['false_facts_mine'])
    else:
        if d['false_facts_mine'] or d['false_facts_astra'] or d['my_contradiction'] or d['astra_contradiction'] \
                or not d['facts_equal']:
            fail.append((r['seed'], 'distinct'))
        rules['distinct_on_distinct'].update(d['rules_used'])
        nontriv['dist_nontrivial_O'] += d['nontrivial_O']
        nontriv['dist_P_shift_nonzero'] += d['P_shift_nonzero']
out = {
    'configs': len(recs),
    'by_K_kind': {'%s/%s' % k: v for k, v in sorted(kinds.items())},
    'configs_all_rays_distinct': len(recs) - neg['configs_with_coincident_rays'],
    'failures': fail,
    'rule_firings_coincident_mode': dict(rules['coincident']),
    'rule_firings_distinct_mode_on_distinct_configs': dict(rules['distinct_on_distinct']),
    'nontrivial_fact_totals': dict(nontriv),
    'negative_control_distinct_mode_on_coincident_configs': neg,
    'edges_total': sum(r['n_edges'] for r in recs),
    'max_edges': max(r['n_edges'] for r in recs),
}
print(json.dumps(out, indent=1))
json.dump(out, open('planted_summary.json', 'w'), indent=1)
