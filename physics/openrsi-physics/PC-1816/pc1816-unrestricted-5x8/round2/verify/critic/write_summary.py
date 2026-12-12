#!/usr/bin/env python3
"""Write results.json: critic verdict summary + spot-check results (from results_spotchecks.json)."""
import json, os
HERE = os.path.dirname(os.path.abspath(__file__))
spot = json.load(open(os.path.join(HERE, 'results_spotchecks.json')))
issues = json.load(open(os.path.join(HERE, 'issues.json')))
out = {
  'critic': 'round-two completeness critic',
  'labels': 'numerical = floating point; file check = read existing outputs; no exact claims are made here',
  'overall': issues['overall'],
  'issues': issues['issues'],
  'next_steps': issues['next_steps'],
  'spot_checks': spot['spot_checks'],
  'files': ['prov68_condi.py', 'prov68_condi.log', 'prov68_condi.json', 'm1_nearmiss_condition_i.json',
            'results_spotchecks.json', 'issues.json', 'make_results.py', 'write_summary.py'],
  'resources': 'one process at a time; no files modified outside this folder; no gated material read',
}
json.dump(out, open(os.path.join(HERE, 'results.json'), 'w'), indent=1)
print('results.json written with', len(out['issues']), 'issues')
