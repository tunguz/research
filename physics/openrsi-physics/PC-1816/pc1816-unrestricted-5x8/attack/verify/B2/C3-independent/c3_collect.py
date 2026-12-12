#!/usr/bin/env python3
"""Collect the machine-readable outcome of the C3 verification from the logs/JSON in this folder."""
import json, os
H = os.path.dirname(os.path.abspath(__file__))
def j(fn): return json.load(open(os.path.join(H, fn)))
def lastjson(fn):
    t = open(os.path.join(H, fn)).read().strip().splitlines()
    for line in reversed(t):
        line = line.strip()
        if line.startswith('{') and line.endswith('}'):
            try: return json.loads(line)
            except Exception: pass
def firstjson(fn):
    t = open(os.path.join(H, fn)).read(); return json.loads(t[:t.index('\n}') + 2])
out = {
 'claim': 'C3', 'track': 'B2',
 'reproduced_B1_checker': lastjson('repro_B1_checker.log'),
 'reproduced_B2_checker': lastjson('repro_B2_checker.log'),
 'reproduced_track_600_mutations': firstjson('repro_track_mutations.log'),
 'own_checker_c3_check': j('c3_check_results.json')['summary'],
 'own_closure_certificate_free': j('c3_closure_results.json')['summary'],
 'own_closure_min_L': {r['core']: r.get('min_L') for r in j('c3_closure_results.json')['results']},
 'numeric_soundness_closure': j('c3_numeric_soundness.json')['stats'],
 'numeric_soundness_derive_L2': firstjson('c3_derive_soundness_L2.log'),
 'numeric_soundness_derive_L3': firstjson('c3_derive_soundness_L3.log'),
 'positive_controls_unsound_variants': firstjson('c3_positive_control.log'),
 'mutation_campaign': j('c3_mutations.json')['summary'],
 'reject_reasons': firstjson('c3_reject_reasons.log'),
}
json.dump(out, open(os.path.join(H, 'c3_results.json'), 'w'), indent=1)
print(json.dumps({k: (v if k not in ('mutation_campaign', 'numeric_soundness_closure', 'own_closure_min_L') else '...') for k, v in out.items()}, indent=1)[:3500])
