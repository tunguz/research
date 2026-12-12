#!/usr/bin/env python3
"""Tally results/run_all.json into the counts stated in claim C2; writes results/tally.json."""
import collections
import json
import os

HERE = os.path.dirname(os.path.abspath(__file__))
R = json.load(open(os.path.join(HERE, 'results/run_all.json')))['results']
newex = [r for r in R if r['label'].startswith('new') and r['label'].endswith('_exact')]
newnu = [r for r in R if r['label'].startswith('new') and r['label'].endswith('_numerical')]
pre = [r for r in R if r['label'].startswith('pre')]


def cnt(rows, key):
    return sum(bool(r.get(key)) for r in rows)


out = {
    'new_exact_labelled': len(newex),
    'new_numerical_labelled': len(newnu),
    'new_exact': {k: cnt(newex, k) for k in ('L4_dist', 'L6_dist', 'L4_coinc', 'L6_coinc')},
    'new_exact_proofs_checked_L4_dist': cnt(newex, 'L4_dist_proof_ok'),
    'new_exact_proofs_checked_L6_coinc': cnt(newex, 'L6_coinc_proof_ok'),
    'new_exact_by_settings': dict(sorted(collections.Counter(r['settings_used'] for r in newex).items())),
    'new_exact_stored_rule': dict(collections.Counter(r.get('stored_cert_rule') for r in newex)),
    'new_exact_stored_cert_facts_derived_by_own_closure': cnt(newex, 'stored_cert_facts_derived'),
    'new_exact_proof_maxexp_L4': dict(sorted(collections.Counter(r.get('L4_dist_proof_maxexp') for r in newex).items())),
    'new_exact_proof_steps_L4': {'min': min(r['L4_dist_proof_steps'] for r in newex),
                                 'max': max(r['L4_dist_proof_steps'] for r in newex)},
    'new_exact_L4_proof_uses_distinct': cnt(newex, 'L4_dist_proof_uses_distinct'),
    'new_numerical': {k: cnt(newnu, k) for k in ('L6_dist', 'L8_dist', 'L6_coinc')},
    'preloaded_total': len(pre),
    'preloaded': {k: cnt(pre, k) for k in ('L4_dist', 'L6_dist', 'L8_dist', 'L12_dist', 'L4_coinc', 'L6_coinc')},
    'preloaded_proofs_checked': {k: cnt(pre, k) for k in ('L6_dist_proof_ok', 'L6_coinc_proof_ok')},
    'preloaded_by_source_L6_dist': dict(collections.Counter(r['label'].split('_')[1][:3] + ':' + str(r['L6_dist'])
                                                            for r in pre)),
}
# disagreements between levels
out['new_exact_not_L4'] = [r['label'] for r in newex if not r['L4_dist']]
out['new_exact_coinc_L4_vs_L6_differ'] = [r['label'] for r in newex if r['L4_coinc'] != r['L6_coinc']]
out['preloaded_level_dependent'] = [r['label'] for r in pre
                                    if len({r['L4_dist'], r['L6_dist'], r['L8_dist'], r['L12_dist']}) > 1]
out['new_numerical_certified_any'] = [r['label'] for r in newnu if r['L6_dist'] or r['L8_dist'] or r['L6_coinc']]
print(json.dumps(out, indent=1))
json.dump(out, open(os.path.join(HERE, 'results/tally.json'), 'w'), indent=1)
