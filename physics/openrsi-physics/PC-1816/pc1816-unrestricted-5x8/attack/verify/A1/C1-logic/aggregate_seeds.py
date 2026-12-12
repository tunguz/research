#!/usr/bin/env python3
"""Aggregate results/exact_e2e_seed*.json into results/exact_e2e_aggregate.json."""
import glob, json, os
HERE = os.path.dirname(os.path.abspath(__file__))
files = sorted(glob.glob(os.path.join(HERE, 'results', 'exact_e2e_seed*.json')))
agg = dict(files=len(files), instances=0, construction_instances=0, construction_failures=0,
           all_pairs_failures=0, brute_force_no_classical_where_theorem_applies=0,
           frames_strict=0, frames_tied=0, by_family={}, control_phi3_good_words=set())
for f in files:
    d = json.load(open(f))
    agg['frames_strict'] += d['summary']['stats']['frames_strict']
    agg['frames_tied'] += d['summary']['stats']['frames_tied']
    for r in d['instances']:
        agg['instances'] += 1
        fam = agg['by_family'].setdefault(r['family'], dict(n=0, naive_failures=0, construction_failures=0))
        fam['n'] += 1
        if 'construction_cross_nonorthogonal' in r:
            agg['construction_instances'] += 1
            ok = r['construction_cross_nonorthogonal'] and r['construction_strategy_perfect']
            agg['construction_failures'] += (not ok)
            fam['construction_failures'] += (not ok)
            agg['all_pairs_failures'] += (not r['construction_all_pairs_nonorthogonal'])
            fam['naive_failures'] += (not r['naive_rule_ok'])
            agg['brute_force_no_classical_where_theorem_applies'] += (r['good_alice_words'] == 0)
        if r['family'] == 'F5_real_analogue' and r['s'] == ['1', '1', '1']:
            agg['control_phi3_good_words'].add(r['good_alice_words'])
agg['control_phi3_good_words'] = sorted(agg['control_phi3_good_words'])
print(json.dumps(agg, indent=1))
json.dump(agg, open(os.path.join(HERE, 'results', 'exact_e2e_aggregate.json'), 'w'), indent=1)
