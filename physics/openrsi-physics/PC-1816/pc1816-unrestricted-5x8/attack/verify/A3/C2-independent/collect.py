#!/usr/bin/env python3
"""Collect all verifier outputs into results/collected.json (data only)."""
import glob
import json
import os

HERE = os.path.dirname(os.path.abspath(__file__))
R = os.path.join(HERE, 'results')


def load(name):
    p = os.path.join(R, name)
    return json.load(open(p)) if os.path.exists(p) else None


out = {'tally_base_engine': load('tally.json'), 'extra_levels_base_engine': load('extra_levels.json')}
for L in (6, 8):
    e = load('run_ext_L%d.json' % L)
    if e:
        out['extended_rules_L%d' % L] = {k: e[k] for k in ('summary', 'certified_numerical')}
        out['extended_rules_L%d' % L]['new_exact_coincident_beyond_base'] = [
            r['label'] for r in e['rows'] if r['label'].startswith('new') and r.get('ext_L%d_coinc' % L)]
base = {r['label']: r for r in load('run_all.json')['results']}
out['extended_rules_L6']['new_exact_coincident_only_with_extra_rules'] = [
    lab for lab in out['extended_rules_L6']['new_exact_coincident_beyond_base'] if not base[lab]['L6_coinc']]
snd = {}
for p in sorted(glob.glob(os.path.join(R, 'soundness_seed*.json')) + glob.glob(os.path.join(R, 'soundness_ext_seed*.json'))):
    snd[os.path.basename(p)] = json.load(open(p))['stats']
out['exact_realization_soundness_tests'] = snd
out['numerical_crosscheck'] = load('numcheck_extra.json')
json.dump(out, open(os.path.join(R, 'collected.json'), 'w'), indent=1)
print(json.dumps({k: v for k, v in out.items() if k != 'tally_base_engine'}, indent=1)[:4000])
