#!/usr/bin/env python3
"""Collect the search outputs in results/ into results/SUMMARY.json."""
import json
import os
from collections import Counter

here = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'results')
S = {}


def load(name):
    p = os.path.join(here, name)
    return json.load(open(p)) if os.path.exists(p) else None


for lib in ('e57', 'real2', 'gauss', 'u8'):
    d = load('sweep_%s.json' % lib)
    if d:
        S['full_sweep_' + lib] = {'rays': d['rays'], 'bases': d['bases'], 'hist': d['hist'],
                                  'smallest_lp': d['lp_hist'][:5], 'reaching_9': d['good']}
for lib in ('e57', 'real2', 'u12', 'gauss2'):
    d = load('orbits_%s.json' % lib)
    if d:
        S['orbit_sweep_' + lib] = {'rays': d['rays'], 'bases': d['bases'], 'group': d['group'],
                                   'orbits': d['orbits'], 'hist': d['hist'],
                                   'smallest_lp': d['lp_hist'][:5], 'reaching_9': d['good'],
                                   'near_misses_lp_le_12.5': len(d['near'])}
for lib in ('e57', 'real2', 'u12'):
    d = load('closure_%s.json' % lib)
    if d:
        S['closure_sweep_' + lib] = {'orbits_of_4_subsets': d['orbits4'], 'configurations': d['configs'],
                                     'hist': d['hist'], 'reaching_9': [g[:3] for g in d['good']]}
d = []
for f in ('povm_cg_part1.jsonl', 'povm_cg_part2.jsonl'):
    p = os.path.join(here, f)
    if os.path.exists(p):
        d += [json.loads(l) for l in open(p)]
if d:
    vals = sorted(r[2] for r in d if r[2] is not None)
    S['povm_column_generation_near_misses'] = {
        'configurations': len(d),
        'fractional_povm_cover_min': vals[0] if vals else None,
        'fractional_povm_cover_le_8': sum(1 for v in vals if v <= 8 + 1e-6),
        'flagged': [r[:3] for r in d if r[3]],
        'errors': [r[:2] + [r[5]] for r in d if r[5]],
        'histogram_rounded': dict(Counter(round(v, 1) for v in vals)),
    }
p = os.path.join(here, 'any_state.jsonl')
d = [json.loads(l) for l in open(p)] if os.path.exists(p) else None
if d:
    S['any_state_near_misses'] = {'configurations': len(d), 'outcomes': dict(Counter(str(r[2]) for r in d)),
                                  'details': [r[:3] for r in d]}
json.dump(S, open(os.path.join(here, 'SUMMARY.json'), 'w'), indent=1)
print(json.dumps({k: (v.get('hist') or v.get('outcomes') or v.get('fractional_povm_cover_min')) for k, v in S.items()}, indent=1))
