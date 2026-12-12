#!/usr/bin/env python3
"""Print the per-class table of results.json (classes with W nonempty in full,
W-empty classes counted)."""
import json, os, collections
HERE = os.path.dirname(os.path.abspath(__file__))
R = json.load(open(os.path.join(HERE, 'results.json')))
cnt = collections.Counter()
for r in R['classes']:
    c = r['exact_certificates']
    we = any(k.startswith('wempty') and v['ok'] for k, v in c.items())
    dead = any(k.startswith('dead') and v['ok'] for k, v in c.items())
    cnt[('new' if r['new'] else 'old', 'm=%d' % r['m'], 'W empty exact' if we else ('dead@I exact, W nonempty' if dead else 'alive@I'))] += 1
for k, v in sorted(cnt.items()):
    print(v, k)
print()
for r in R['classes']:
    c = r['exact_certificates']
    if any(k.startswith('wempty') and v['ok'] for k, v in c.items()):
        continue
    s = {k: v['statement'] for k, v in c.items() if v['ok'] and not k.startswith('dead')}
    print(r['class'], r['rep'], 'n=%d' % r['n_members'], 'm=%d T=%d' % (r['m'], r['T(m)']), 'new' if r['new'] else 'old',
          'unexc@I=%s' % r['unexcludable_at_I_numerical'], 'W:', r.get('W_extent_numerical', {}).get('max_lambda_min'),
          r.get('W_extent_numerical', {}).get('max_support_GellMann'), '|', s)
