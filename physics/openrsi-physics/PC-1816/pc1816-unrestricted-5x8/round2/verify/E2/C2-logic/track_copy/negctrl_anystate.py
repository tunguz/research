#!/usr/bin/env python3
"""Negative controls for verify_anystate.py: mutate genuine any-state
certificates in ways that must be rejected; report accepted mutants (0)."""
import copy
import json
import os
import random
import subprocess
import sys
from fractions import Fraction as Fr

HERE = os.path.dirname(os.path.abspath(__file__))


def main():
    recs = [json.loads(l) for l in open(os.path.join(HERE, 'results', 'anystate_certs.jsonl'))]
    recs += [json.loads(l) for l in open(os.path.join(HERE, 'results', 'anystate_certs2.jsonl'))]
    good = [r for r in recs if r.get('all_pairs_certified')]
    rng = random.Random(9)
    muts = []
    for r in rng.sample(good, 10):
        k = rng.randrange(len(r['pairs']))
        m = copy.deepcopy(r); c = m['pairs'][k]['certificate']
        c['H0'] = [[[str(-Fr(a)), str(-Fr(b))] for a, b in row] for row in c['H0']]
        m['mutation'] = 'negate H0'; muts.append(m)
        m = copy.deepcopy(r); c = m['pairs'][k]['certificate']; c['words'] = []
        m['mutation'] = 'drop word multipliers'; muts.append(m)
        m = copy.deepcopy(r); c = m['pairs'][k]['certificate']
        for i in range(3):
            c['H0'][i][i][0] = str(Fr(c['H0'][i][i][0]) + 2)
        m['mutation'] = 'H0 + 2I'; muts.append(m)
        m = copy.deepcopy(r); c = m['pairs'][k]['certificate']
        w = list(c['words'][0][0]); w[0] = (w[0] + 1) % 3; c['words'][0][0] = w
        m['mutation'] = 'change a multiplier word'; muts.append(m)
        m = copy.deepcopy(r); other = rng.choice([g for g in good if g['idx'] != r['idx']])
        m['idx'] = other['idx']; m['mutation'] = 'other configuration'; muts.append(m)
        m = copy.deepcopy(r); del m['pairs'][k]; m['mutation'] = 'drop a pair'; muts.append(m)
    p = os.path.join(HERE, 'results', 'negctrl_anystate.jsonl')
    with open(p, 'w') as f:
        for m in muts:
            f.write(json.dumps(m) + '\n')
    res = subprocess.run([sys.executable, '-B', os.path.join(HERE, 'verify_anystate.py'), p], capture_output=True, text=True)
    out = json.load(open(os.path.join(HERE, 'verify_anystate_out_negctrl_anystate.json')))
    reasons = {}
    fl = {(f[0], tuple(f[1])): f[2] for f in out['failed']}
    for mm, f in zip(muts, out['failed']):
        pass
    summ = {'mutants': len(muts), 'accepted': out['verified'],
            'reasons': sorted(set((m['mutation'], f[2]) for m, f in zip(muts, out['failed'])))}
    print(json.dumps(summ, indent=1))
    json.dump(summ, open(os.path.join(HERE, 'results', 'negctrl_anystate_summary.json'), 'w'), indent=1)


if __name__ == '__main__':
    main()
