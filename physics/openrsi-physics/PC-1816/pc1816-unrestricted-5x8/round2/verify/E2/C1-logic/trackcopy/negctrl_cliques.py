#!/usr/bin/env python3
"""Negative controls for verify_cliques.py: mutate genuine clique records in
ways that must be rejected, write them to results/negctrl_cliques.jsonl,
run the verifier and report how many mutants it accepts (should be 0)."""
import copy
import json
import os
import random
import subprocess
import sys
from fractions import Fraction as Fr

HERE = os.path.dirname(os.path.abspath(__file__))
PY = sys.executable


def main():
    recs = [json.loads(l) for l in open(os.path.join(HERE, 'results', 'clique7.jsonl'))]
    good = [r for r in recs if r.get('all_pairs_certified') and (r.get('k_exact') or 0) >= 7]
    rng = random.Random(5)
    muts = []
    for r in rng.sample(good, 10):
        # 1: negate H in one pair (trace becomes positive)
        m = copy.deepcopy(r); pc = m['pair_certificates'][0]['certificate']
        pc['H'] = [[[str(-Fr(a)), str(-Fr(b))] for a, b in row] for row in pc['H']]
        pc['trace'] = str(-Fr(pc['trace'])); m['mutation'] = 'negate H'; muts.append(m)
        # 2: shift H by -1 * I in one pair (trace still negative, some line condition must fail)
        m = copy.deepcopy(r); pc = m['pair_certificates'][1]['certificate']
        for i in range(3):
            pc['H'][i][i][0] = str(Fr(pc['H'][i][i][0]) - 1)
        pc['trace'] = str(Fr(pc['trace']) - 3); m['mutation'] = 'H - I'; muts.append(m)
        # 3: drop one pair certificate
        m = copy.deepcopy(r); m['pair_certificates'] = m['pair_certificates'][1:]; m['mutation'] = 'drop pair'; muts.append(m)
        # 4: replace one clique word by another word (certificates no longer match)
        m = copy.deepcopy(r); w = list(m['clique_numeric'][0]); w[0] = (w[0] + 1) % 3
        m['clique_numeric'][0] = w; m['mutation'] = 'change word'; muts.append(m)
        # 5: move the record to a different configuration
        m = copy.deepcopy(r); other = rng.choice([g for g in good if g['idx'] != r['idx']])
        m['idx'] = other['idx']; m['mutation'] = 'other configuration'; muts.append(m)
        # 7: change one clique word consistently in the clique AND in its pair certificates
        m = copy.deepcopy(r); w = list(m['clique_numeric'][0]); w2 = list(w); w2[1] = (w2[1] + 1) % 3
        if w2 not in m['clique_numeric']:
            m['clique_numeric'][0] = w2
            for pc in m['pair_certificates']:
                pc['pair'] = [w2 if p == w else p for p in pc['pair']]
            m['mutation'] = 'change word consistently'; muts.append(m)
        # 6: trace field inconsistent with H
        m = copy.deepcopy(r); pc = m['pair_certificates'][2]['certificate']; pc['trace'] = str(Fr(pc['trace']) - 1)
        m['mutation'] = 'trace field wrong'; muts.append(m)
    p = os.path.join(HERE, 'results', 'negctrl_cliques.jsonl')
    with open(p, 'w') as f:
        for m in muts:
            f.write(json.dumps(m) + '\n')
    res = subprocess.run([PY, '-B', os.path.join(HERE, 'verify_cliques.py'), p, '7'], capture_output=True, text=True)
    print(res.stdout[-1500:])
    out = json.load(open(os.path.join(HERE, 'verify_cliques_out_negctrl_cliques.json')))
    acc = out['verified']
    print('mutants', len(muts), 'accepted (should be 0):', len(acc))
    json.dump({'mutants': len(muts), 'accepted': acc, 'failed_reasons': [f[2] for f in out['failed']],
               'skipped': len(out['skipped'])}, open(os.path.join(HERE, 'results', 'negctrl_cliques_summary.json'), 'w'), indent=1)


if __name__ == '__main__':
    main()
