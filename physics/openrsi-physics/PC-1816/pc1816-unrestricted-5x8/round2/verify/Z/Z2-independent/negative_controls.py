#!/usr/bin/env python3
"""Negative controls for indep_check.py: corrupted certificates must FAIL.

For each of the three certificate files and a few pairs, apply corruptions:
  drop_last_word   : remove the last (word, H_j) -> N changes, should fail PD
  neg_pair         : H_pair -> -H_pair
  wrong_word       : replace the first word w_j by a different word (keep H_j)
  bump_pair_entry  : H_pair[0][0] += 1/10 (keeps Hermitian; breaks -sum = PD margin only
                     if tight, so it may legitimately still pass: reported, not asserted)
  pair_other_words : check the certificate of pair (u, v) against pair (u, x) for another
                     clique word x (should usually fail)
Also an unrestricted control: the pair test without word matrices (tr-type test
at G = I/3 is not used); we report whether H_pair alone is negative definite
(it never needs to be).
"""
import copy
import json
import os
import random
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import indep_check as ic  # noqa: E402

random.seed(12345)
out = {}
for tag, fn in [('c152', 'pairsW_c152.json'), ('c157', 'pairsW_c157.json'), ('c098', 'pairsW_c098.json')]:
    cert = json.load(open(os.path.join(ic.CERTDIR, fn)))
    cols = [[ic.Q(ic.Fr(p), ic.Fr(q)) for p, q in col] for col in cert['seed_columns_Zomega']]
    bases = ic.build_config(cols, tuple(cert['gen']))
    res = {}
    picks = random.sample(range(len(cert['pairs'])), 4)
    for pi in picks:
        c0 = cert['pairs'][pi]
        stats = {'common': 0, 'lines': 0}
        base_ok = ic.check_pair_cert(bases, c0, stats)[0]
        r = {'original': base_ok}
        c = copy.deepcopy(c0); c['words'] = c['words'][:-1]; c['H'] = c['H'][:-1]
        r['drop_last_word'] = ic.check_pair_cert(bases, c, stats)[0]
        c = copy.deepcopy(c0)
        c['H_pair'] = [[[str(-ic.Fr(z[0])), str(-ic.Fr(z[1]))] for z in row] for row in c['H_pair']]
        r['neg_pair'] = ic.check_pair_cert(bases, c, stats)[0]
        c = copy.deepcopy(c0)
        w = list(c['words'][0])
        x = random.randrange(7)
        w[x] = (w[x] + 1) % 3
        c['words'][0] = w
        r['wrong_word'] = ic.check_pair_cert(bases, c, stats)[0]
        c = copy.deepcopy(c0)
        c['words'] = c['words'] + [c['words'][0]]  # extra word without matrix
        r['len_mismatch_detected'] = not ic.check_pair_cert(bases, c, stats)[0]
        c = copy.deepcopy(c0)
        z = c['H_pair'][0][0]
        c['H_pair'][0][0] = [str(ic.Fr(z[0]) + ic.Fr(1, 10)), z[1]]
        r['bump_pair_entry(+1/10, informational)'] = ic.check_pair_cert(bases, c, stats)[0]
        # use the certificate for another pair of clique words
        others = [tuple(wd) for wd in cert['words'] if tuple(wd) not in map(tuple, c0['pair'])]
        xw = random.choice(others)
        c = copy.deepcopy(c0); c['pair'] = [c0['pair'][0], list(xw)]
        r['cert_reused_for_other_pair'] = ic.check_pair_cert(bases, c, stats)[0]
        res['pair_%d' % pi] = r
    out[tag] = res
    print(tag, json.dumps(res), flush=True)
json.dump(out, open(os.path.join(ic.OUT, 'negative_controls.json'), 'w'), indent=1)
