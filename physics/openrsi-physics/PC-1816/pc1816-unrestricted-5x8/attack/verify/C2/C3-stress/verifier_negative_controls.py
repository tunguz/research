#!/usr/bin/env python3
"""Negative controls for verify_dead_certs.py (the verifier must REJECT):
 (1) each certificate applied to every word of Cabello's configuration
     (e57 [0,10,13,18,21], which admits a 9-setting game, so no word is dead);
 (2) certificates with the trace term shifted to >= 0;
 (3) certificates applied to a random other word of their own configuration
     (should usually fail; counted, not required)."""
import itertools
import json
import os
import random
import sys
from fractions import Fraction as Fr

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import verify_dead_certs as V   # noqa: E402

recs = [json.loads(l) for l in open(os.path.join(V.CR, 'exact_dead5.jsonl')) if l.strip()]
libs = {}
for lib in ('e57', 'real2', 'gauss2'):
    d, rf, re_ = V.exact_library(lib)
    n = len(re_)
    orth = [[V.herm_inner(re_[i], re_[j], d).iszero() for j in range(n)] for i in range(n)]
    bases = [(i, j, k) for i in range(n) for j in range(i + 1, n) for k in range(j + 1, n)
             if orth[i][j] and orth[i][k] and orth[j][k]]
    libs[lib] = (d, re_, bases)
d, re_, bases = libs['e57']
cab = (0, 10, 13, 18, 21)
cab_accept = 0
e57recs = [r for r in recs if r['lib'] == 'e57']
for r in e57recs:
    H = V.H_from_record(r['certified_word']['certificate'], 'e57', d)
    for word in itertools.product(range(3), repeat=5):
        rays = [re_[bases[b][w]] for b, w in zip(cab, word)]
        ok, _ = V.check_cert(H, rays, d)
        cab_accept += ok
shift_accept = 0
for r in recs:
    lib = r['lib']; d2, re2, b2 = libs[lib]
    H = V.H_from_record(r['certified_word']['certificate'], lib, d2)
    tr = (H[0][0] + H[1][1] + H[2][2]).a
    H[0][0] = H[0][0] + V.Q(-tr + Fr(1, 10**9), 0, d2)       # trace now +1e-9
    rays = [re2[b2[b][w]] for b, w in zip(r['idx'], r['certified_word']['word'])]
    ok, _ = V.check_cert(H, rays, d2)
    shift_accept += ok
rng = random.Random(5)
other_accept = other_total = 0
for r in rng.sample(recs, 300):
    lib = r['lib']; d2, re2, b2 = libs[lib]
    H = V.H_from_record(r['certified_word']['certificate'], lib, d2)
    w0 = tuple(r['certified_word']['word'])
    w = w0
    while w == w0:
        w = tuple(rng.randrange(3) for _ in range(5))
    rays = [re2[b2[b][x]] for b, x in zip(r['idx'], w)]
    ok, _ = V.check_cert(H, rays, d2)
    other_accept += ok; other_total += 1
res = {'cabello_word_cert_pairs_tested': len(e57recs) * 243, 'cabello_accepted (must be 0)': cab_accept,
       'trace_shifted_accepted (must be 0)': shift_accept,
       'random_other_word_accepted': other_accept, 'random_other_word_tested': other_total}
json.dump(res, open(os.path.join(HERE, 'verifier_negative_controls.json'), 'w'), indent=1)
print(res)
