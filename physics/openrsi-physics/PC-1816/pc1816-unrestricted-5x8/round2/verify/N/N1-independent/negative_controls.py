#!/usr/bin/env python3
"""Negative controls for indep_check.py: corrupt certificates and confirm the
exact checker rejects them (guards against a vacuous checker)."""
import json, os, sys, random
from fractions import Fraction
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
import indep_check as ic
ROOT = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8'
certs = json.load(open(os.path.join(ROOT, 'round2/anystate/results/wcerts.json')))['certificates']
libs = {n: ic.build_library(n) for n in ('e57', 'u12', 'gauss2', 'real2')}

def full_check(c, conv='u'):
    lib, idx = c['lib'], c['idx']; field = 'omega' if lib == 'e57' else 'i'
    rays, bases = libs[lib]
    Hf = [[[ic.parse_entry(e, field) for e in row] for row in H] for H in c['H']]
    if not all(ic.check_hermitian(H) for H in Hf):
        return False
    lead, allm, _ = ic.check_sum_pd(Hf)
    if not (lead and allm):
        return False
    Hi = [ic.to_int_matrix(H)[0] for H in Hf]
    for w, H in zip(c['words'], Hi):
        for k, o in enumerate(w):
            u = rays[bases[idx[k]][o]]
            a = u if conv == 'u' else [ic.cj(x) for x in u]
            if not (ic.check_A(H, a) and ic.check_B(H, a)):
                return False
    return True

random.seed(12345)
sample = random.sample(range(len(certs)), 300)
stats = {'orig_pass': 0, 'drop_word_reject': 0, 'drop_word_tested': 0, 'change_word_reject': 0,
         'change_word_tested': 0, 'other_idx_reject': 0, 'other_idx_tested': 0, 'scale_sum_reject': 0,
         'scale_sum_tested': 0}
for ci in sample:
    c = certs[ci]
    stats['orig_pass'] += full_check(c)
    # (1) drop one word (and its H): sum condition or nothing should usually fail
    if len(c['words']) > 1:
        j = random.randrange(len(c['words']))
        d = dict(c); d['words'] = c['words'][:j] + c['words'][j+1:]; d['H'] = c['H'][:j] + c['H'][j+1:]
        stats['drop_word_tested'] += 1; stats['drop_word_reject'] += (not full_check(d))
    # (2) change one outcome in one word (H unchanged)
    j = random.randrange(len(c['words'])); k = random.randrange(len(c['idx']))
    w = list(c['words'][j]); w[k] = (w[k] + 1) % 3
    d = dict(c); d['words'] = c['words'][:j] + [w] + c['words'][j+1:]
    stats['change_word_tested'] += 1; stats['change_word_reject'] += (not full_check(d))
    # (3) apply the certificate to a different configuration of the same library/size
    nb = len(libs[c['lib']][1]); idx2 = sorted(random.sample(range(nb), len(c['idx'])))
    if idx2 != c['idx']:
        d = dict(c); d['idx'] = idx2
        stats['other_idx_tested'] += 1; stats['other_idx_reject'] += (not full_check(d))
    # (4) H_0 scaled by 10^6: per-plane PSD unchanged, sum condition should fail
    s = Fraction(10**6)
    H0 = [[[str(Fraction(e[0]) * s), str(Fraction(e[1]) * s)] for e in row] for row in c['H'][0]]
    d = dict(c); d['H'] = [H0] + c['H'][1:]
    stats['scale_sum_tested'] += 1; stats['scale_sum_reject'] += (not full_check(d))
print(json.dumps(stats, indent=1))
json.dump(stats, open(os.path.join(HERE, 'negative_controls.json'), 'w'), indent=1)
