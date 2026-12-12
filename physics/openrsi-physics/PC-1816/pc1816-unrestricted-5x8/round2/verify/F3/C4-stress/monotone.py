#!/usr/bin/env python3
"""Consistency check of the W classification under W(sub) <= W(super) (adding
Alice settings can only enlarge W).  Subsets of every orbit are mapped to their
orbit representatives with mub_family.canon_subset (imported read-only).
Uses the track's wclass.json labels (all 99 orbits) plus the round-one label of
the skipped all-six orbit (W larger than {I/3}).  Label: combinatorial bookkeeping."""
import os, sys, json, itertools
FAM = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round2/fourier/family'
sys.path.insert(0, os.path.join(FAM, 'lib'))
import mub_family as MF
wc = json.load(open(os.path.join(FAM, 'data', 'wclass.json')))
lab = {n: r['W_type'] for n, r in wc.items()}
lab['mubF6_s6:000|001|002|003|004|005'] = 'larger than {I/3}'
def parse(n):
    fam, codes = n.split(':'); N = int(fam.split('_')[0][4:])
    return N, [(int(c[0]), int(c[1]), int(c[2:])) for c in codes.split('|')]
key2name = {}
for n in lab:
    N, S = parse(n)
    key2name[(N, MF.canon_subset(S, N))] = n
rank = {'empty': 0, '{I/3}': 1, 'larger than {I/3}': 2}
viol, checked, missing = [], 0, 0
for n in lab:
    N, S = parse(n)
    for k in range(2, len(S)):
        for sub in itertools.combinations(S, k):
            key = (N, MF.canon_subset(list(sub), N))
            if key not in key2name:
                missing += 1; continue
            sn = key2name[key]; checked += 1
            a, b = lab[sn], lab[n]
            bad = (b == 'empty' and a != 'empty') or (b == '{I/3}' and a == 'larger than {I/3}')
            if bad: viol.append((sn, a, n, b))
print('subset relations checked', checked, 'unmapped', missing, 'violations', len(viol))
for v in viol[:20]: print(v)
json.dump({'checked': checked, 'unmapped': missing, 'violations': viol}, open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'data', 'monotone.json'), 'w'), indent=1)
