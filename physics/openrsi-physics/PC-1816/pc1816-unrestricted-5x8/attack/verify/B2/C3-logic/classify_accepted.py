#!/usr/bin/env python3
"""Re-generate the 3000 wide mutants of compare_three.py (same seed / code) and, for every mutant
ACCEPTED by B1's or B2's checker, classify the change against the original certificate:
  noop            the mutant equals the original (random choice re-picked the same value)
  rel_swap        a REL fact had a, b swapped (REL is symmetric: equivalent)
  prop_swap_k0    a PROP fact with k = 0 had a, b swapped (a = c b is symmetric: equivalent)
  premise_order   only the order of a premise list changed
  indep_same_pair perp independence witness replaced by another earlier REL on the same pair
  reorder_valid   facts reordered, every premise / witness still earlier
  contr_selfrel   contradiction changed but the cited REL is a self-REL (itself a contradiction)
  OTHER           anything else -> printed for manual inspection
"""
import copy
import json
import os
import random
import sys

B2DIR = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/attack/exact/cegar4x11'
CERTIFY = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/attack/exact/certify'
OUT = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, CERTIFY)
sys.path.insert(0, B2DIR)
import check_certificates as CK          # noqa: E402
import check_comb_independent as CI      # noqa: E402

st = json.load(open(os.path.join(B2DIR, 'state_fresh.json')))
certs = [json.load(open(os.path.join(B2DIR, 'certificates', i['cert_file']))) for i in st['core_info']]
cores = st['cores']
P = st['P']
verts = [(x, i) for x in range(P) for i in range(3)]


def cs(k):
    return {frozenset((tuple(u), tuple(v))) for u, v in cores[k]}


def acc(fn):
    try:
        fn()
        return True
    except Exception:
        return False


def classify(orig, mut):
    if orig == mut:
        return 'noop'
    if orig['contradiction'] != mut['contradiction'] and orig['facts'] == mut['facts']:
        F = {f['id']: f for f in mut['facts']}
        c = mut['contradiction']
        rid = c.get('rel', c.get('fact'))
        r = F.get(rid)
        if r and r['type'] == 'REL' and r['a'] == r['b']:
            return 'contr_selfrel'
        return 'OTHER'
    of = {f['id']: f for f in orig['facts']}
    mf = {f['id']: f for f in mut['facts']}
    if set(of) == set(mf) and [f['id'] for f in orig['facts']] != [f['id'] for f in mut['facts']] \
            and all(of[i] == mf[i] for i in of):
        return 'reorder_valid'
    diffs = [i for i in of if i in mf and of[i] != mf[i]]
    if len(diffs) != 1 or set(of) != set(mf):
        return 'OTHER'
    o, m = of[diffs[0]], mf[diffs[0]]
    keys = {k for k in set(o) | set(m) if o.get(k) != m.get(k)}
    if keys == {'a', 'b'} and o['a'] == m['b'] and o['b'] == m['a']:
        if o['type'] == 'REL':
            return 'rel_swap'
        if o['type'] == 'PROP' and o['k'] == 0:
            return 'prop_swap_k0'
        return 'OTHER'
    if keys == {'premises'} and sorted(o['premises']) == sorted(m['premises']):
        return 'premise_order'
    if keys == {'indep'} and o['rule'] == 'perp':
        r = of[m['indep']['fact']]
        if r['type'] == 'REL' and {tuple(r['a']), tuple(r['b'])} == {tuple(m['pair'][0]), tuple(m['pair'][1])}:
            return 'indep_same_pair'
    return 'OTHER'


rng = random.Random(777)
counts = {}
others = []
for t in range(3000):
    k = rng.randrange(len(certs))
    c = copy.deepcopy(certs[k])
    F = c['facts']
    der = [i for i, f in enumerate(F) if f['premises']]
    kind = rng.choice(['premise', 'rule', 'type', 'perp_j', 'perp_pair', 'perp_indep', 'delete',
                       'swap_order', 'exp_big', 'contr_rule', 'swap_ab_rel', 'swap_premises'])
    i = rng.choice(der)
    f = F[i]
    if kind == 'premise':
        earlier = [g['id'] for g in F[:i]]
        f['premises'][rng.randrange(len(f['premises']))] = rng.choice(earlier)
    elif kind == 'rule':
        f['rule'] = rng.choice([r for r in ('setting', 'edge', 'transfer', 'chain', 'eigen', 'perp') if r != f['rule']])
    elif kind == 'type':
        if f['type'] == 'REL':
            f['type'] = 'PROP'
            f['k'] = f.pop('m')
        else:
            f['type'] = 'REL'
            f['m'] = f.pop('k')
    elif kind == 'perp_j':
        ps = [g for g in F if g['rule'] == 'perp']
        if ps:
            rng.choice(ps)['j'] += rng.choice([-2, -1, 1, 2])
    elif kind == 'perp_pair':
        ps = [g for g in F if g['rule'] == 'perp']
        if ps:
            g = rng.choice(ps)
            g['pair'][rng.randrange(2)] = list(rng.choice(verts))
    elif kind == 'perp_indep':
        ps = [g for g in F if g['rule'] == 'perp']
        if ps:
            g = rng.choice(ps)
            g['indep']['fact'] = rng.choice([h['id'] for h in F])
    elif kind == 'delete':
        del F[i]
    elif kind == 'swap_order':
        j = rng.randrange(len(F))
        F[i], F[j] = F[j], F[i]
    elif kind == 'exp_big':
        key = 'm' if f['type'] == 'REL' else 'k'
        f[key] += rng.choice([-3, -2, 2, 3])
    elif kind == 'contr_rule':
        cc = c['contradiction']
        if cc['rule'] == 'positivity':
            c['contradiction'] = {'rule': 'self_orthogonal', 'fact': cc['rel']}
        else:
            ps = [g['id'] for g in F if g['type'] == 'PROP']
            c['contradiction'] = {'rule': 'positivity', 'prop': rng.choice(ps) if ps else 0, 'rel': cc['fact']}
    elif kind == 'swap_ab_rel':
        f['a'], f['b'] = f['b'], f['a']
    elif kind == 'swap_premises':
        f['premises'] = list(reversed(f['premises']))
    a1 = acc(lambda: CK.check_certificate(c, {st['tag']: cores}))
    a2 = acc(lambda: CI.check(c, cs(k), P))
    if not (a1 or a2):
        continue
    cl = classify(certs[k], c)
    key = f'{kind}:{cl}:B1={int(a1)}:B2={int(a2)}'
    counts[key] = counts.get(key, 0) + 1
    if cl == 'OTHER':
        others.append({'t': t, 'core': k, 'kind': kind, 'B1': a1, 'B2': a2})
json.dump({'counts': counts, 'OTHER': others}, open(os.path.join(OUT, 'classify_accepted.json'), 'w'), indent=1)
print(json.dumps({'counts': counts, 'n_OTHER': len(others), 'OTHER_first': others[:10]}, indent=1))
