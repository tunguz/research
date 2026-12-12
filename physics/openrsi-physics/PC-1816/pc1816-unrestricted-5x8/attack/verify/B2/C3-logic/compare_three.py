#!/usr/bin/env python3
"""Three-way verdict comparison (B1 checker, B2 independent checker, third_checker.py) on
 (i) the 25 unmutated certificates, (ii) the 600 mutants of test_checker_mutations.py (same seed,
 loop copied verbatim), (iii) 3000 extra random single mutations with a different seed and a wider
 mutation menu (premise repointing, rule renaming, type flip, j / pair / indep edits, fact deletion,
 fact reordering).  Disagreements are listed; a mutant accepted by any checker is re-examined by
 the other two.
"""
import copy
import json
import os
import random
import sys

B2DIR = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/attack/exact/cegar4x11'
CERTIFY = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/attack/exact/certify'
OUT = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, OUT)
sys.path.insert(0, CERTIFY)
sys.path.insert(0, B2DIR)
import check_certificates as CK          # noqa: E402
import check_comb_independent as CI      # noqa: E402
import third_checker as TC               # noqa: E402

st = json.load(open(os.path.join(B2DIR, 'state_fresh.json')))
certs = [json.load(open(os.path.join(B2DIR, 'certificates', i['cert_file']))) for i in st['core_info']]
cores = st['cores']
P = st['P']


def cs(k):
    return {frozenset((tuple(u), tuple(v))) for u, v in cores[k]}


def verdicts(c, k):
    out = []
    for fn in (lambda: CK.check_certificate(c, {st['tag']: cores}),
               lambda: CI.check(c, cs(k), P),
               lambda: TC.check(c, cs(k), P)):
        try:
            fn()
            out.append('A')
        except Exception:
            out.append('R')
    return ''.join(out)


res = {'unmutated': [verdicts(c, k) for k, c in enumerate(certs)]}

# (ii) the 600 mutants, verbatim generation
rng = random.Random(2026)
verts = [(x, i) for x in range(P) for i in range(3)]
tally = {}
for t in range(600):
    k = rng.randrange(len(certs))
    c = copy.deepcopy(certs[k])
    derived = [f for f in c['facts'] if f['rule'] not in ('setting', 'edge')]
    edgef = [f for f in c['facts'] if f['rule'] == 'edge']
    kind = rng.choice(['exponent', 'vertex', 'edge', 'contradiction'])
    if kind == 'exponent' and derived:
        f = rng.choice(derived)
        key = 'm' if f['type'] == 'REL' else 'k'
        f[key] += rng.choice([-1, 1])
    elif kind == 'vertex' and derived:
        f = rng.choice(derived)
        key = rng.choice(['a', 'b'])
        f[key] = list(rng.choice([v for v in verts if tuple(v) != tuple(f[key])]))
    elif kind == 'edge' and edgef:
        f = rng.choice(edgef)
        E = {frozenset((tuple(u), tuple(v))) for u, v in c['edges']}
        non = [(u, v) for u in verts for v in verts if u[0] != v[0] and frozenset((u, v)) not in E]
        u, v = rng.choice(non)
        f['a'], f['b'] = list(u), list(v)
    else:
        kind = 'contradiction'
        ids = [f['id'] for f in c['facts']]
        cc = c['contradiction']
        if cc['rule'] == 'self_orthogonal':
            cc['fact'] = rng.choice([i for i in ids if i != cc['fact']])
        else:
            cc['rel'] = rng.choice([i for i in ids if i != cc['rel']])
    v = verdicts(c, k)
    tally.setdefault(kind, {}).setdefault(v, 0)
    tally[kind][v] += 1
res['mutants600'] = tally

# (iii) wider random menu
rng = random.Random(777)
tally2 = {}
accepted = []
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
    elif kind == 'swap_ab_rel':      # semantically equivalent for REL (symmetric); may be accepted
        f['a'], f['b'] = f['b'], f['a']
    elif kind == 'swap_premises':    # premise order: semantically irrelevant for transfer/chain
        f['premises'] = list(reversed(f['premises']))
    v = verdicts(c, k)
    tally2.setdefault(kind, {}).setdefault(v, 0)
    tally2[kind][v] += 1
    if 'A' in v:
        accepted.append({'t': t, 'core': k, 'kind': kind, 'verdicts': v})
res['mutants3000_wide'] = tally2
res['wide_accepted_examples'] = accepted[:40]
res['wide_accepted_kinds'] = {}
for a in accepted:
    res['wide_accepted_kinds'].setdefault(a['kind'], {}).setdefault(a['verdicts'], 0)
    res['wide_accepted_kinds'][a['kind']][a['verdicts']] += 1
json.dump(res, open(os.path.join(OUT, 'compare_three.json'), 'w'), indent=1)
print(json.dumps({k: res[k] for k in ('mutants600', 'mutants3000_wide', 'wide_accepted_kinds')}, indent=1))
print('unmutated verdicts (B1,B2,third):', sorted(set(res['unmutated'])))
