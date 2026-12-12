#!/usr/bin/env python3
"""Extra negative controls for check_coinc.py (claim C5), beyond mutation_test.py's kinds.
Kinds: flipprop (swap a,b of a PROP with k != 0, k kept), mutC / mutN (listed pair replaced by another
cross pair), indep_wrongpair (REL independence pointed at a REL fact on another pair), contra_rule
(contradiction rule renamed), setting_cross (setting fact moved to a cross pair), jmut (perp j +-1),
perp_swap_ad (perp conclusion a <-> d with k kept, k != 0), drop_fact (a fact removed).
A mutation that is still accepted is listed with its kind so it can be judged by hand (drop_fact of
an unused fact, or a pair change of an unused premise, is legitimately accepted).
"""
import copy
import json
import os
import random
import sys

COINC = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round2/steered/coincident'
sys.path.insert(0, COINC)
import check_coinc as CK  # noqa: E402


def used_ids(c):
    u = set()
    for f in c['facts']:
        u.update(f['premises'])
        if f.get('indep', {}).get('kind') == 'rel':
            u.add(f['indep']['fact'])
    ct = c['contradiction']
    for k in ('prop', 'rel', 'fact'):
        if k in ct:
            u.add(ct[k])
    return u


def mutate(cert, rng):
    c = copy.deepcopy(cert)
    P = c['P']
    facts = c['facts']
    kinds = ['flipprop', 'contra_rule', 'setting_cross', 'jmut', 'perp_swap_ad', 'drop_fact', 'indep_wrongpair']
    if c.get('coincidences'):
        kinds.append('mutC')
    if c.get('noncoincidences'):
        kinds.append('mutN')
    k = rng.choice(kinds)

    def rand_cross():
        while True:
            u = [rng.randrange(P), rng.randrange(3)]
            v = [rng.randrange(P), rng.randrange(3)]
            if u[0] != v[0]:
                return [u, v]
    if k == 'flipprop':
        cand = [f for f in facts if f['type'] == 'PROP' and f['k'] != 0 and f['a'] != f['b']]
        if not cand:
            return None, k
        f = rng.choice(cand)
        f['a'], f['b'] = f['b'], f['a']
    elif k == 'perp_swap_ad':
        cand = [f for f in facts if f['rule'] == 'perp' and f['k'] != 0 and f['a'] != f['b']]
        if not cand:
            return None, k
        f = rng.choice(cand)
        f['a'], f['b'] = f['b'], f['a']
    elif k == 'mutC':
        i = rng.randrange(len(c['coincidences']))
        while True:
            p = rand_cross()
            if p not in c['coincidences'] and p[::-1] not in c['coincidences']:
                break
        old = c['coincidences'][i]
        c['coincidences'][i] = p
        for f in facts:                     # keep the coinc fact pointing at the old pair -> must fail
            pass
    elif k == 'mutN':
        i = rng.randrange(len(c['noncoincidences']))
        while True:
            p = rand_cross()
            if p not in c['noncoincidences'] and p[::-1] not in c['noncoincidences'] \
                    and p not in c.get('coincidences', []) and p[::-1] not in c.get('coincidences', []):
                break
        c['noncoincidences'][i] = p
    elif k == 'indep_wrongpair':
        cand = [f for f in facts if f['rule'] == 'perp' and f['indep']['kind'] == 'rel']
        if not cand:
            return None, k
        f = rng.choice(cand)
        pair = {tuple(f['pair'][0]), tuple(f['pair'][1])}
        rels = [g['id'] for g in facts if g['type'] == 'REL' and g['id'] < f['id']
                and {tuple(g['a']), tuple(g['b'])} != pair]
        if not rels:
            return None, k
        f['indep']['fact'] = rng.choice(rels)
    elif k == 'contra_rule':
        ct = c['contradiction']
        rules = ['positivity', 'self_orthogonal', 'noncoinc']
        new = rng.choice([r for r in rules if r != ct['rule']])
        ids = [f['id'] for f in facts]
        if new == 'positivity':
            c['contradiction'] = {'rule': new, 'prop': ct.get('fact', ct.get('prop')), 'rel': ct.get('fact', ct.get('rel'))}
        else:
            c['contradiction'] = {'rule': new, 'fact': ct.get('prop', ct.get('rel', ct.get('fact')))}
    elif k == 'setting_cross':
        cand = [f for f in facts if f['rule'] == 'setting']
        if not cand:
            return None, k
        f = rng.choice(cand)
        p = rand_cross()
        f['a'], f['b'] = p
    elif k == 'jmut':
        cand = [f for f in facts if f['rule'] == 'perp']
        if not cand:
            return None, k
        f = rng.choice(cand)
        f['j'] += rng.choice([-1, 1])
    elif k == 'drop_fact':
        i = rng.randrange(len(facts))
        facts.pop(i)
    return c, k


def main():
    args = sys.argv[1:]
    trials, seed, out = 3000, 5, None
    if '--trials' in args:
        i = args.index('--trials'); trials = int(args[i + 1]); del args[i:i + 2]
    if '--seed' in args:
        i = args.index('--seed'); seed = int(args[i + 1]); del args[i:i + 2]
    if '--out' in args:
        i = args.index('--out'); out = args[i + 1]; del args[i:i + 2]
    certs = []
    for d in args:
        for fn in sorted(os.listdir(d)):
            if fn.endswith('.json'):
                cert = json.load(open(os.path.join(d, fn)))
                if cert.get('method') == 'combinatorial':
                    CK.check(cert)
                    certs.append(cert)
    rng = random.Random(seed)
    by = {}
    accepted = []
    done = 0
    while done < trials:
        cert = rng.choice(certs)
        m, k = mutate(cert, rng)
        if m is None:
            continue
        done += 1
        try:
            CK.check(m)
            ok = False
        except (CK.Bad, KeyError, TypeError, ValueError, IndexError):
            ok = True
        by.setdefault(k, [0, 0])
        by[k][0] += 1
        by[k][1] += ok
        if not ok:
            # classify: was the touched object unused?
            accepted.append({'kind': k, 'cert_facts': len(cert['facts'])})
    res = {'certificates': len(certs), 'mutations': done,
           'rejected': sum(v[1] for v in by.values()),
           'by_kind': {k: {'tried': v[0], 'rejected': v[1]} for k, v in by.items()},
           'accepted_kinds': sorted({a['kind'] for a in accepted}), 'n_accepted': len(accepted)}
    print(json.dumps(res))
    if out:
        json.dump(res, open(out, 'w'), indent=1)


if __name__ == '__main__':
    main()
