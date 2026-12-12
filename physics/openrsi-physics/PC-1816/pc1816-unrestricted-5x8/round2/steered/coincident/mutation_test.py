#!/usr/bin/env python3
"""Negative controls for check_coinc.py (track M2): targeted random mutations of valid certificates
must all be rejected.  Mutation kinds: exponent of a derived fact +-1; an edge fact moved to a
non-edge pair; a listed coincidence / non-coincidence deleted (when the certificate uses one); the
contradiction pointed at another fact; a perp independence switched to 'noncoinc' for a pair
that is not listed; a premise index replaced.
usage: mutation_test.py CERT_DIR [CERT_DIR ...] --trials 600 [--seed 1]
"""
import copy
import json
import os
import random
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import check_coinc as CK  # noqa: E402


def mutate(cert, rng):
    c = copy.deepcopy(cert)
    kinds = ['exp', 'edge', 'contra', 'premise']
    if c.get('coincidences'):
        kinds.append('dropC')
    if c.get('noncoincidences'):
        kinds.append('dropN')
    if any(f['rule'] == 'perp' and f['indep']['kind'] == 'rel' for f in c['facts']):
        kinds.append('indep')
    k = rng.choice(kinds)
    facts = c['facts']
    if k == 'exp':
        der = [f for f in facts if f['rule'] not in ('setting', 'edge', 'coinc')]
        if not der:
            return None, k
        f = rng.choice(der)
        key = 'm' if f['type'] == 'REL' else 'k'
        f[key] += rng.choice([-1, 1])
    elif k == 'edge':
        ed = [f for f in facts if f['rule'] == 'edge']
        f = rng.choice(ed)
        P = c['P']
        while True:
            u = [rng.randrange(P), rng.randrange(3)]
            v = [rng.randrange(P), rng.randrange(3)]
            if u[0] != v[0] and [u, v] not in c['edges'] and [v, u] not in c['edges']:
                break
        f['a'], f['b'] = u, v
    elif k == 'contra':
        ids = [f['id'] for f in facts]
        ct = c['contradiction']
        if ct['rule'] == 'positivity':
            key = rng.choice(['prop', 'rel'])
            others = [i for i in ids if i != ct[key]]
            ct[key] = rng.choice(others)
        else:
            ct['fact'] = rng.choice([i for i in ids if i != ct['fact']])
    elif k == 'premise':
        withp = [f for f in facts if f['premises']]
        if not withp:
            return None, k
        f = rng.choice(withp)
        j = rng.randrange(len(f['premises']))
        earlier = [g['id'] for g in facts if g['id'] < f['id'] and g['id'] != f['premises'][j]]
        if not earlier:
            return None, k
        f['premises'][j] = rng.choice(earlier)
    elif k == 'dropC':
        c['coincidences'].pop(rng.randrange(len(c['coincidences'])))
    elif k == 'dropN':
        c['noncoincidences'].pop(rng.randrange(len(c['noncoincidences'])))
    elif k == 'indep':
        f = rng.choice([f for f in facts if f['rule'] == 'perp' and f['indep']['kind'] == 'rel'])
        f['indep'] = {'kind': 'noncoinc'}
    return c, k


def main():
    args = sys.argv[1:]
    trials, seed = 600, 1
    if '--trials' in args:
        i = args.index('--trials'); trials = int(args[i + 1]); del args[i:i + 2]
    if '--seed' in args:
        i = args.index('--seed'); seed = int(args[i + 1]); del args[i:i + 2]
    certs = []
    for d in args:
        for fn in sorted(os.listdir(d)):
            if fn.endswith('.json'):
                cert = json.load(open(os.path.join(d, fn)))
                if cert.get('method') == 'combinatorial':
                    CK.check(cert)
                    certs.append(cert)
    rng = random.Random(seed)
    done = rejected = 0
    by = {}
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
        rejected += ok
        by.setdefault(k, [0, 0])
        by[k][0] += 1
        by[k][1] += ok
    res = {'certificates': len(certs), 'mutations': done, 'rejected': rejected,
           'by_kind': {k: {'tried': v[0], 'rejected': v[1]} for k, v in by.items()}}
    print(json.dumps(res))


if __name__ == '__main__':
    main()
