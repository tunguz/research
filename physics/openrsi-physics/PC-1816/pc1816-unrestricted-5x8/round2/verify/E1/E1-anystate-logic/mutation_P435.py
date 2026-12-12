#!/usr/bin/env python3
"""Targeted mutations of cert_P435.json (the track's negative controls only mutate
cert_P42.json for Part III).  Each mutated certificate must be REJECTED by both
track verifiers (imported read-only).  Writes mutation_P435.json."""
import contextlib
import copy
import io
import itertools
import json
import os
import sys

E1 = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round2/e57/unresolved'
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, E1)
import verify_e1 as V       # noqa: E402
import verify_e1_alt as A   # noqa: E402

BASE = json.load(open(os.path.join(E1, 'cert_P435.json')))


def run(fn, d):
    try:
        with contextlib.redirect_stdout(io.StringIO()):
            fn(d)
    except (AssertionError, KeyError, IndexError, StopIteration, ValueError) as e:
        return 'rejected (%s)' % type(e).__name__
    return 'ACCEPTED'


def compat_pairs(d):
    inc = set(map(tuple, d['incompatible_pairs']))
    n = len(d['test_set'])
    return [(i, j) for i, j in itertools.combinations(range(n), 2) if (i, j) not in inc]


def main():
    res = {}
    cp = compat_pairs(BASE)
    w = BASE['weights']
    # M0: genuine (must be accepted)
    muts = [('M0 genuine (should be ACCEPTED)', lambda d: None)]
    muts.append(('M1 U = 23', lambda d: d.__setitem__('U', 23)))
    pair20_4 = next(((i, j) for i, j in cp if sorted([w[i], w[j]]) == [4, 20]), None)
    res['compatible_pair_with_weights_20_4'] = pair20_4
    def m2(d):
        i, j = cp[0]
        d['incompatible_pairs'].append([i, j])
    muts.append(('M2 list a compatible pair as incompatible', m2))
    def m3(d):
        k = next(i for i, x in enumerate(d['weights']) if x == 1 and any(i in p for p in cp))
        d['weights'][k] = 5
    muts.append(('M3 raise the weight of one compatible weight-1 word to 5', m3))
    def m4(d):
        # remove every certificate that covers some heavy triple's eligible set (computed with V's own build)
        cfg = V.build(d['bases'])
        gens, widx = cfg['gens'], cfg['widx']
        S = [tuple(x) for x in d['test_set']]
        inc = set(map(tuple, d['incompatible_pairs']))
        n = len(S)
        adj = {v: set() for v in range(n)}
        for i, j in itertools.combinations(range(n), 2):
            if (i, j) not in inc:
                adj[i].add(j); adj[j].add(i)
        tri = next((i, j, k) for i in range(n) for j in adj[i] if j > i for k in adj[i] & adj[j]
                   if k > j and d['weights'][i] + d['weights'][j] + d['weights'][k] > d['U'])
        xs = [widx[S[t]] for t in tri]
        Emask = 0
        for g in range(len(gens)):
            if all((gens[g][2] >> a) & 1 for a in xs):
                Emask |= 1 << g
        keep = [h for h in d['certs'] if (Emask & ~V.ok_mask(V.hermitian(h), gens)) != 0]
        res['M4_removed_certs'] = len(d['certs']) - len(keep)
        d['certs'] = keep
    muts.append(('M4 drop all certificates covering one heavy triple', m4))
    def m5(d):
        # replace an orbit-4 (weight 24) test word by a word outside S
        S = set(tuple(x) for x in d['test_set'])
        k = next(i for i, x in enumerate(d['weights']) if x == 24)
        new = next(wd for wd in itertools.product(range(3), repeat=6) if wd not in S)
        d['test_set'][k] = list(new)
    muts.append(('M5 replace a weight-24 test word by another word', m5))
    for name, f in muts:
        d = copy.deepcopy(BASE)
        f(d)
        r1 = run(V.part_III, d)
        r2 = run(A.part3, copy.deepcopy(d))
        res[name] = {'verify_e1': r1, 'verify_e1_alt': r2}
        print('%-60s verify_e1: %-28s alt: %s' % (name, r1, r2), flush=True)
    json.dump(res, open(os.path.join(HERE, 'mutation_P435.json'), 'w'), indent=1)


if __name__ == '__main__':
    main()
