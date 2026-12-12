#!/usr/bin/env python3
"""Skeptic's own P435-specific controls for verify_e1.part_III and
verify_e1_alt.part3 (the track's negative controls only mutate P42/I36).
Negative controls must be rejected; positive controls (global complex
conjugation of bases AND certificates) must be accepted."""
import contextlib
import copy
import io
import json
import os
import sys

sys.dont_write_bytecode = True
D = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round2/e57/unresolved'
OUT = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, D)
import verify_e1 as V      # noqa: E402
import verify_e1_alt as A  # noqa: E402

P = json.load(open(os.path.join(D, 'cert_P435.json')))


def outcome(fn, d):
    try:
        with contextlib.redirect_stdout(io.StringIO()):
            fn(d)
    except (AssertionError, KeyError, IndexError, StopIteration, ValueError) as e:
        return 'rejected (%s)' % type(e).__name__
    return 'accepted'


def main():
    res = []

    def ctl(name, mutate, expect):
        for vn, fn in (('verify_e1', V.part_III), ('verify_e1_alt', A.part3)):
            d = copy.deepcopy(P)
            mutate(d)
            o = outcome(fn, d)
            good = o.startswith(expect)
            res.append({'control': name, 'verifier': vn, 'outcome': o, 'expected': expect, 'as_expected': good})
            print('%-70s %-14s %-28s %s' % (name, vn, o, 'OK' if good else 'UNEXPECTED'), flush=True)

    ctl('U = 23', lambda d: d.__setitem__('U', 23), 'rejected')
    S = [tuple(w) for w in P['test_set']]

    def raise_orbit6(d):
        i = next(i for i, x in enumerate(d['weights']) if x == 1)
        d['weights'][i] = 2
    ctl('raise one weight-1 (orbit 6) word to weight 2', raise_orbit6, 'rejected')

    def raise_orbit5(d):
        i = next(i for i, x in enumerate(d['weights']) if x == 4)
        d['weights'][i] = 5
    ctl('raise one weight-4 word to weight 5', raise_orbit5, 'rejected')

    def add_compat(d):
        listed = set(map(tuple, d['incompatible_pairs']))
        n = len(d['test_set'])
        extra = next((i, j) for i in range(n) for j in range(i + 1, n) if (i, j) not in listed)
        d['incompatible_pairs'].append(list(extra))
    ctl('declare one compatible pair incompatible', add_compat, 'rejected')
    ctl('keep only the first half of the certificates', lambda d: d.__setitem__('certs', d['certs'][:len(d['certs']) // 2]), 'rejected')

    def dup_word(d):
        d['test_set'].append(d['test_set'][0])
        d['weights'].append(d['weights'][0])
    ctl('duplicate a test word (inflates total weight)', dup_word, 'rejected')

    def conj_all(d):
        d['bases'] = [[[(-k) % 6 for k in r] for r in B] for B in d['bases']]
        for h in d['certs']:
            h[4], h[6], h[8] = -h[4], -h[6], -h[8]
    ctl('POSITIVE: conjugate bases and certificates', conj_all, 'accepted')

    def conj_bases_only(d):
        d['bases'] = [[[(-k) % 6 for k in r] for r in B] for B in d['bases']]
    ctl('INFO: conjugate bases only (certificates unchanged)', conj_bases_only, '')
    json.dump(res, open(os.path.join(OUT, 'mutations_P435.json'), 'w'), indent=1)


if __name__ == '__main__':
    main()
