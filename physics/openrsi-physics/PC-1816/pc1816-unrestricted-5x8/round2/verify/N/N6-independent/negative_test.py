#!/usr/bin/env python3
"""Negative controls for exact_check.py: corrupted certificates must be rejected.
(a) drop the H of the first word's diagonal sign (H -> -H for one word);
(b) shift one word's outcome at one setting;
(c) use the certificate of orbit k on the Alice bases of orbit k+1.
Usage: negative_test.py wcerts_e57_seven.json out.json"""
import copy
import json
import sys
from fractions import Fraction

sys.path.insert(0, __file__.rsplit('/', 1)[0])
import exact_check as X  # noqa: E402


def main():
    certs = json.load(open(sys.argv[1]))['certificates']
    rays, bases = X.build_library()
    res = {'neg_sign_flip_rejected': 0, 'word_shift_rejected': 0, 'swapped_config_rejected': 0, 'n': 0}
    for k in range(0, 40):
        c = certs[k]
        res['n'] += 1
        c1 = copy.deepcopy(c)
        c1['H'][0] = [[[str(-Fraction(p)), str(-Fraction(q))] for p, q in row] for row in c1['H'][0]]
        if not X.check_cert(c1, rays, bases)[0]:
            res['neg_sign_flip_rejected'] += 1
        c2 = copy.deepcopy(c)
        w = list(c2['words'][0])
        w[0] = (w[0] + 1) % 3
        c2['words'][0] = w
        if not X.check_cert(c2, rays, bases)[0]:
            res['word_shift_rejected'] += 1
        c3 = copy.deepcopy(c)
        c3['idx'] = certs[k + 1]['idx']
        if not X.check_cert(c3, rays, bases)[0]:
            res['swapped_config_rejected'] += 1
    json.dump(res, open(sys.argv[2], 'w'), indent=1)
    print(res)


if __name__ == '__main__':
    main()
