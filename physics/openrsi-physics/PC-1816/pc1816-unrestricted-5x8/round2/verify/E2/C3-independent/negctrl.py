#!/usr/bin/env python3
"""Negative controls for the exact checker (dead_indep.exact_check):
 (1) every own certificate H (cert_all_out.json) is tested against ALL 243
     words of its orbit; the words it certifies must be a subset of the
     SCS-dead words (consistency of exact checker vs numerics);
 (2) mutations that must be rejected: H + c I with trace pushed to +1/1000;
     H with entry (0,1)/(1,0) scaled by 10; H with the sign of the (2,2)
     entry flipped.
Writes negctrl_out.json."""
import itertools
import json
import os
import sys
from fractions import Fraction as F

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import dead_indep as D


def parseH(Hs):
    return [[(F(Hs[i][j][0]), F(Hs[i][j][1])) for j in range(3)] for i in range(3)]


def main():
    certs = json.load(open(os.path.join(HERE, 'cert_all_out.json')))
    out = []
    for o in certs:
        orb = o['idx']
        dead = {tuple(r['word']) for r in o['words']}
        union = set()
        mut_total = mut_rej = 0
        for r in o['words']:
            if not r['exact_verified']:
                continue
            H = parseH(r['H'])
            for w in itertools.product(range(3), repeat=5):
                ok, _ = D.exact_check(H, D.word_data(orb, w))
                if ok:
                    union.add(w)
            wd = D.word_data(orb, r['word'])
            tr = H[0][0][0] + H[1][1][0] + H[2][2][0]
            c = -tr / 3 + F(1, 3000)
            H1 = [[(H[i][j][0] + (c if i == j else 0), H[i][j][1]) for j in range(3)] for i in range(3)]
            H2 = [row[:] for row in H]
            H2[0][1] = (H[0][1][0] * 10, H[0][1][1] * 10)
            H2[1][0] = D.qconj(H2[0][1])
            H3 = [row[:] for row in H]
            H3[2][2] = (-H[2][2][0], F(0))
            for Hm in (H1, H2, H3):
                mut_total += 1
                ok, _ = D.exact_check(Hm, wd)
                if not ok:
                    mut_rej += 1
        out.append({'idx': orb, 'n_dead_scs': len(dead), 'n_words_certified_by_some_cert': len(union),
                    'certified_subset_of_scs_dead': union <= dead, 'certified_equals_scs_dead': union == dead,
                    'mutants': mut_total, 'mutants_rejected': mut_rej})
        print(out[-1], flush=True)
    json.dump(out, open(os.path.join(HERE, 'negctrl_out.json'), 'w'), indent=1)


if __name__ == '__main__':
    main()
