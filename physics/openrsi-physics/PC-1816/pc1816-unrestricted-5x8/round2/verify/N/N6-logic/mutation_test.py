#!/usr/bin/env python3
"""Mutation test for indep_exact_check.py: corrupted certificates must be
rejected (shows the checker is not vacuous).  Mutations on the first 20
certificates: (1) drop the last word/H pair; (2) add +1/10 * I to H_1 (may or
may not break (b)); (3) negate H_1; (4) apply the certificate to a different
orbit (one classified W nonempty); (5) change one outcome of word 1.
Writes mutation_test.json."""
import copy
import json
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import indep_exact_check as X  # noqa: E402

ANY = X.ANY


def check_one(c, idx_override=None):
    idx = tuple(idx_override or c['idx'])
    alice = X.core.alice_from('e57', list(idx))
    rays = [[X.exact_ray(a) for a in B] for B in alice]
    S = [[X.E(0) for _ in range(3)] for _ in range(3)]
    for w, Hs in zip(c['words'], c['H']):
        H = [[X.E(p, q) for p, q in row] for row in Hs]
        for i in range(3):
            for j in range(3):
                if not (H[i][j] - H[j][i].cj()).z():
                    return False
                S[i][j] = S[i][j] - H[i][j]
        for x in range(7):
            P = X.proj(rays[x][w[x]])
            M = X.matmul(X.matmul(P, H), P)
            if not all(m.real() and m.a >= 0 for m in X.principal_minors(M)):
                return False
    return all(m.real() and m.a > 0 for m in X.principal_minors(S))


def main():
    data = json.load(open(os.path.join(ANY, 'results', 'wcerts_e57_seven.json')))['certificates']
    nonempty = [json.loads(l)['idx'] for l in open(os.path.join(ANY, 'results', 'classify_e57_seven.jsonl'))
                if json.loads(l)['W'] != 'empty']
    out = {'original_accepted': 0, 'drop_last_rejected': 0, 'plus_tenth_I_rejected': 0, 'negate_H1_rejected': 0,
           'other_orbit_rejected': 0, 'flip_outcome_rejected': 0, 'n': 0}
    for k, c in enumerate(data[:20]):
        out['n'] += 1
        out['original_accepted'] += check_one(c)
        c1 = copy.deepcopy(c)
        c1['words'] = c1['words'][:-1]
        c1['H'] = c1['H'][:-1]
        out['drop_last_rejected'] += not check_one(c1)
        c2 = copy.deepcopy(c)
        for i in range(3):
            p, q = c2['H'][0][i][i]
            c2['H'][0][i][i] = [str(X.F(p) + X.F(1, 10)), q]
        out['plus_tenth_I_rejected'] += not check_one(c2)
        c3 = copy.deepcopy(c)
        c3['H'][0] = [[[str(-X.F(p)), str(-X.F(q))] for p, q in row] for row in c3['H'][0]]
        out['negate_H1_rejected'] += not check_one(c3)
        out['other_orbit_rejected'] += not check_one(c, idx_override=nonempty[k % len(nonempty)])
        c5 = copy.deepcopy(c)
        w = list(c5['words'][0])
        w[0] = (w[0] + 1) % 3
        c5['words'][0] = w
        out['flip_outcome_rejected'] += not check_one(c5)
    print(json.dumps(out))
    json.dump(out, open(os.path.join(HERE, 'mutation_test.json'), 'w'), indent=1)


if __name__ == '__main__':
    main()
