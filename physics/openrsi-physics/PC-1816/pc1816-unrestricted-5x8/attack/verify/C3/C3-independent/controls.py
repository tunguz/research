#!/usr/bin/env python3
"""Negative controls for verify_certs_indep.check_seed (own code).
1. Transplant: every 5-basis certificate is re-checked on the (1,2,2)/3 real
   analogue configuration (same index layout: std, then D*M columns), where W is
   NONEMPTY (a perfect game exists; SDP delta* ~ 0), so every transplanted
   certificate MUST be rejected; acceptance would expose an unsound checker.
2. Mutation: change one outcome index of one word (both alternatives), for every
   word/setting of every certificate; report the rejection rate (not required
   to be 100%, informative only).
"""
import json
import os
import sys
from itertools import product

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from verify_certs_indep import check_seed, FAM  # noqa: E402


def layout(M):
    bases = [[[1, 0, 0], [0, 1, 0], [0, 0, 1]]]
    for s, t in product((1, -1), repeat=2):
        D = (1, s, t)
        bases.append([[D[i] * M[i][j] for i in range(3)] for j in range(3)])
    return bases


def main():
    seeds = json.load(open(FAM + 'seeds_real120.json'))
    certs = json.load(open(FAM + 'wcert_cfg_real_S5_W.json'))
    M3 = seeds[0]['int_matrix']
    assert seeds[0]['n'] == 3
    tr_total = tr_acc = 0
    reasons = {}
    for name, c in certs.items():
        if len(c['int_bases']) != 5:
            continue
        c2 = dict(c)
        c2['int_bases'] = layout(M3)
        ok, info = check_seed(M3, 3, c2)
        tr_total += 1
        tr_acc += ok
        key = info.split(' word')[0] if isinstance(info, str) else 'accepted'
        reasons[key] = reasons.get(key, 0) + 1
    print('transplant onto (1,2,2)/3 analogue: accepted %d of %d; reasons %s' % (tr_acc, tr_total, reasons))
    mut_total = mut_rej = 0
    for name, c in sorted(certs.items()):
        idx = int(name.split('_')[1].split(':')[0])
        M, n = seeds[idx]['int_matrix'], seeds[idx]['n']
        for j, w in enumerate(c['words']):
            for x in range(len(w)):
                for o in range(3):
                    if o == w[x]:
                        continue
                    w2 = list(w)
                    w2[x] = o
                    c2 = dict(c)
                    c2['words'] = c['words'][:j] + [w2] + c['words'][j + 1:]
                    ok, _ = check_seed(M, n, c2)
                    mut_total += 1
                    mut_rej += (not ok)
    print('single-index mutations rejected: %d of %d (%.1f%%)' % (mut_rej, mut_total, 100.0 * mut_rej / mut_total))
    json.dump({'transplant_accepted': tr_acc, 'transplant_total': tr_total, 'transplant_reasons': reasons,
               'mutations_rejected': mut_rej, 'mutations_total': mut_total},
              open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'controls_result.json'), 'w'), indent=1)


if __name__ == '__main__':
    main()
