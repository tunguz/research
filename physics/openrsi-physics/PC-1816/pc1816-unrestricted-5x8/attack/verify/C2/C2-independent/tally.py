#!/usr/bin/env python3
"""Re-parse the certificates written by own_certs.py (strings -> exact Q(sqrt d)),
re-verify each one exactly on freshly rebuilt rays, and tally coverage
against the claimed configuration lists.  Writes verify_summary.json."""
import json
import os
import sys
from collections import Counter
from fractions import Fraction as Fr

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.abspath(os.path.join(HERE, '..', '..', '..', '..'))
RES = os.path.join(ROOT, 'attack', 'povm', 'survivors', 'results')
sys.path.insert(0, HERE)
from exactlib import Lib, Q, check_cert   # noqa: E402


def recheck(path, libs):
    rows = [json.loads(l) for l in open(path) if l.strip()]
    res = []
    for r in rows:
        L = libs[r['lib']]
        if r['word'] is None:
            res.append((r, False, 'no certificate'))
            continue
        Hs = r['certificate']['H']
        H = [[Q(Fr(Hs[i][j][0]), Fr(Hs[i][j][1]), L.d) for j in range(3)] for i in range(3)]
        rays = [L.rays[L.bases[b][k]] for b, k in zip(r['idx'], r['word'])]
        ok, info = check_cert(H, rays, L.d)
        res.append((r, ok, str(info)))
    return res


def main():
    libs = {n: Lib(n) for n in ('e57', 'gauss2', 'real2')}
    claimed6 = sorted(tuple(int(t) for t in s.split(',')) for s in open(os.path.join(RES, 'dead_list.txt')).read().split())
    claimed5 = sorted((j[0], tuple(j[1])) for j in json.load(open(os.path.join(RES, 'jobs_exact_dead5.json'))))
    out = {}
    for mode in ('hint', 'nohint'):
        p = os.path.join(HERE, 'own_certs_%s.jsonl' % mode)
        if not os.path.exists(p):
            continue
        res = recheck(p, libs)
        ok6 = sorted(tuple(r['idx']) for r, ok, _ in res if ok and len(r['idx']) == 6)
        ok5 = sorted((r['lib'], tuple(r['idx'])) for r, ok, _ in res if ok and len(r['idx']) == 5)
        out[mode] = {
            'records': len(res),
            'exact_ok': sum(ok for _, ok, _ in res),
            'six_basis_ok': len(ok6),
            'six_basis_covers_claimed27': set(claimed6) <= set(ok6),
            'five_basis_ok': len(ok5),
            'five_basis_ok_by_lib': dict(Counter(l for l, _ in ok5)),
            'five_basis_all_in_claim_list': set(ok5) <= set(claimed5),
            'five_basis_covers_claimed1923': set(claimed5) <= set(ok5),
            'word_equal_to_track_word': sum(1 for r, ok, _ in res if ok and r.get('same_as_hint')),
            'word_differs_from_track_word': sum(1 for r, ok, _ in res if ok and not r.get('same_as_hint')),
            'failures': [(r['lib'], r['idx'], why) for r, ok, why in res if not ok],
            'max_words_tried': max((r['words_tried'] for r, _, _ in res), default=0),
            'min_abs_trace_ratio': min((abs(float(Fr(r['certificate']['trace']))) for r, ok, _ in res if ok), default=None),
            'min_sdp_t': max((r['certificate']['sdp_t'] for r, ok, _ in res if ok), default=None),
        }
        print(mode, json.dumps(out[mode], default=str)[:1500], flush=True)
    tc = json.load(open(os.path.join(HERE, 'track_cert_check.json')))
    out['track_certificates_rechecked'] = {
        'libraries': tc['libraries'],
        'six_basis': {k: tc['six_basis'][k] for k in ('dead_list_len', 'records', 'dead_list_equals_records', 'certified_ok')},
        'five_basis': {k: tc['five_basis'][k] for k in ('jobs', 'records', 'jobs_equal_records', 'distinct_records', 'by_lib',
                                                        'certified_ok', 'certified_ok_by_lib')},
        'orbits': tc['orbits'],
    }
    json.dump(out, open(os.path.join(HERE, 'verify_summary.json'), 'w'), indent=1, default=str)
    print('wrote verify_summary.json')


if __name__ == '__main__':
    main()
