#!/usr/bin/env python3
"""Extra negative controls not covered by test_checker_negative.py (standard library only):
the saved-core matching path of check_certificates.py, which the 723 mutations never exercise
(they call check_certificate without cores, and the edge-removal mutation pops 'source').
  (a) core_index shifted to another core of the same tag  -> must be rejected with --cores
  (b) one extra edge added to the certificate (source kept) -> must be rejected with --cores
  (c) 'source' removed -> accepted (matching is skipped: documents that matching is opt-in)
usage: python3 -B extra_negative.py
"""
import copy
import json
import os
import sys

CERTIFY = os.path.abspath(os.path.join(os.path.dirname(os.path.abspath(__file__)),
                                       '..', '..', '..', 'exact', 'certify'))
sys.path.insert(0, CERTIFY)
import check_certificates as C  # noqa: E402

STATES = {'P4': os.path.join(CERTIFY, '..', '..', '..', 'nonmax', 'results', 'cegar_P4B11_state.json'),
          'P5': os.path.join(CERTIFY, '..', '..', '..', 'nonmax', 'results', 'cegar_B8_state.json'),
          'X4': os.path.join(CERTIFY, 'exact_cegar_X4_state.json'),
          'X5': os.path.join(CERTIFY, 'exact_cegar_X5_state.json')}


def ok(cert, cores):
    try:
        C.check_certificate(cert, cores)
        return True
    except Exception:  # noqa: BLE001
        return False


def main():
    cores = {t: json.load(open(p))['cores'] for t, p in STATES.items()}
    d = os.path.join(CERTIFY, 'certificates')
    res = {'a_shifted_index_accepted': [], 'b_extra_edge_accepted': [], 'c_no_source_accepted': 0, 'n': 0}
    for fn in sorted(f for f in os.listdir(d) if f.endswith('.json')):
        cert = json.load(open(os.path.join(d, fn)))
        res['n'] += 1
        tag, k = cert['source']['tag'], cert['source']['core_index']
        a = copy.deepcopy(cert)
        a['source']['core_index'] = (k + 1) % len(cores[tag])
        if ok(a, cores):
            res['a_shifted_index_accepted'].append(fn)
        b = copy.deepcopy(cert)
        have = {frozenset((tuple(u), tuple(v))) for u, v in b['edges']}
        extra = next([[x, i], [y, j]] for x in range(b['P']) for y in range(x + 1, b['P'])
                     for i in range(3) for j in range(3)
                     if frozenset(((x, i), (y, j))) not in have)
        b['edges'].append(extra)
        if ok(b, cores):
            res['b_extra_edge_accepted'].append(fn)
        c = copy.deepcopy(cert)
        c.pop('source')
        res['c_no_source_accepted'] += ok(c, cores)
    print(json.dumps(res, indent=1))


if __name__ == '__main__':
    main()
