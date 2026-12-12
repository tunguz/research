#!/usr/bin/env python3
"""Replays test_checker_negative.py's 723 mutations (same RNG, same order) and records WHY each
one is rejected (exception type and the checker's message), to see whether rejections come from
the checker's logical checks (Fail) or from incidental exceptions (KeyError, IndexError, ...).
Standard library only.  usage: python3 -B mutation_reasons.py
"""
import collections
import json
import os
import random
import re
import sys

CERTIFY = os.path.abspath(os.path.join(os.path.dirname(os.path.abspath(__file__)),
                                       '..', '..', '..', 'exact', 'certify'))
sys.path.insert(0, CERTIFY)
import check_certificates as C  # noqa: E402
import test_checker_negative as T  # noqa: E402


def main():
    rng = random.Random(1)
    d = os.path.join(CERTIFY, 'certificates')
    files = sorted(f for f in os.listdir(d) if f.endswith('.json'))
    by_cat = collections.defaultdict(collections.Counter)
    accepted = []
    total = 0
    for fn in files:
        cert = json.load(open(os.path.join(d, fn)))
        C.check_certificate(cert)
        for name, mut in T.mutations(cert, rng):
            total += 1
            try:
                C.check_certificate(mut)
                accepted.append((fn, name))
                by_cat[name]['ACCEPTED'] += 1
            except C.Fail as ex:
                msg = re.sub(r'\d+', 'N', str(ex))
                msg = re.sub(r'\(N, N\)', '(v)', msg)
                by_cat[name]['Fail: ' + msg] += 1
            except Exception as ex:  # noqa: BLE001
                by_cat[name][type(ex).__name__ + ': ' + re.sub(r'\d+', 'N', str(ex))[:60]] += 1
    out = {'certificates': len(files), 'mutations': total, 'accepted': accepted,
           'by_category': {k: dict(v) for k, v in by_cat.items()},
           'per_category_count': {k: sum(v.values()) for k, v in by_cat.items()}}
    print(json.dumps(out, indent=1))


if __name__ == '__main__':
    main()
