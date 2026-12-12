#!/usr/bin/env python3
"""Regenerate the track's 723 mutations (same generator and seed, imported read-only from
test_checker_negative.py) and run the INDEPENDENT checker on them.  Reports how many the
independent checker accepts (expected 0)."""
import json
import os
import random
import sys

sys.dont_write_bytecode = True
HERE = os.path.dirname(os.path.abspath(__file__))
CERT = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/attack/exact/certify'
sys.path.insert(0, HERE)
import indep_checker as IC  # noqa: E402

sys.path.insert(1, CERT)
import test_checker_negative as TN  # noqa: E402


def main():
    rng = random.Random(1)
    d = os.path.join(CERT, 'certificates')
    files = sorted(f for f in os.listdir(d) if f.endswith('.json'))
    total = 0
    acc = []
    names = {}
    for fn in files:
        cert = json.load(open(os.path.join(d, fn)))
        IC.check(cert)
        for name, mut in TN.mutations(cert, rng):
            total += 1
            names[name] = names.get(name, 0) + 1
            try:
                IC.check(mut)
                acc.append((fn, name))
            except Exception:
                pass
    res = {'certificates': len(files), 'mutations': total, 'by_type': names, 'accepted_by_indep': acc}
    json.dump(res, open(os.path.join(HERE, 'track_mutations_vs_indep.json'), 'w'), indent=1)
    print(json.dumps(res))


if __name__ == '__main__':
    main()
