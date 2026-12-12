#!/usr/bin/env python3
"""check_certificates.py with the missing input validation added (standard library only):
every monomial read by P_load must be a length-9 list of nonnegative ints.  Wraps the original
module (monkeypatches C.P_load), then runs its main() on the given arguments.
usage: python3 -B check_strict.py [CERT_DIR_OR_FILES ...] [--cores TAG=STATE_JSON ...]
"""
import os
import sys

CERTIFY = os.path.abspath(os.path.join(os.path.dirname(os.path.abspath(__file__)),
                                       '..', '..', '..', 'exact', 'certify'))
sys.path.insert(0, CERTIFY)
import check_certificates as C  # noqa: E402

_orig = C.P_load


def P_load_strict(lst):
    for item in lst:
        m = item[0]
        if not (isinstance(m, list) and len(m) == C.NV and all(type(e) is int and e >= 0 for e in m)):
            raise C.Fail(f'malformed monomial {m!r} (need {C.NV} nonnegative integer exponents)')
    return _orig(lst)


C.P_load = P_load_strict

if __name__ == '__main__':
    sys.exit(C.main(sys.argv[1:]))
