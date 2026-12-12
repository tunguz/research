#!/usr/bin/env python3
"""anystate_certs.py with a finer rounding (DEN = 1e11, DELTA = 1e-8) and a
smaller margin threshold (1e-6), for pairs whose SDP margin t was below the
default 1e-4.  Same certificate format; verify with verify_anystate.py.
Usage: anystate_certs_fine.py OUT.jsonl CLIQUE_SOURCE.jsonl I,J,K,..."""
import json
import sys
from fractions import Fraction as F

import anystate_certs as AC

AC.DEN = 10 ** 11
AC.DELTA = F(1, 10 ** 8)
_src = open(AC.__file__).read()


def main():
    out, src, target = sys.argv[1], sys.argv[2], tuple(int(t) for t in sys.argv[3].split(','))
    clique = None
    for l in open(src):
        r = json.loads(l)
        if tuple(r['idx']) == target:
            clique = r['clique_on_W'][:7]
    # patch the margin threshold used inside job()
    import types
    code = AC.job.__code__
    AC.job = types.FunctionType(code.replace(co_consts=tuple(1e-6 if (isinstance(c, float) and c == 1e-4) else c
                                                             for c in code.co_consts)), AC.job.__globals__)
    r = AC.job(('e57', target, clique))
    with open(out, 'a') as f:
        f.write(json.dumps(r) + '\n')
    print(target, r.get('all_pairs_certified'), [round(p.get('t', -1), 6) for p in r.get('pairs', [])],
          [p.get('why') for p in r.get('pairs', []) if not p.get('exact_ok')], (r.get('err') or '')[:300])


if __name__ == '__main__':
    main()
