#!/usr/bin/env python3
"""Verifier C4-logic: same comparison as enc_vs_config_p3.py, but for the TRACK's CNF (cmodel.build at
P = 3, B = 200, word_selectors=True) with the rule clauses (R*, Q*) removed, i.e. only the coverage part
(S, G, D, W).  The track's own enc_test was run for P = 4, 5 only."""
import itertools
import json
import os
import random
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import enc_vs_config_p3 as T  # noqa: E402
M = T.M

from pysat.solvers import Solver  # noqa: E402

P = 3
V = T.V


def main():
    n = int(sys.argv[1]) if len(sys.argv) > 1 else 400
    rng = random.Random(777)
    cls, pool, info = M.build(P, 200, coinc=True, tri_extra=True, general_t3=True, word_selectors=True)
    keep = [c for c, tg in zip(cls, info['tags']) if tg in ('S', 'G', 'D', 'W', 'CARD')]
    cross = info['cross']
    st = {'samples': n, 'word_tests': 0, 'complete_fail': 0, 'sound_fail': 0, 'covered_words': 0,
          'kept_clauses': len(keep), 'fails': []}
    with Solver(name='cadical195', bootstrap_with=keep) as s:
        for k in range(n):
            E, C = T.random_config(rng)
            Es, Cs = set(E), set(C)
            assum = [pool.id(('e',) + p) if p in Es else -pool.id(('e',) + p) for p in cross]
            assum += [pool.id(('c',) + p) if p in Cs else -pool.id(('c',) + p) for p in cross]
            cov = T.config_covered(E, C)
            st['covered_words'] += len(cov)
            for t in itertools.product(range(3), repeat=P):
                ok = s.solve(assumptions=assum + [pool.id(('req', t))])
                st['word_tests'] += 1
                if (t in cov) and not ok:
                    st['complete_fail'] += 1
                    if len(st['fails']) < 20:
                        st['fails'].append({'kind': 'complete', 'E': E, 'C': C, 'word': t})
                if ok and (t not in cov):
                    st['sound_fail'] += 1
                    if len(st['fails']) < 20:
                        st['fails'].append({'kind': 'sound', 'E': E, 'C': C, 'word': t})
    json.dump(st, open(os.path.join(HERE, 'track_enc_vs_config_p3.json'), 'w'), indent=1, default=list)
    print(json.dumps({k: v for k, v in st.items() if k != 'fails'}))


if __name__ == '__main__':
    main()
