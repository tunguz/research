#!/usr/bin/env python3
"""Exact-realization soundness test for the extended closure (ROOT + VAND rules).

Same random exact rational configurations as soundness_test.py; checks that ClosureExt never
reports a contradiction on a realizable graph and that every derived fact holds exactly.
Usage: python -B soundness_ext.py N SEED
"""
import json
import os
import random
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
sys.dont_write_bytecode = True
sys.path.insert(0, HERE)
from soundness_test import build, check_model, dot, parallel, holds  # noqa: E402
from mp_engine_ext import ClosureExt  # noqa: E402


def main():
    N, seed = int(sys.argv[1]), int(sys.argv[2])
    rng = random.Random(seed)
    Ks = [(1, 1, 1), (1, 1, 4), (1, 4, 4), (1, 2, 3), (1, 4, 9), (2, 3, 5), (1, 1, 2), (1, 3, 3), (4, 1, 9)]
    st = {'configs': 0, 'distinct_configs': 0, 'contra': 0, 'false_fact': 0, 'ROOT_facts': 0, 'VAND_facts': 0}
    fails = []
    t = time.time()
    for it in range(N):
        K = rng.choice(Ks)
        vecs = build(rng, K, 5, rng.random() < 0.3)
        check_model(K, vecs)
        n = len(vecs)
        edges = [[[a // 3, a % 3], [b // 3, b % 3]] for a in range(n) for b in range(a + 1, n)
                 if a // 3 != b // 3 and dot(vecs[a], vecs[b]) == 0]
        distinct = all(not parallel(vecs[a], vecs[b]) for a in range(n) for b in range(a + 1, n))
        st['configs'] += 1
        st['distinct_configs'] += distinct
        for mode in ([False, True] if distinct else [False]):
            C = ClosureExt(5, edges, 6, mode, stop_at_contradiction=False)
            C.run(max_rounds=60)
            if C.contra is not None:
                st['contra'] += 1
                fails.append({'it': it, 'mode': mode, 'K': K, 'edges': edges})
            bad = [F for F in C.facts if not holds(K, vecs, F)]
            if bad:
                st['false_fact'] += 1
                fails.append({'it': it, 'mode': mode, 'K': K, 'bad': [dict(F, prem=list(F['prem'])) for F in bad[:3]]})
            st['ROOT_facts'] += sum(F['rule'] == 'ROOT' for F in C.facts)
            st['VAND_facts'] += sum(F['rule'] == 'VAND' for F in C.facts)
    st['elapsed_s'] = time.time() - t
    json.dump({'N': N, 'seed': seed, 'stats': st, 'fails': fails[:20]},
              open(os.path.join(HERE, 'results', 'soundness_ext_seed%d.json' % seed), 'w'), indent=1)
    print(json.dumps(st, indent=1))


if __name__ == '__main__':
    main()
