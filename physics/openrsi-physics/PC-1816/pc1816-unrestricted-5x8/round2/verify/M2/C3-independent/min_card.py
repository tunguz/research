#!/usr/bin/env python3
"""Is the listed (deletion-minimal) non-coincidence set also of MINIMUM size for my closure (L=4)?
For each certified core with |N'| >= 2: try every single cross pair; if none works and |N'| >= 3,
try every pair of cross pairs (90 choose 2 = 4005).  Triples are not tried (logged cap).
Single process.  usage: min_card.py OUT.json"""
import itertools
import json
import os
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import indep_check as IC   # noqa: E402
import my_closure as MC    # noqa: E402


def main():
    out = sys.argv[1]
    L = 4
    rows = IC.load_cores()
    ck = json.load(open(os.path.join(HERE, 'indep_check_results.json')))['cert_keys']
    cross = MC.cross_pairs(5)
    res = {'L': L, 'cap': 'singles for |N|>=2, pairs for |N|>=3, no triples', 'cores': {}}
    t0 = time.time()
    for t, k, E in rows:
        key = f'{t}:{k}'
        if key not in ck or len(ck[key][1]) < 2:
            continue
        nl = len(ck[key][1])
        El = [tuple(sorted(e)) for e in E]
        best = None
        for p in cross:
            if MC.closure(5, El, [p], L)['contra']:
                best = 1
                break
        if best is None and nl >= 3:
            for p, q in itertools.combinations(cross, 2):
                if MC.closure(5, El, [p, q], L)['contra']:
                    best = 2
                    break
        res['cores'][key] = {'listed': nl, 'smaller_found': best}
        if len(res['cores']) % 10 == 0:
            print(f'[{time.time()-t0:6.0f}s] {len(res["cores"])} cores', flush=True)
            json.dump(res, open(out, 'w'))
    c = res['cores']
    res['summary'] = {'tested': len(c),
                      'listed_not_minimum': sum(1 for v in c.values() if v['smaller_found'] is not None and v['smaller_found'] < v['listed']),
                      'examples': [(kk, v) for kk, v in c.items() if v['smaller_found'] is not None][:20],
                      'seconds': round(time.time() - t0, 1)}
    json.dump(res, open(out, 'w'), indent=1)
    print(json.dumps(res['summary'], indent=1), flush=True)


if __name__ == '__main__':
    main()
