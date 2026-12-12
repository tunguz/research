#!/usr/bin/env python3
"""Re-run of wset7 with a stricter violation tolerance (TOL_DEAD = 1e-11
instead of 1e-7) for configurations whose W extents came out at the 1e-5
level (tangential contact makes violations quadratic in the distance, so
the default tolerance can admit points at distance ~1e-5 - 1e-4).
Usage: wset7_strict.py JOBS.json OUT.jsonl"""
import json
import sys
import time

import wset7

wset7.TOL_DEAD = 1e-11


def main():
    jobs = [(l, tuple(i)) for l, i in json.load(open(sys.argv[1]))]
    with open(sys.argv[2], 'a') as f:
        for lib, idx in jobs:
            t = time.time()
            r = wset7.run(lib, idx)
            r['tol_dead'] = wset7.TOL_DEAD
            r['time'] = time.time() - t
            f.write(json.dumps(r) + '\n'); f.flush()
            print(idx, 'max_ext %.3g' % r['max_ext'], 'larger', r['W_larger_than_I3'], 'isI3', r['W_is_I3'],
                  [round(d['ext'], 8) for d in r['directions']], flush=True)


if __name__ == '__main__':
    main()
