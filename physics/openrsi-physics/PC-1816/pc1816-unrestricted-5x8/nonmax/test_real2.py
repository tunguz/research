#!/usr/bin/env python3
"""Sanity checks for the parallel realizer on known patterns."""
import time
from multiprocessing import Pool

import real3 as R2

CASES = [
    ('8-edge core (expect no)', [((0, 1), (1, 1)), ((0, 1), (2, 1)), ((0, 2), (2, 0)), ((0, 2), (2, 1)),
                                 ((1, 0), (2, 0)), ((1, 0), (2, 2)), ((1, 1), (2, 1)), ((1, 1), (2, 2))], 3),
    ('perfect matching (expect yes)', [((0, 0), (1, 0)), ((0, 1), (1, 1)), ((0, 2), (1, 2))], 2),
    ('5-edge path (expect yes)', [((0, 0), (1, 0)), ((0, 0), (1, 1)), ((0, 1), (1, 2)), ((0, 2), (1, 1)),
                                  ((0, 2), (1, 2))], 2),
    ('triangle (expect yes)', [((0, 0), (1, 0)), ((1, 0), (2, 0)), ((0, 0), (2, 0))], 3),
]

if __name__ == '__main__':
    with Pool(32) as pool:
        for name, E, P in CASES:
            t = time.time()
            ok, c, z = R2.test(E, P, pool, 32)
            print(f'{name}: realizable={ok} residual^2={c:.2e} ({time.time()-t:.1f}s)', flush=True)
