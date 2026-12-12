#!/usr/bin/env python3
"""Fractional Bob-setting lower bound over ALL Bob POVMs for realized configurations.

Input: JSON list with 'U_re', 'U_im' (Alice bases, columns = vectors) and 'g'
(diagonal of G).  Output: for each, the column-generation value at that state
(a valid lower bound on the number of Bob settings for that Alice
configuration and that state; 'done' = pricing proved optimality).
"""
import json
import sys
import time
import warnings
from multiprocessing import Pool

import numpy as np


def job(item):
    warnings.filterwarnings('ignore')
    import bridge
    U = np.array(item['U_re']) + 1j * np.array(item['U_im'])
    g = np.array(item['g'])
    t0 = time.time()
    try:
        tstar, done = bridge.fractional_cover(U, g, node_limit=200_000)
    except Exception as e:  # noqa: BLE001
        return item.get('seed'), None, False, repr(e)[:80], 0
    return item.get('seed'), float(tstar), bool(done), '', time.time() - t0


if __name__ == '__main__':
    items = json.load(open(sys.argv[1]))
    workers = int(sys.argv[2]) if len(sys.argv) > 2 else 12
    res = []
    with Pool(workers) as pool:
        for seed, t, done, err, dt in pool.imap_unordered(job, items):
            res.append((seed, t, done))
            print(f'seed {seed}: fractional POVM cover {t} (optimal {done}) {err} [{dt:.0f}s]', flush=True)
    vals = [t for _, t, _ in res if t is not None]
    print('min over configurations:', min(vals) if vals else None)
