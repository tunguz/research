#!/usr/bin/env python3
"""Are the four-basis subsets that survive w4_subsets.py complete sets of mutually unbiased bases?
Usage: check_mub.py LIB [LIB ...]      reads results/w4_<LIB>.jsonl.   NUMERICAL (tolerance 1e-9)."""
import common
import itertools
import json
import os
import sys

import numpy as np
import core

for lib in sys.argv[1:]:
    recs = [json.loads(l) for l in open(os.path.join(common.RES, 'w4_%s.jsonl' % lib))]
    nm, other = 0, []
    for r in recs:
        B = []
        for b in core.alice_from(lib, r['idx']):
            M = np.array(b, dtype=complex).T
            B.append(M / np.linalg.norm(M, axis=0))
        dev = max(abs(abs(B[i].conj().T @ B[j]) ** 2 - 1 / 3).max() for i, j in itertools.combinations(range(4), 2))
        if dev < 1e-9:
            nm += 1
        else:
            other.append((r['idx'], r['status'], r.get('tmax'), round(float(dev), 4)))
    print(lib, 'survivors', len(recs), 'of which complete MUB sets', nm, 'others', other)
