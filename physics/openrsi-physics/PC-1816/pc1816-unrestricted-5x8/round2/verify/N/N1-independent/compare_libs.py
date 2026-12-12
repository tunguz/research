#!/usr/bin/env python3
"""Compare my exact library rebuild (indep_check.build_library) with round one's
float library (search/library_sweep.library / bases_of): same ray order (up to
scalar), same bases list."""
import json
import os
import sys

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import indep_check as ic

SEARCH = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/search'
sys.path.insert(0, SEARCH)
import library_sweep as ls  # round one code (read-only use: produces float rays)

S3 = np.sqrt(3.0)


def to_c(x):
    p, q, r, s = x
    return (p + q * S3) + 1j * (r + s * S3)


out = {}
for name in ('e57', 'u12', 'gauss2', 'real2'):
    fr = ls.library(name)
    fb = ls.bases_of(fr)
    er, eb = ic.build_library(name)
    ok_n = len(fr) == len(er)
    worst = 0.0
    for a, b in zip(fr, er):
        bv = np.array([to_c(x) for x in b])
        bv = bv / np.linalg.norm(bv)
        worst = max(worst, abs(abs(np.vdot(a, bv)) - 1))
    same_bases = [tuple(x) for x in fb] == [tuple(x) for x in eb]
    out[name] = {'float_rays': len(fr), 'exact_rays': len(er), 'float_bases': len(fb),
                 'exact_bases': len(eb), 'max_ray_mismatch': worst, 'same_bases': same_bases}
    print(name, out[name], flush=True)
json.dump(out, open(os.path.join(HERE, 'compare_libs.json'), 'w'), indent=1)
