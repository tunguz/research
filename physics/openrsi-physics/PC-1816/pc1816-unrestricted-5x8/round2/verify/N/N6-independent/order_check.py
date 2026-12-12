#!/usr/bin/env python3
"""Consistency: the exact library of exact_check.py and the floating-point library
of w_check.py/cover_check.py give the same ray and basis order."""
import json, sys
import numpy as np
sys.path.insert(0, __file__.rsplit('/', 1)[0])
import exact_check as X
import cover_check as CC
er, eb = X.build_library()
nr, nb = CC.library()
s3 = np.sqrt(3)
def tocomplex(z):
    return (z[0] + 1j * s3 * z[1]) / 2.0
ok_r = all(abs(abs(np.vdot(nr[i], np.array([tocomplex(c) for c in er[i]]) / np.linalg.norm([tocomplex(c) for c in er[i]]))) - 1) < 1e-12 for i in range(len(er)))
out = {'n_rays_equal': len(er) == len(nr), 'rays_same_order': bool(ok_r), 'bases_same_order': [tuple(b) for b in eb] == [tuple(b) for b in nb]}
print(out)
json.dump(out, open(sys.argv[1], 'w'))
