#!/usr/bin/env python3
"""Check that library configurations e57 [0,10,13,18,21] and real2 [0,22,23,24,25]
are Cabello's five bases and the follow-up's real analogue (bases compared as sets of
rays up to phase; optionally after global complex conjugation).  NUMERICAL (float)."""
import itertools
import json
import os
import sys
import numpy as np
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from reprice_indep_soc import lib_rays, lib_bases  # noqa: E402


def same(a, b):
    return abs(abs(np.vdot(a, b)) - 1) < 1e-9


def match(A, B):
    """every basis of A equals (as a ray set) a distinct basis of B"""
    used = set()
    for BA in A:
        hit = None
        for j, BB in enumerate(B):
            if j in used:
                continue
            if all(any(same(a, b) for b in BB) for a in BA):
                hit = j
                break
        if hit is None:
            return False
        used.add(hit)
    return True


def nrm(v):
    v = np.asarray(v, dtype=complex)
    return v / np.linalg.norm(v)


w = np.exp(2j * np.pi / 3)
F = [nrm([1, w, w * w]), nrm([1, 1, 1]), nrm([w * w, w, 1])]


def flip(v, k):
    v = v.copy(); v[k] = -v[k]; return v


cab = [[nrm(e) for e in np.eye(3)], F, [flip(c, 2) for c in F], [flip(c, 1) for c in F], [flip(c, 0) for c in F]]
O = np.array([[1, 2, 2], [2, 1, -2], [2, -2, 1]]) / 3.0
real_an = [[nrm(e) for e in np.eye(3)]] + [[nrm(np.diag([1, s2, s3]) @ O[:, j]) for j in range(3)] for s2 in (1, -1) for s3 in (1, -1)]
out = {}
for lib, idx, ref, name in (('e57', [0, 10, 13, 18, 21], cab, 'cabello'), ('real2', [0, 22, 23, 24, 25], real_an, 'real_analogue')):
    rays = lib_rays(lib)
    bases = lib_bases(rays)
    al = [[rays[i] for i in bases[b]] for b in idx]
    direct = match(al, ref) and match(ref, al)
    conj = match([[np.conj(a) for a in B] for B in al], ref)
    out[name] = {'lib': lib, 'idx': idx, 'equal_as_ray_sets': bool(direct), 'equal_after_conjugation': bool(conj),
                 'orthonormal': bool(all(abs(np.vdot(a, b)) < 1e-12 for B in al for a, b in itertools.combinations(B, 2)))}
print(json.dumps(out, indent=1))
json.dump(out, open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'results', 'identity_check.json'), 'w'), indent=1)
