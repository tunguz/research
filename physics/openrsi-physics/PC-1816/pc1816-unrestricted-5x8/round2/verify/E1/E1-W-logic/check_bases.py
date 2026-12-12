#!/usr/bin/env python3
"""Check that the bases listed in cert_W.json / cert_member.json are the E57
library bases [10,11,12,14,16,19] of ROOT/search/library_sweep.py (as sets of
rays up to phase; also test the complex-conjugate reading)."""
import json
import os
import sys

import numpy as np

ROOT = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8'
E1 = os.path.join(ROOT, 'round2', 'e57', 'unresolved')
sys.path.insert(0, os.path.join(ROOT, 'search'))
import library_sweep as LS  # noqa: E402

LS.init('e57')
print('e57 library: %d rays, %d bases' % (len(LS.RAYS), len(LS.BASES)))
idx = [10, 11, 12, 14, 16, 19]
lib_bases = [[np.asarray(LS.RAYS[i]) for i in LS.BASES[b]] for b in idx]

zeta = np.exp(1j * np.pi / 3)


def rays_from_exp(B):
    return [np.array([zeta ** k for k in r]) / np.sqrt(3) for r in B]


def same_ray(u, v):
    u = u / np.linalg.norm(u)
    v = v / np.linalg.norm(v)
    return abs(abs(np.vdot(u, v)) - 1) < 1e-9


out = {}
for name in ['cert_W.json', 'cert_member.json', 'cert_P435.json']:
    d = json.load(open(os.path.join(E1, name)))
    cert_bases = [rays_from_exp(B) for B in d['bases']]
    res = {}
    for label, f in [('as_listed', lambda v: v), ('conjugated', np.conj)]:
        ok_basis = []
        for x in range(6):
            # basis x of the cert must equal library basis idx[x] as an unordered set of rays
            cb = [f(v) for v in cert_bases[x]]
            lb = lib_bases[x]
            match = all(any(same_ray(c, l) for l in lb) for c in cb) and \
                all(any(same_ray(c, l) for c in cb) for l in lb)
            ok_basis.append(bool(match))
        res[label] = ok_basis
    out[name] = {'bases_exp': d['bases'], 'basis_library_indices': d.get('basis_library_indices'),
                 'match_library_bases_in_order': res}
    print(name, 'library indices field:', d.get('basis_library_indices'), res)

# Also show the library basis vectors (normalised so first nonzero entry is real positive)
lib_print = []
for x, B in enumerate(lib_bases):
    rows = []
    for v in B:
        k = next(i for i in range(3) if abs(v[i]) > 1e-9)
        v = v * abs(v[k]) / v[k]
        rows.append([round(float(np.angle(z) / (np.pi / 3))) % 6 if abs(z) > 1e-9 else None for z in v])
    lib_print.append(rows)
print('library bases as sixth-root exponents (first entry normalised):', lib_print)
out['library_bases_exp'] = lib_print
json.dump(out, open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'check_bases.json'), 'w'), indent=1)
