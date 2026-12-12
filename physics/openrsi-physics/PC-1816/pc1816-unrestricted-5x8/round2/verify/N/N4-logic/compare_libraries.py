#!/usr/bin/env python3
"""Check that verify_wempty.py's exact library reconstruction has the same ray
and basis order as search/library_sweep.py (used by round one and track N).
Writes compare_libraries.json in this folder."""
import json
import os
import sys

import numpy as np

ANY = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round2/anystate'
SEARCH = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/search'
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, ANY)
sys.path.insert(0, SEARCH)
sys.dont_write_bytecode = True

import verify_wempty as VW  # noqa: E402
import library_sweep as LS  # noqa: E402

OM = np.exp(2j * np.pi / 3)
Z = np.exp(1j * np.pi / 6)


def to_c(lib, x):
    if lib == 'e57':
        return float(x.p) + float(x.q) * OM
    if lib in ('gauss2', 'real2'):
        return float(x.p) + 1j * float(x.q)
    c = x.c
    return float(c[0]) + float(c[1]) * Z + float(c[2]) * Z ** 2 + float(c[3]) * Z ** 3


def main():
    out = {}
    for lib in ('e57', 'real2', 'gauss2', 'u12'):
        rays_x, bases_x = VW.library(lib)
        rays_n = LS.library(lib)
        bases_n = LS.bases_of(rays_n)
        rx = [np.array([to_c(lib, t) for t in r]) for r in rays_x]
        rx = [r / np.linalg.norm(r) for r in rx]
        same = len(rx) == len(rays_n) and all(abs(abs(np.vdot(a, b)) - 1) < 1e-9 for a, b in zip(rx, rays_n))
        out[lib] = {'n_rays_exact': len(rx), 'n_rays_float': len(rays_n), 'rays_same_order': bool(same),
                    'n_bases_exact': len(bases_x), 'n_bases_float': len(bases_n),
                    'bases_same_list': [tuple(b) for b in bases_x] == [tuple(b) for b in bases_n]}
        print(lib, out[lib], flush=True)
    json.dump(out, open(os.path.join(HERE, 'compare_libraries.json'), 'w'), indent=1)


if __name__ == '__main__':
    main()
