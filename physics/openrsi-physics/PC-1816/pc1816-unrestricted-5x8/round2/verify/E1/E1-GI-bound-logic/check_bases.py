#!/usr/bin/env python3
"""Check that the bases stored in the E1 certificate files are the E57 library
bases [10,11,12,14,16,19] of round one (search/library_sweep.py), as sets of
rays up to phase (and report whether complex conjugation is needed).
Read-only: imports library_sweep without writing bytecode."""
import sys
sys.dont_write_bytecode = True
import json
import os
import numpy as np

ROOT = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8'
sys.path.insert(0, os.path.join(ROOT, 'search'))
import library_sweep as LS  # noqa: E402

E1 = os.path.join(ROOT, 'round2/e57/unresolved')
OUT = os.path.dirname(os.path.abspath(__file__))


def same_ray(u, v):
    u = u / np.linalg.norm(u)
    v = v / np.linalg.norm(v)
    return abs(abs(np.vdot(u, v)) - 1) < 1e-9


def main():
    LS.init('e57')
    rays, bases = LS.RAYS, LS.BASES
    idx = [10, 11, 12, 14, 16, 19]
    lib = [[np.array(rays[i]) for i in bases[b]] for b in idx]
    zeta = np.exp(1j * np.pi / 3)
    res = {'n_library_rays': len(rays), 'n_library_bases': len(bases), 'files': {}}
    for f in ['cert_P435.json', 'cert_I41.json', 'cert_I36.json', 'cert_I.json', 'cert_W.json',
              'cert_P42.json', 'cert_member.json']:
        d = json.load(open(os.path.join(E1, f)))
        cb = [[np.array([zeta ** k for k in r]) / np.sqrt(3) for r in B] for B in d['bases']]
        out = {}
        for conj in (False, True):
            match_basis = []
            for x in range(6):
                A = [np.conj(v) if conj else v for v in cb[x]]
                # basis x of the file equals library basis idx[x] as a set of rays
                ok = all(any(same_ray(a, l) for l in lib[x]) for a in A)
                match_basis.append(ok)
            out['conj' if conj else 'plain'] = match_basis
        out['basis_library_indices_field'] = d.get('basis_library_indices')
        res['files'][f] = out
        print(f, out)
    # also: are the 6 bases orthonormal, all distinct rays, no cross-setting orthogonality
    json.dump(res, open(os.path.join(OUT, 'check_bases.json'), 'w'), indent=1)


if __name__ == '__main__':
    main()
