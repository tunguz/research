#!/usr/bin/env python3
"""(1) Cross-check my exact E57 rebuild against the round-one library tool
(search/library_sweep.py, numerical) for ray and basis ORDER.  (2) Exact count of
membership-certificate words whose POVM uses only special lines (v orthogonal to
>= 2 Alice rays from different bases), and which words need other vectors."""
import json, os, sys, itertools
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
import check_W_exact as C
from fractions import Fraction as Fr
import numpy as np
sys.path.insert(0, '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/search')
import library_sweep as LS
rays, vecs, bases, seen = C.build_e57()
LS.init('e57')
zeta = np.exp(2j*np.pi/6)
num = [np.array([0 if e is None else zeta**e for e in r])/np.linalg.norm([0 if e is None else 1 for e in r]) for r in rays]
ray_order_same = len(LS.RAYS) == 57 and all(abs(abs(np.vdot(a, b)) - 1) < 1e-9 for a, b in zip(num, LS.RAYS))
basis_order_same = [tuple(b) for b in LS.BASES] == [tuple(b) for b in bases]
print('library_sweep rays', len(LS.RAYS), 'bases', len(LS.BASES), '; ray order identical:', ray_order_same, '; basis order identical:', basis_order_same)
SRC = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-unrestricted-5x8/round2/e57/unresolved'
M = json.load(open(SRC + '/cert_member.json'))
cb = [[C.vec_from_exps(v) for v in B] for B in M['bases']]
def n_settings_perp(v):
    return sum(1 for k in range(6) if any(C.iszero(C.herm_ip(cb[k][p], v)) for p in range(3)))
special_only, other = 0, []
for item in M['words']:
    allspecial = True
    for vv, c in item['terms']:
        v = [(Fr(p), Fr(q)) for p, q in vv]
        if n_settings_perp(v) < 2:
            allspecial = False
    if allspecial: special_only += 1
    else: other.append(tuple(item['word']))
# orbit of (0,0,0,1,0,0) via the stabilizer, recomputed here
res = C.main.__globals__  # reuse functions only
print('words whose POVM uses only special lines:', special_only, '; others:', len(other))
json.dump({'library_ray_order_identical': bool(ray_order_same), 'library_basis_order_identical': bool(basis_order_same),
           'special_line_only_words': special_only, 'other_words': other},
          open(os.path.join(HERE, 'lib_order_and_lines.json'), 'w'), indent=1)
