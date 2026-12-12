"""L3 check (exact, integer arithmetic in Z[omega]): the variable-state kit's pinned Cabello control
(pc1816-variable-state/projective/control-game.json) has the same five Alice ray families as the columns
of Renner et al. arXiv:2604.26605v1 App. F Eq. (57) as transcribed by WebFetch:
U1 = I; U2 = (1/sqrt3)[[1,1,w^2],[w,1,w],[w^2,1,1]]; U3 = diag(1,1,-1) U2; U4 = diag(1,-1,1) U2; U5 = diag(-1,1,1) U2.
Rays are compared as projectors (phase-free), exactly, after the steered conjugation used by the kit.
Also exact check of the purity bound: (533 - 32 sqrt259)/54 < 661/1800."""
import json, sys
from math import gcd, isqrt
from fractions import Fraction as F
from itertools import combinations
KIT = '/Users/tunguz/Research/physics/openrsi-physics/PC-1816/pc1816-variable-state'
sys.path.insert(0, KIT + '/tools')
from crosscheck_projective import observed_geometry, ray_id, conj, ONE, W, W2, ZERO, sub
from pathlib import Path
# Renner Eq. (57) columns, written independently here (Eisenstein pairs (a,b) = a + b w)
def neg(z): return sub(ZERO, z)
U2 = [[ONE, ONE, W2], [W, ONE, W], [W2, ONE, ONE]]
def col(M, a): return tuple(M[i][a] for i in range(3))
def flip(M, r): return [[neg(z) if i == r else z for z in row] for i, row in enumerate(M)]
I3 = [[ONE if i == j else ZERO for j in range(3)] for i in range(3)]
Us = [I3, U2, flip(U2, 2), flip(U2, 1), flip(U2, 0)]
renner = [sorted(ray_id(tuple(conj(z) for z in col(M, a))) for a in range(3)) for M in Us]
alice_obs, _ = observed_geometry(Path(KIT + '/projective/control-game.json'))
kit = [sorted(ray_id(v) for v in base) for base in alice_obs]
same_ordered = (renner == kit)
same_as_families = sorted(renner) == sorted(kit)
# exact purity comparison: (533 - 32 s)/54 < 661/1800 with s = sqrt(259)  <=>  923706 < 57600 s  <=> 923706^2 < 57600^2*259
lhs, rhs = 923706**2, 57600**2 * 259
out = {'renner_eq57_equals_kit_alice_ordered': same_ordered, 'as_unordered_families': same_as_families,
       'exact_purity_bound_holds': lhs < rhs, 'max_purity_closed_form': '(533 - 32*sqrt(259))/54'}
print(json.dumps(out))
