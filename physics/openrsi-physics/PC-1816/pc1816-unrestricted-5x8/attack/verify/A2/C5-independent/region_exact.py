#!/usr/bin/env python3
"""C5 independent check, part 1 (EXACT, sympy): the admissible Schmidt region and the bilinear map.

Written from scratch (does not import region_real).  Checks, symbolically in m (m >= 2) and
exactly for m = 13, 15:
  (1) closure of {1 = s1 >= s2 >= s3 > 0, s2 + s3 > 1, s3 >= 1/(2m)} is the convex quadrilateral
      with vertices (1/2,1/2), (1-h,h), (1,h), (1,1), h = 1/(2m)  (vertex enumeration of the
      4 half-planes, exact rationals);
  (2) the bilinear map Q(u,v) of the unit square: boundary edges go to the four sides, the
      Jacobian determinant is > 0 on the whole closed square (it is affine in u and in v, so its
      minimum is at a corner), hence Q is a diffeomorphism onto the quadrilateral;
  (3) closed-form slacks:  s2+s3-1, s3-h, 1-s2, s2-s3 as products of nonnegative factors, so
      the triangle slack vanishes iff v = 0 and the 2m slack vanishes iff u = 1 (m >= 2);
  (4) parameter maps u = sin^2 a (both u-edges at finite a), v = sin^2 b (closed), v = exp(-b^2)
      (open: v in (0,1], v = 0 never attained).
Also (5): the exact inequality used in the 8-edge-core analysis (see README of this folder).
"""
import itertools
import json
import sys

import sympy as sp

out = {}
u, v, a, b = sp.symbols('u v a b', real=True)
m = sp.symbols('m', positive=True)
h = 1 / (2 * m)
P00 = sp.Matrix([sp.Rational(1, 2), sp.Rational(1, 2)])
P10 = sp.Matrix([1 - h, h])
P11 = sp.Matrix([1, h])
P01 = sp.Matrix([1, 1])
Q = (1 - u) * (1 - v) * P00 + u * (1 - v) * P10 + u * v * P11 + (1 - u) * v * P01
s2, s3 = sp.simplify(Q[0]), sp.simplify(Q[1])

# (3) slacks in factored form
tri = sp.factor(sp.simplify(s2 + s3 - 1))
bnd = sp.factor(sp.simplify(s3 - h))
up = sp.factor(sp.simplify(1 - s2))
ordr = sp.factor(sp.simplify(s2 - s3))
out['triangle_slack'] = str(tri)
out['bound_slack_2m'] = str(bnd)
out['one_minus_s2'] = str(up)
out['s2_minus_s3'] = str(ordr)
# expected closed forms
assert sp.simplify(tri - v * (1 - u + u * h)) == 0
assert sp.simplify(bnd - (1 - u) * ((1 + v) / 2 - h)) == 0
assert sp.simplify(up - (1 - v) * (sp.Rational(1, 2) * (1 - u) + u * h)) == 0
assert sp.simplify(ordr - u * (1 - 2 * h + v * h)) == 0
# nonnegativity on [0,1]^2 for m >= 2 (h <= 1/4): each factor is nonnegative there;
#   triangle slack zero iff v = 0  (1-u+uh >= h > 0);  2m slack zero iff u = 1 ((1+v)/2 - h >= 1/2-h > 0)

# (2) boundary edges
edges = {
    'v=0': (Q.subs(v, 0), 'triangle edge: s2+s3=1'),
    'u=1': (Q.subs(u, 1), '2m edge: s3=h'),
    'v=1': (Q.subs(v, 1), 's2=1'),
    'u=0': (Q.subs(u, 0), 's2=s3'),
}
assert sp.simplify(edges['v=0'][0][0] + edges['v=0'][0][1] - 1) == 0
assert sp.simplify(edges['u=1'][0][1] - h) == 0
assert sp.simplify(edges['v=1'][0][0] - 1) == 0
assert sp.simplify(edges['u=0'][0][0] - edges['u=0'][0][1]) == 0
# corners
assert list(Q.subs({u: 0, v: 0})) == list(P00)
assert sp.simplify(Q.subs({u: 1, v: 0}) - P10) == sp.zeros(2, 1)
assert sp.simplify(Q.subs({u: 1, v: 1}) - P11) == sp.zeros(2, 1)
assert sp.simplify(Q.subs({u: 0, v: 1}) - P01) == sp.zeros(2, 1)

J = Q.jacobian([u, v])
detJ = sp.expand(sp.simplify(J.det()))
out['detJ'] = str(sp.factor(detJ))
# detJ is affine in u and in v separately (bilinear map) -> min over the square at a corner
assert sp.degree(sp.Poly(detJ, u)) <= 1 and sp.degree(sp.Poly(detJ, v)) <= 1
corner_dets = {str(c): sp.factor(sp.simplify(detJ.subs({u: c[0], v: c[1]}))) for c in
               [(0, 0), (1, 0), (1, 1), (0, 1)]}
out['detJ_corners'] = {k: str(val) for k, val in corner_dets.items()}
for mm in [2, 3, 13, 15, 30, 1000]:
    for k, val in corner_dets.items():
        assert val.subs(m, mm) > 0, (mm, k, val)
# also symbolically for m > 1: each corner det is a positive rational function of m
mpos = sp.symbols('M', positive=True)  # m = 1 + M
for k, val in corner_dets.items():
    e = sp.factor(sp.simplify(val.subs(m, 1 + mpos)))
    num, den = sp.fraction(sp.together(e))
    pn = sp.Poly(sp.expand(num), mpos)
    pd = sp.Poly(sp.expand(den), mpos)
    # all coefficients of the same sign -> no positive root
    sn = set(sp.sign(c) for c in pn.coeffs())
    sd = set(sp.sign(c) for c in pd.coeffs())
    assert len(sn) == 1 and len(sd) == 1 and (sn == sd), (k, e)
out['detJ_positive_on_square_for_all_m_gt_1'] = True

# (1) vertex enumeration of the closure, exact rationals for given m
def closure_vertices(mm):
    hh = sp.Rational(1, 2 * mm)
    X, Y = sp.symbols('X Y')
    # half-planes  f >= 0 : 1 - s2, s2 - s3, s2 + s3 - 1, s3 - h
    H = [1 - X, X - Y, X + Y - 1, Y - hh]
    verts = set()
    for f, g in itertools.combinations(H, 2):
        sol = sp.solve([f, g], [X, Y], dict=True)
        for sd in sol:
            pt = (sd[X], sd[Y])
            if all(hf.subs({X: pt[0], Y: pt[1]}) >= 0 for hf in H):
                verts.add(pt)
    return sorted(verts)

for mm in (2, 13, 15):
    vs = closure_vertices(mm)
    hh = sp.Rational(1, 2 * mm)
    expect = sorted({(sp.Rational(1, 2), sp.Rational(1, 2)), (1 - hh, hh), (sp.Integer(1), hh),
                     (sp.Integer(1), sp.Integer(1))})
    assert vs == expect, (mm, vs, expect)
    out[f'closure_vertices_m{mm}'] = [[str(x) for x in p] for p in vs]

# (4) parameter maps
assert sp.simplify(sp.sin(sp.pi / 2) ** 2 - 1) == 0 and sp.sin(0) ** 2 == 0
out['u_map'] = 'u = sin^2 a: u=0 at a=0, u=1 at a=pi/2 (finite); onto [0,1]'
out['v_map_closed'] = 'v = sin^2 b: onto [0,1] (v=0 at b=0)'
out['v_map_open'] = 'v = exp(-b^2): onto (0,1]; v=0 never attained, triangle slack = v(1-u+uh) >= v h > 0'

# (5) inequality for the 8-edge core (g = (1, y, z), 1 > y > z > 0):
y, z = sp.symbols('y z', positive=True)
lhs1 = (y + z) - (1 - y) * (1 - z) * (y + z + y * z)
S, Pp = sp.symbols('S Pp', positive=True)
assert sp.expand(lhs1 - (S ** 2 - Pp - Pp ** 2).subs({S: y + z, Pp: y * z})) == 0
out['ineq_8edge'] = ('(y+z) - (1-y)(1-z)(y+z+yz) = S^2 - P - P^2 with S=y+z, P=yz <= S^2/4: '
                     '>= 3S^2/4 - S^4/16 > 0 for 0<S<2')
# full statement: (y^2-z^2)^2 > (1-y)^2 (y-z)^2 (1-z)^2 (y+z+yz)(1+y)(y+z)(1+z)
F = (y ** 2 - z ** 2) ** 2 - (1 - y) ** 2 * (y - z) ** 2 * (1 - z) ** 2 * (y + z + y * z) * (1 + y) * (y + z) * (1 + z)
ratio = sp.simplify(F / ((y - z) ** 2 * (y + z)))
expect_ratio = (y + z) - (1 - y ** 2) * (1 - z ** 2) * (1 - y) * (1 - z) * (y + z + y * z)
assert sp.simplify(ratio - expect_ratio) == 0
# numeric grid sanity
import numpy as np
mn = np.inf
for yy in np.linspace(1e-4, 1 - 1e-4, 400):
    for zz in np.linspace(1e-6, yy - 1e-6, 200):
        val = float(expect_ratio.subs({y: yy, z: zz})) if False else \
            (yy + zz) - (1 - yy ** 2) * (1 - zz ** 2) * (1 - yy) * (1 - zz) * (yy + zz + yy * zz)
        mn = min(mn, val / (yy + zz))
out['ineq_8edge_grid_min_relative'] = mn
assert mn > 0
print(json.dumps(out, indent=1))
json.dump(out, open(sys.argv[1] if len(sys.argv) > 1 else 'region_exact.json', 'w'), indent=1)
print('ALL EXACT REGION CHECKS PASSED')
