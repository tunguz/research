#!/usr/bin/env python3
"""Exact (sympy) certificates bounding the face {G in W : G33 = 2/5} in the G12-plane and
showing X0, X8, X10 are not interior points of W.

  Za  = [[-(sqrt3+3 sqrt7)/12, (sqrt7+3i)/4, 0], [c.c., 0, 0], [0, 0, sqrt3/2]]  word (0,2,2,2,2,2,2)
  Zac = conj(Za)                                                                word (0,1,1,1,1,1,1)
  Z8  = [[-2+2 sqrt3/3, -1, 0], [-1, 0, 0], [0, 0, sqrt3/2]]                    word (0,0,0,0,0,0,0)
  Z2  = [[0,0,-3-sqrt3 i],[0,4,0],[-3+sqrt3 i,0,-3]]                            word (2,0,0,1,1,2,2)
On the face G = diag(.3,.3,.4) + z E12 + conj(z) E21 (exact_g33.py), <Za,G> + <Zac,G> >= 0
gives Re z >= -(sqrt21-3)/20, and <Z8,G> >= 0 gives Re z <= (2 sqrt3-3)/10.  With the
dihedral action of the group on z (rotation by omega, conjugation) this bounds the extent
toward e^{i pi(2k+1)/3} by (sqrt21-3)/20 and toward omega^k by (2 sqrt3-3)/10."""
import json, os
import sympy as sp

HERE = os.path.dirname(os.path.abspath(__file__))
s3, s7 = sp.sqrt(3), sp.sqrt(7)
w = sp.Rational(-1, 2) + s3 / 2 * sp.I
zt = sp.Rational(1, 2) + s3 / 2 * sp.I


def ray(x, o):
    if x == 0:
        e = [0, 0, 0]; e[o] = 1
        return sp.Matrix(e)
    b = x - 1
    return sp.Matrix([1, sp.expand(w ** o), sp.expand(zt ** b * w ** (2 * o))]).conjugate()


def perp(a):
    a1, a2, a3 = list(a)
    if sp.simplify(a1) != 0:
        return sp.Matrix([[sp.conjugate(a2), sp.conjugate(a3)], [-sp.conjugate(a1), 0], [0, -sp.conjugate(a1)]])
    if sp.simplify(a2) != 0:
        return sp.Matrix([[1, 0], [0, sp.conjugate(a3)], [0, -sp.conjugate(a2)]])
    return sp.Matrix([[1, 0], [0, 1], [0, 0]])


def is_zero(q):
    q = sp.expand(q)
    if q == 0:
        return True
    X = sp.Symbol('X')
    return sp.minimal_polynomial(q, X) == X


def sign_ok(q):
    """q real algebraic: True if q >= 0 (exact zero test by minimal polynomial, else 60-digit sign)."""
    q = sp.expand(q)
    if not is_zero(sp.im(q)):
        return False
    if is_zero(sp.re(q)):
        return True
    return bool(sp.N(sp.re(q), 60) > 0)


def in_dual(Z, word):
    rep = []
    ok = True
    for x, o in enumerate(word):
        a = ray(x, o)
        V = perp(a)
        assert all(is_zero(c) for c in (a.H * V))
        C = (V.H * Z * V).applyfunc(sp.expand)
        d1, d2, det = C[0, 0], C[1, 1], sp.expand(C[0, 0] * C[1, 1] - C[0, 1] * C[1, 0])
        good = sign_ok(d1) and sign_ok(d2) and sign_ok(det)
        ok &= good
        rep.append({'C11': str(sp.simplify(d1)), 'C22': str(sp.simplify(d2)), 'det_is_zero': bool(is_zero(det)),
                    'det_N': str(sp.N(det, 30)), 'psd': bool(good)})
    return ok, rep


Za = sp.Matrix([[-(s3 + 3 * s7) / 12, (s7 + 3 * sp.I) / 4, 0], [(s7 - 3 * sp.I) / 4, 0, 0], [0, 0, s3 / 2]])
Zac = Za.conjugate()
Z8 = sp.Matrix([[-2 + 2 * s3 / 3, -1, 0], [-1, 0, 0], [0, 0, s3 / 2]])
Z2 = sp.Matrix([[0, 0, -3 - s3 * sp.I], [0, 4, 0], [-3 + s3 * sp.I, 0, -3]])
z0 = -(sp.sqrt(21) - 3) / 20
z8 = (2 * s3 - 3) / 10
X0 = sp.Matrix([[sp.Rational(3, 10), z0, 0], [z0, sp.Rational(3, 10), 0], [0, 0, sp.Rational(2, 5)]])
X8 = sp.Matrix([[sp.Rational(3, 10), z8, 0], [z8, sp.Rational(3, 10), 0], [0, 0, sp.Rational(2, 5)]])
X10 = sp.diag(4, 3, 4) / 11
res = {}
for nm, Z, wd in (('Za', Za, (0, 2, 2, 2, 2, 2, 2)), ('Zac', Zac, (0, 1, 1, 1, 1, 1, 1)), ('Z8', Z8, (0, 0, 0, 0, 0, 0, 0)),
                  ('Z2', Z2, (2, 0, 0, 1, 1, 2, 2))):
    ok, rep = in_dual(Z, wd)
    res[nm] = {'word': wd, 'in_dual_cone': ok, 'compressions': rep}
    print(nm, wd, 'in dual cone:', ok, flush=True)
ip = lambda Z, G: sp.simplify(sp.expand((Z * G).trace()))
res['<Za,X0>'] = str(ip(Za, X0)); res['<Zac,X0>'] = str(ip(Zac, X0)); res['<Z8,X8>'] = str(ip(Z8, X8))
res['<Z2,X10>'] = str(ip(Z2, X10)); res['<Z2,X0>'] = str(ip(Z2, X0)); res['<Z2,X8>'] = str(ip(Z2, X8))
x, y = sp.symbols('x y', real=True)
Gf = sp.Matrix([[sp.Rational(3, 10), x + sp.I * y, 0], [x - sp.I * y, sp.Rational(3, 10), 0], [0, 0, sp.Rational(2, 5)]])
lin_a = sp.simplify(sp.expand(ip(Za, Gf) + ip(Zac, Gf)))
lin_8 = sp.simplify(sp.expand(ip(Z8, Gf)))
res['face_ineq_Za+Zac'] = str(lin_a) + ' >= 0'
res['face_ineq_Z8'] = str(lin_8) + ' >= 0'
xa = sp.solve(sp.Eq(lin_a, 0), x)[0]
x8 = sp.solve(sp.Eq(lin_8, 0), x)[0]
res['Re_G12_lower_bound'] = str(sp.nsimplify(sp.simplify(xa)))
res['Re_G12_lower_bound_equals_-(sqrt21-3)/20'] = bool(sp.simplify(xa - z0) == 0)
res['Re_G12_upper_bound'] = str(sp.simplify(x8))
res['Re_G12_upper_bound_equals_(2sqrt3-3)/10'] = bool(sp.simplify(x8 - z8) == 0)
json.dump(res, open(os.path.join(HERE, 'exact_face.json'), 'w'), indent=1)
print(json.dumps({k: v for k, v in res.items() if not isinstance(v, dict)}, indent=1))
