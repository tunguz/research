"""Symbolic identities (sympy, exact) for the Lame structure of the limit oscillator.

Differential algebra: P = wp(u), Pp = wp'(u), Z = zeta(u), u; with
    P' = Pp,  Pp' = 6 P^2 - g2/2,  Z' = -P,  u' = 1,  and the reduction Pp^2 = 4 P^3 - g2 P - g3.
Checks (each printed as an exact zero):
  S1  q = 12 wp solves q'' = (q^2 - 1)/2  iff  g2 = 1/12;  the first integral of BOUNDED_DEFICIT (21)
      gives g3 = d0 (d0^2 - 3)/432 and the discriminant g2^3 - 27 g3^2 = (1 - d0^2)^2 (4 - d0^2)/6912.
  S2  wp'(u) solves the Lame equation y'' = (12 wp + B) y at B = 0 (the translation mode q').
  S3  the second solution at B = 0 (Hermite-Halphen form)
          y2 = wp' (zeta - (3 g3/(2 g2)) u) + 2 wp^2 - (3 g3/g2) wp - g2/3,
      and, in the variables of the limit study, the closed form of Y = dq/dd0:
          Y = [q' (J + c3 r/2) - 2 q^2 + c3 q + 4] / ((1 - d0^2)(4 - d0^2)),  J = int_0^r q,
      checked directly against q'' = (q^2 - 1)/2 with J' = q, q'^2 = q^3/3 - q + d0 - d0^3/3.
  S4  the product of two Floquet solutions F(u; B) = wp^3 + a2 wp^2 + a1 wp + a0 (the n = 3
      "squared eigenfunction"), from F''' - 4 (12 wp + B) F' - 24 wp' F = 0, and the spectral
      polynomial  P7(B) = F'^2 - 2 F F'' + 4 (12 wp + B) F^2  (a constant in u, degree 7 in B).
  S5  the factorization of P7 and its form in the Jacobi normalization
          h = 4 (1 + m) - 4 N B   (Jacobi eigenvalue of  z_xx + (h - 12 m sn^2 x) z = 0),  N = sqrt(1 - m + m^2).
Run: python -B lame_symbolic.py   (writes lame_symbolic.txt here)
"""
import os

import sympy as sp

HERE = os.path.dirname(os.path.abspath(__file__))
P, Pp, Z, u, g2, g3, B, d0, q, qp, J, r, m = sp.symbols('P Pp Z u g2 g3 B d0 q qp J r m')
OUT = []


def say(*a):
    s = ' '.join(str(x) for x in a)
    print(s)
    OUT.append(s)


def red(e):
    """Reduce Pp^2 -> 4P^3 - g2 P - g3."""
    e = sp.expand(e)
    e = sp.Poly(e, Pp)
    res = 0
    for (k,), c in e.terms():
        res += c * Pp ** (k % 2) * (4 * P ** 3 - g2 * P - g3) ** (k // 2)
    return sp.expand(res)


def D(e):
    """u-derivative in the differential algebra."""
    return red(sp.diff(e, P) * Pp + sp.diff(e, Pp) * (6 * P ** 2 - g2 / 2) + sp.diff(e, Z) * (-P) + sp.diff(e, u))


# S1
qq = 12 * P
s1 = sp.expand(D(D(qq)) - (qq ** 2 - 1) / 2)
say('S1  q\'\' - (q^2-1)/2 for q = 12 wp :', sp.factor(s1), '  -> zero iff g2 = 1/12')
fi = sp.expand(red((12 * Pp) ** 2) - ((d0 - qq) * (1 - (d0 ** 2 + d0 * qq + qq ** 2) / 3))).subs(g2, sp.Rational(1, 12))
sol_g3 = sp.solve(sp.Poly(fi, P).coeffs()[-1], g3)
say('S1  first integral (21) forces g3 =', sp.factor(sol_g3[0]), '; remaining P-coefficients:',
    [sp.simplify(c.subs(g3, sol_g3[0])) for c in sp.Poly(fi, P).coeffs()])
disc = sp.factor((g2 ** 3 - 27 * g3 ** 2).subs({g2: sp.Rational(1, 12), g3: sol_g3[0]}))
say('S1  discriminant g2^3 - 27 g3^2 =', disc)
say('S1  roots of 4x^3 - x/12 - g3 (times 12):', sp.factor(sp.expand(12 ** 3 * (4 * (P / 12) ** 3 - P / 144 - sol_g3[0]))),
    '  i.e. q in {d0, (-d0 +- sqrt(12 - 3 d0^2))/2}')

# S2
y1 = Pp
say('S2  wp\'\' \' - 12 wp wp\' =', sp.simplify(D(D(y1)) - 12 * P * y1))

# S3
y2 = Pp * (Z - sp.Rational(3, 2) * g3 / g2 * u) + 2 * P ** 2 - 3 * g3 / g2 * P - g2 / 3
say('S3  y2\'\' - 12 wp y2 =', sp.simplify(D(D(y2)) - 12 * P * y2))
# Y in limit-study variables: differential algebra in (q, qp, J, r) with q' = qp, qp' = (q^2-1)/2, J' = q, r' = 1
c3 = d0 * (d0 ** 2 - 3)
Nd = (1 - d0 ** 2) * (4 - d0 ** 2)
Yf = (qp * (J + c3 * r / 2) - 2 * q ** 2 + c3 * q + 4) / Nd


def Dq(e):
    return sp.expand(sp.diff(e, q) * qp + sp.diff(e, qp) * (q ** 2 - 1) / 2 + sp.diff(e, J) * q + sp.diff(e, r))


resY = sp.simplify(Dq(Dq(Yf)) - q * Yf)
say('S3  Y\'\' - q Y for the closed form Y =', resY, ' ; after the first integral qp^2 = q^3/3 - q + d0 - d0^3/3:',
    sp.simplify(resY.subs(qp ** 2, q ** 3 / 3 - q + d0 - d0 ** 3 / 3)))
say('S3  Y(0) =', sp.factor(Yf.subs({qp: 0, q: d0, J: 0, r: 0})), ', Y\'(0) =',
    sp.simplify(Dq(Yf).subs({qp: 0, q: d0, J: 0, r: 0})))
# Y equals dq/dd0: the Wronskian with q' is constant and equals q''(0) = (d0^2-1)/2 (fixes Y up to adding c q');
# together with Y(0) = 1, Y'(0) = 0 this is Y = dq/dd0 by uniqueness (q' (0) = 0, q''(0) != 0).
W = sp.simplify(Yf * (q ** 2 - 1) / 2 - Dq(Yf) * qp)
W = sp.expand(sp.simplify(W.subs(qp ** 2, q ** 3 / 3 - q + d0 - d0 ** 3 / 3)))
say('S3  Wronskian Y q\'\' - Y\' q\' (using the first integral) =', sp.factor(W))

# S4
a2, a1, a0 = sp.symbols('a2 a1 a0')
F = P ** 3 + a2 * P ** 2 + a1 * P + a0
eq = sp.expand(D(D(D(F))) - 4 * (12 * P + B) * D(F) - 24 * Pp * F)
coeffs = sp.Poly(sp.expand(eq / Pp), P).coeffs()
solF = sp.solve(coeffs, [a2, a1, a0], dict=True)[0]
Fs = sp.expand(F.subs(solF))
say('S4  F(wp; B) =', sp.collect(Fs, P))
P7 = sp.expand(red(D(Fs) ** 2 - 2 * Fs * D(D(Fs)) + 4 * (12 * P + B) * Fs ** 2))
say('S4  P7 depends on wp?', sp.Poly(P7, P).degree() > 0)
P7 = sp.factor(P7)
say('S4  P7(B) =', P7)
P7l = sp.factor(P7.subs({g2: sp.Rational(1, 12)}))
say('S4  P7(B) at g2 = 1/12 :', P7l)
P7d = sp.factor(P7l.subs(g3, sol_g3[0]))
say('S4  P7(B) at g2 = 1/12, g3 = g3(d0) :', P7d)
# S5: Jacobi normalization; d0 = (2m-1)/N, B = (4(1+m) - h)/(4N)
Nn = sp.symbols('N', positive=True)
expr = P7d.subs(d0, (2 * m - 1) / Nn).subs(B, (4 * (1 + m) - sp.Symbol('h')) / (4 * Nn))
expr = sp.factor(sp.simplify(expr.subs(Nn, sp.sqrt(1 - m + m ** 2))))
say('S5  P7 in the Jacobi eigenvalue h (up to a positive factor):', expr)
with open(os.path.join(HERE, 'lame_symbolic.txt'), 'w') as fh:
    fh.write('# exact symbolic identities (sympy), produced by lame_symbolic.py\n' + '\n'.join(OUT) + '\n')
