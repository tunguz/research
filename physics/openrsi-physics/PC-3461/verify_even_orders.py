"""Exact polynomial certificates for the all-even-order theorem in EVEN_ORDERS.md.

The seven coefficient tests have fixed finite size, independent of the
Legendre degree. The last comparison against low-degree expansions is
only a cross-check. Run with Python and SymPy.
"""
from functools import lru_cache

import sympy as sp


# L = l(l+1), mu = d(d+1). The indices passed to S and T are eigenvalues.
L, mu, l, x, y = sp.symbols("L mu l x y")
Z, O = sp.Integer(0), sp.Integer(2)  # eigenvalues of degrees 0 and 1
b = 10 / (3*L - 8)
m = (L - 6) / (3*L - 8)
alpha = 2*(1-m)
beta = 2*(1-2*m)
B = 3 - 4*m/alpha - 4*m/beta
lam = l*(l+1)
half = sp.Rational(1, 2)
third = sp.Rational(1, 3)


def e(i):
    if i == L:
        return Z
    assert i == O
    return b*(L-2)/alpha


def r(i):
    return e(i)-3


def variance(i):
    return (B-3)/2 - r(i)**2 - (3-2*e(i))**2/2


def S(d, i, j):
    if d in (Z, O):
        return -(i+j-d)/(4*(1+d))
    return (d*(i+j)-(i-j)**2)/(2*d*(d-2))


def projection(d, k):
    a = alpha*((3-2*e(k))*S(L, k, d) + r(k))
    c = (alpha*(3*e(k)-6)*S(L, k, d) + 2*m - 3*alpha*r(k)
         + 6*m*(S(k, L, d) + S(d, L, k)))
    return a, c


@lru_cache(None)
def T(d, k, i, j):
    source = m + alpha*r(i)*r(j)/2 + 3*m*(S(i, j, d)+S(j, i, d))
    if d == Z:
        U, F = -source/alpha, Z
    else:
        U = (-e(i)*e(j) + 3*half*(e(i)+e(j)) - 3)*S(d, i, j)
        F = (alpha*U+source)/(b*(L-d))
    a, c = projection(d, k)
    cubic = m/3 + alpha*r(k)*r(i)*r(j)/6 + 3*m*S(d, L, k)
    return sp.factor(B/(L-6)*(a*U + c*F + cubic))


def coefficients():
    assert sp.cancel(B - 25*L/((L-1)*(L+4))) == 0
    a, c = projection(Z, L)
    assert sp.cancel(a*b*L/alpha + c - (6-L)) == 0
    d_minus, d_plus = l*(l-1), (l+1)*(l+2)
    s_minus = l**2/((2*l+1)*(2*l-1))
    s_plus = (l+1)**2/((2*l+1)*(2*l+3))

    def at(expr, d):
        return expr.subs({mu: d, L: lam})

    # Coefficients of t^2, t and 1 in the quadratic variation.
    # The middle one has an additional factor <P_l^2 P_(l-1)>/<P_l^2>.
    quad = sp.factor(
        third*(variance(O) + T(Z, L, O, O)).subs(L, lam)
        + (s_minus+s_plus-third)*T(sp.Integer(6), L, O, O).subs(L, lam)
        + 2*s_minus*at(T(mu, O, L, O), d_minus)
        + 2*s_plus*at(T(mu, O, L, O), d_plus))
    mixed = T(mu, O, L, L) + 2*T(mu, L, L, O)
    cross = sp.factor(l/(2*l+1)*(at(mixed, d_minus)
                                + (3*l+1)/(3*l+2)*at(mixed, d_plus)))
    constant0 = sp.factor(variance(L) + T(Z, L, L, L))
    weight = T(mu, L, L, L)
    return quad, cross, constant0, weight


def certificate(label, poly, count, minimum, constant):
    """Every listed nonzero coefficient is positive, including the constant."""
    assert poly.domain == sp.ZZ
    assert len(poly.terms()) == count, label
    assert min(poly.coeffs()) == minimum and minimum > 0, label
    assert poly.TC() == constant and constant > 0, label


def univariate(quad, cross, constant0):
    d0 = 3*(L-6)*(L-1)*(L+4)*(3*L-8)
    dx = 4*(2*l-1)*(2*l+3)*(lam-1)**2*(lam+4)*(3*lam-8)
    dm = 4*(lam-6)*(3*l+2)*(lam-1)*(lam+4)*(3*lam-8)
    for label, expr, size, minimum, constant in (
        ("constant mode", (-14-constant0)*d0, 9, 9, 3508344),
        ("pure slope", (-1-quad)*dx, 11, 27, 403579296),
        ("mixed lower", cross*dm, 8, 195, 44668800),
        ("mixed upper", (2-l*cross)*dm, 10, 72, 40556928),
    ):
        shifted = sp.cancel(expr).subs(L, lam).subs(l, 5+x)
        certificate(label, sp.Poly(shifted, x, domain=sp.ZZ), size, minimum, constant)
    print("PASS  four positive coefficient tests at all Legendre degrees l >= 5")


def bivariate(weight):
    denominator = (6*L*(L-6)*(L-2)**2*(L-1)*(L+4)
                   * (L-mu)*(3*L-8)*(mu-2)**2)
    # Cancellation in the rational-function field, then integer polynomials only.
    numerator = sp.Poly(sp.cancel(denominator*(3-l*weight)), L, mu, l, domain=sp.ZZ)
    u = sp.Poly(x, x, y, domain=sp.ZZ)
    v = sp.Poly(y, x, y, domain=sp.ZZ)
    ell = u+v+3
    for name, d, sign, size, minimum, constant in (
        ("lower", u+2, 1, 221, 54, 555088204800),
        ("upper near 2l", 2*u+v+6, -1, 230, 108, 100584239616000),
        ("upper away from 2l", 2*u+v+4, -1, 230, 108, 10631297433600),
    ):
        lam_d = d*(d+1)
        lam_l = ell*(ell+1)
        polynomial = sum(sign*int(c)*lam_l**i*lam_d**j*ell**k
                         for (i, j, k), c in numerator.terms())
        certificate(name, polynomial, size, minimum, constant)
        assert polynomial.total_degree() == 20
    print("PASS  three degree-20 certificates for the full Legendre sum")


def sample_checks(quad, cross, constant0, weight):
    # Reference coefficients of the angular constant itself along
    # G_1 = t*x + P_l, from the independent third-derivative formulation.
    t = sp.Symbol("t")
    reference = {
        3: -15*(2847*t**2-1521*t+6152)/62426,
        5: -480*(673321601*t**2-25638030*t+734697223)/486480187999,
        7: -3*(9861431585*t**2-98404250*t+7368194756)/45887209472,
        9: -672*(6162619231477540*t**2-25155784389645*t+3529979015735696)
           /6522859195139745679,
    }
    for degree, expected in reference.items():
        eigen = degree*(degree+1)
        w = sp.Rational(1, 2*degree+1)
        p = sp.legendre(degree, x)

        def moment(d):
            # Uniform average of P_l^2 P_d, directly from the polynomials.
            f = sp.Poly(p**2*sp.legendre(d, x), x)
            return sum(c/(j+1) for (j,), c in f.terms() if j % 2 == 0)

        constant = w*constant0.subs(L, eigen) + sum(
            (2*d+1)*moment(d)**2/w * weight.subs({L: eigen, mu: d*(d+1)})
            for d in range(2, 2*degree+1, 2))
        variation = (quad.subs(l, degree)*t**2
                     + cross.subs(l, degree)*t*moment(degree-1)/w + constant)
        conversion = (8*m*(1-m)**2*(1-2*m)).subs(L, eigen)
        assert sp.expand(conversion*variation - expected) == 0, degree
    print("PASS  independent coefficients agree at n = 0, 2, 4, 6")


def main():
    if not __debug__:
        raise RuntimeError("Enable Python assertions to verify the certificates")
    data = coefficients()
    univariate(*data[:3])
    bivariate(data[3])
    sample_checks(*data)


if __name__ == "__main__":
    main()
