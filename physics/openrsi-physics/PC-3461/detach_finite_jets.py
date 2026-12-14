"""Independent comparisons for the finite-order phase jets in ODD_EXTEND.md.

Run python3 -B detach_finite_jets.py from the repository directory with
SymPy and python-flint installed. No saved tables or floating point are used.

For even n, compare the full quadratic part against the volume-coordinate
Legendre formula in EVEN_ORDERS.md, equations (6) to (8). For odd n,
compare the linear term against the bifurcation calculation in ODD_RIGIDITY.md,
section 4. The tail estimates and global confinement require the other
checks in ODD_EXTEND.md.
"""

from fractions import Fraction as Q
from math import comb, prod

import sympy as sp

import odd_extend_jets as jets
import verify_even_orders as vol


def rational(expr, *args):
    """Evaluate the two integer polynomials of a rational function exactly."""
    parts = [sp.Poly(p, *args, domain=sp.ZZ) for p in sp.fraction(sp.cancel(expr))]
    terms = [[(powers, int(c)) for powers, c in p.terms()] for p in parts]

    def evaluate(*values):
        assert len(values) == len(args)

        def total(poly):
            return sum(
                c * prod(x**i for x, i in zip(values, powers)) for powers, c in poly
            )

        return Q(total(terms[0]), total(terms[1]))

    return evaluate


def moment(ell, k):
    """Gaunt formula for the uniform mean of P_l^2 P_(2k)."""
    assert 0 <= k <= ell
    return Q(
        comb(2 * k, k) ** 2 * comb(2 * (ell - k), ell - k),
        (2 * ell + 2 * k + 1) * comb(2 * (ell + k), ell + k),
    )


def main():
    if not __debug__:
        raise RuntimeError("Run without -O to enable all checks.")
    quad, cross, const, weight = vol.coefficients()
    quad, cross = rational(quad, vol.l), rational(cross, vol.l)
    const, weight = rational(const, vol.L), rational(weight, vol.L, vol.mu)
    for ell in range(10, 200):
        lam = ell * (ell + 1)
        linear, quadratic = jets.pencil(ell, 2)
        # On the pencil the linear variation of f/b has nonconstant part
        # tilt*x + P_l. The volume and phase variables agree to this order
        # since the seed is constant. The angular output is log(K/K_n)/b^2.
        if ell % 2:
            # For even n the first derivative vanishes. Scaling by b cancels
            # in the quadratic, even under the nonlinear coordinate change.
            pure = const(lam) / (2 * ell + 1) + sum(
                (4 * k + 1)
                * (2 * ell + 1)
                * moment(ell, k) ** 2
                * weight(lam, 2 * k * (2 * k + 1))
                for k in range(1, ell + 1)
            )
            mixed = cross(ell) * moment(ell, ell // 2) * (2 * ell + 1)
            assert linear == [0, 0], ell
            assert quadratic == [pure, mixed, quad(ell)], ell
        else:
            # The pencil uses P_l with squared L^2 norm 1/(2*l+1), so the
            # first variation contains C_l / sqrt(2*l+1).
            prefactor = Q(25 * lam * (3 * lam - 8), 10 * (lam - 1) * (lam + 4))
            shift = Q((13 * lam - 8) * (2 * ell + 1), (lam - 2) * (3 * lam - 8))
            assert linear == [prefactor * shift * moment(ell, ell // 2), 0], ell
    print("PASS exact odd first variations for n = 7, 9, ..., 195")
    print("PASS exact even quadratic polynomials for n = 8, 10, ..., 196")


if __name__ == "__main__":
    main()
