"""Rational bounds on the order-seven analytic chart, Hessian and peak.

SEVEN_BOUND.md and SEVEN_CAPTURE.md address confinement and real inputs.
"""

from fractions import Fraction as Q

from odd_extend_bounds import chart, common, basis, moments
from odd_extend_jets import check_hessian, enclose, frac, radius


def combined_inverse():
    """Check the mixed Legendre resolvent, with a rigorous tail after i=60."""
    N = 60
    sq = Q(3 * 216**2, 6 * N**6)
    for i in range(2, N + 1):
        if i == 10:
            continue
        mu = i * (i + 1)
        t = Q(108, abs(110 - mu) * (mu - 2))
        sq += (2 * i + 1) * t**2
        assert mu * t**2 < Q(".64") ** 2
    assert sq < Q(".82") ** 2
    assert 2 * 216**2 < Q(".64") ** 2 * N**6
    assert Q(49, 108) < Q(".674") ** 2
    assert moments.h(10) ** 2 < 21 * Q(".0052") ** 2


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    common()
    combined_inverse()
    assert basis.bounds()[10][0] < Q("1.364")
    assert radius(10) == Q(".018")
    K, S, hess, delta = chart(10)
    assert K < 113 and S < Q(".667") and hess < 18
    assert delta == Q(123841162713, 10**12)
    print("PASS mixed resolvent and analytic ball R=.034")
    print("Scaled angular output, spectral sum, slope Hessian, Delta")
    print(K, S, hess, delta, flush=True)
    d, lower, upper, drift = check_hessian(10)
    assert d == 23 and lower > Q("8.20") and upper < Q("33.36") and drift < Q(".841")
    print(
        "PASS degree 23 angular Hessian on radius .018, slope count on radius .007",
        flush=True,
    )
    lo, hi = (frac(a) * 10**9 for a in enclose(7, 6))
    assert Q("129.15") < lo < hi < Q("129.17")
    print("PASS 129.15 < 10^9 log(M_7/K_7) < 129.17 at degree six")


if __name__ == "__main__":
    main()
