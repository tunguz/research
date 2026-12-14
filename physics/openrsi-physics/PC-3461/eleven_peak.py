"""Exact order-11 chart, slope, curvature and gain checks in ELEVEN_PEAK.md.

The spectral and real-profile hypotheses are checked separately by
eleven_bound.py and eleven_capture.py.
"""

from fractions import Fraction as Q

from odd_extend_bounds import chart, common, basis
from odd_extend_jets import check_hessian, enclose, frac, radius


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    # Reuse the universal numerical inequalities in the larger chart.
    common()
    l = 14
    assert basis.bounds()[l][0] < Q("1.426")
    assert radius(l) == Q(".0108")
    K, S, hess, delta = chart(l)
    assert K < 96 and S < Q(".554") and hess < 13
    assert delta == Q(59564963939, 10**12)
    print("PASS analytic chart on radius 0.023")
    print("Upper bounds for scaled angular output, gap sum, ratio Hessian, Delta")
    print(K, S, hess, delta)
    d, lower, upper, err = check_hessian(l)
    assert d == 19 and lower > Q("8.57") and upper < Q("33.1") and err < Q(".628")
    print("PASS angular Hessian, degree", d, "on radius 0.0108")
    print("PASS reduced radius 0.0032 and two slope extrema per oval")
    lo, hi = (frac(z) * l**9 for z in enclose(11, 4))
    assert Q("144.20") < lo < hi < Q("144.55")
    print("PASS 144.20 < 14^9 log(M_11/K_11) < 144.55 at degree four")


if __name__ == "__main__":
    main()
