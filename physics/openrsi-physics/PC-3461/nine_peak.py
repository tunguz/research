"""Order-nine certification of chart capture with explicit constants."""

from fractions import Fraction as Q
from math import factorial


def capture():
    ell = 12
    lam = 156
    b = Q(1, 46)
    s = Q(".015")
    R = Q(".03")
    alpha, beta = Q(31, 23), Q(16, 23)
    H, T, q = Q(".985"), Q(".97"), Q(".94")
    assert 10 * (Q(1, 12) + Q(".4") * b * s) < (q - s) ** 2
    assert 1 - q * s > H and (1 - q * s) / (1 + q * s) > T
    a2 = (Q("2.675") + q**2 + 2 * q * s) / H**2
    assert a2 < Q("2.04") ** 2 * T**3
    assert (
        Q(2, 3) * Q("2.04") ** 2 < Q("1.7") ** 2 and Q("2.04") ** 2 < 3 * Q("1.2") ** 2
    )
    vmax = Q("11.6")
    assert Q(35, 6) ** 2 * a2 < vmax**2 * T and vmax * s < Q("7.57") * R
    assert Q("2.5") < Q("1.61") ** 2 * T
    den = Q(".95") - vmax * s * Q(".605")
    tau = Q("1.397") * vmax * Q(".95") / den
    assert den > 0 and tau * s < Q(ell, 10)
    assert lam * tau < 20 * (lam - Q(8, 3) - tau * s)
    assert 20 * s < lam * Q(".080") * R
    u = b * s
    assert u < Q(".001") and 12 * u**2 < 10
    assert 2 / u**2 < sum(Q(17**i, factorial(i)) for i in range(42))
    assert 12 * u * 18 / H < Q(".072") and 12 * u / H < Q(".004")
    assert Q("1.415") ** 2 > 2
    L = Q(2, 3) * Q("1.59") + 4 * alpha
    assert L < Q("6.46")
    assert Q("1.59") * b + 2 * Q("1.415") * L / H + Q(".072") < 19
    assert Q("7.3") * b + 2 * Q("1.415") * Q("14.6") * b / H + Q(".072") < Q("1.2")
    assert 3 * 19 + 2 * Q("1.2") + Q("7.5") * b * u < 60
    M = Q(".91")
    assert 60 * s < M * (1 - Q(".020") * s)
    assert (19 + Q(".004") * M) * s < Q(".29")
    assert Q(1, 2) - M / 6 > Q(".34") and 1 / (2 * (1 - M / 3)) < Q(".72")
    E = Q("7.5") / Q(".34")
    assert E < 2 * T * Q("3.4") ** 2 and E < T * Q("4.8") ** 2
    assert (
        E < Q("4.7") ** 2 and (Q("4.7") + Q("7.5") * u) ** 2 < Q("1.2") * Q("4.3") ** 2
    )
    assert Q("4.3") ** 2 < T * Q("4.4") ** 2
    assert 2 * Q("4.3") + 6 * s < 10 * H * T
    assert Q("5.055") < 19**2 * b * H * T * Q(".71")
    assert Q("7.5") * u < Q(".01")
    F, v, j = Q("1.61"), Q("3.4"), Q("4.8")
    assert Q(".72") * (Q(2, 3) * F + 4 * alpha * v) < 15 * H
    assert Q(".72") * (2 * F + 4 * alpha * v + Q("5.01") * beta * j) < 29 * H
    assert 2 * 20 * Q("4.4") / (lam * H) + Q("1.2") * 10 < 14
    assert 20 * F / H + Q("1.7") * 19 < 66
    assert alpha < Q(".41") * b * H * (lam - 2)
    assert Q("1.3") ** 2 < Q(".38") ** 2 * ell
    assert Q(".41") * (Q(".75") + Q(5, lam - 2) + Q(".38")) < Q(".48")
    assert F**2 * (2 * ell + 5) < 9**2
    assert Q(".48") * 29 + Q(".38") * 15 < 22
    assert Q(".48") * 14 + Q(".38") * 66 < 32
    assert 9 + 32 * s < 15 * (1 - 22 * s)
    for bound, factor in [
        (F, "1.17"),
        (Q(19, ell), "1.17"),
        (Q("4.4"), "2.78"),
        (10, "8.65"),
        (v, "4.05"),
        (j, "4.8"),
        (Q("1.7"), "1.04"),
        (Q("1.2"), ".745"),
        (Q("7.5") * u, ".074"),
    ]:
        assert bound * s < Q(factor) * R
    assert (15 * s) ** 2 < ell * (Q("2.85") * R) ** 2


def main():
    if not __debug__:
        raise RuntimeError("Enable assertions.")
    from odd_extend_bounds import chart, common, basis, moments
    from odd_extend_jets import check_hessian, enclose, frac

    common()
    assert basis.bounds()[12][0] < Q("1.397")
    assert Q(49, 108) < Q(".674") ** 2
    assert abs(moments.h(12)) / 5 < Q(".00331")
    K, S, hess, delta = chart(12)
    assert K < 111 and S < Q(".605") and hess < 15 and Q(".080") < delta < Q(".081")
    print(
        "PASS complex chart R=.030, angular bound and slope bound",
        K,
        hess,
        delta,
        flush=True,
    )
    capture()
    print(
        "PASS endpoint integrals, entropy and all chart bounds for sigma <= .015",
        flush=True,
    )
    d, lower, upper, err = check_hessian(12)
    assert d == 19 and lower > Q("8.48") and upper < Q("33.15") and err < Q(".66")
    print(
        "PASS degree 19 Hessian on radius .014, slope count on radius .0049", flush=True
    )
    lo, hi = (frac(z) * 12**9 for z in enclose(9, 5))
    assert Q("137.70") < lo < hi < Q("137.74")
    print("PASS 137.70 < 12^9 log(M_9/K_9) < 137.74 at degree five")


if __name__ == "__main__":
    main()
