"""Rational upper-length certificates for MEDIUM_PHASE.md.

Reuse the exact polynomial, de Casteljau, and reciprocal-p checks of
verify_diagram_strip.py. Each band is tested with fresh coefficients
and empty caches. No floating point values enter a test.
"""

from fractions import Fraction as F
from importlib.util import module_from_spec, spec_from_file_location
from math import factorial
from pathlib import Path


# n, k, rho, gmax, g0, left, gc, r, A, Omega, S, scale, last M, intercept, H/b
BANDS = [
    (
        10,
        ".043837",
        ".999553",
        ".3404",
        ".3400427",
        ".326",
        ".34265",
        ".0519",
        ".566",
        "1.844",
        ".12",
        "1.1",
        "30",
        "5.860",
        ".821",
    ),
    (
        12,
        ".0438633",
        ".999753",
        ".3386",
        ".338379",
        ".328",
        ".34015",
        ".05127",
        ".5615",
        "1.84",
        ".09",
        "1.1",
        "30",
        "5.815",
        ".850",
    ),
    (
        18,
        ".04388705",
        ".9999338",
        ".33606",
        ".3358519",
        ".3305",
        ".33669",
        ".05032",
        ".5537",
        "1.834",
        ".06",
        "1",
        "55",
        "5.731",
        ".904",
    ),
    (
        26,
        ".04389325",
        ".999981",
        ".33479",
        ".3347529",
        ".3318",
        ".33523",
        ".04991",
        ".55095",
        "1.8309",
        ".06",
        "1",
        "55",
        "5.686",
        ".93",
    ),
    (
        36,
        ".04389495",
        ".9999939",
        ".33416",
        ".3341078",
        ".332",
        ".3344",
        ".04967",
        ".54995",
        "1.8287",
        ".06",
        "1",
        "70",
        "5.665",
        ".952",
    ),
]
PI0 = F("3.14159")


def check_band(data):
    spec = spec_from_file_location(
        "strip", Path(__file__).with_name("verify_diagram_strip.py")
    )
    v = module_from_spec(spec)
    spec.loader.exec_module(v)
    n = data[0]
    (k, rho, gmax, g0, left, g, R, A, omega, shift, scale, last, intercept, ratio) = (
        map(F, data[1:])
    )
    v.floor, v.rho, v.threshold, v.bound = k, rho, g, R
    v.alpha, v.omega, v.C = A, omega, A * omega
    v.shift, v.high_start = shift, (4 + shift) / 12
    v.groups = tuple((r, scale * w) for r, w in v.groups[:-1]) + ((R, last),)
    v.coefficients = list(map(v.data, v.segments))

    assert k < v.level(n)
    star = v.hom(F(1, 3))
    assert k > star * rho**3
    assert 2 * star * gmax**6 < R**3
    assert gmax > F(1, 3) and (3 * gmax - 1) ** 2 >= 1 - rho
    assert v.potential_dg(R, g0) < 0
    assert v.potential(R, g0) + (gmax - g0) * v.potential_dg(R, g0) > 0
    assert 6 * F(1, 10) - 4 + 2 * rho / (3 * F(1, 10)) > v.p0**2
    assert v.high_start > g and 0 < shift < v.p0**2
    assert left**2 < rho / 9
    assert 6 * left - 4 + 2 * rho / (3 * left) > 0
    assert v.segments[0][0] == 0 and v.segments[-1][1] == v.p0
    assert all(a[1] == b[0] for a, b in zip(v.segments, v.segments[1:]))
    for gtest in (left, g):
        for seg in v.segments:
            assert v.positive(v.integers(v.base(gtest, (1,), seg))), (gtest, seg)

    lower = v.low(None, None, F(1, 10), left)
    upper = total = prev = 0
    for r, weight in v.groups:
        assert r > prev and weight > 0
        assert 2 * k * g**6 > r**3
        assert 6 * g - 4 + 2 * r / g**3 - k * g**3 / r**2 < 0
        assert 3 * k * g**2 > (6 - 6 * r) * r**2
        assert v.potential(r, g) > 0 and v.potential_dg(r, g) > 0
        lower += v.low(r, weight, g, F(1))
        upper += v.cover(v.high, r, weight, v.high_start, F(1), F(0), 1 / v.p0)
        total += 2 * (r - prev) * weight
        prev = r
    assert prev == R

    u = shift / v.p0**2
    tail = (4 / v.p0) * (
        sum(u**i / (2 * i + 1) for i in range(8)) + u**8 / (17 * (1 - u))
    )
    integral = 2 * sum((d - c) * h + z * (d - c) ** 2 / 2 for c, d, h, z in v.segments)
    assert integral == F("2.6868") and integral + tail + total < intercept
    # Positive quadratic coefficients in j-n give the H/b_j bound
    # for all j >= n, since 1/b_j = (3(j+3)(j+4)-8)/10.
    for j, H in [(n, ratio)] + ([(22, F(".916"))] if n == 18 else []):
        C = A * (j + 1) + intercept / PI0
        assert 3 * (j + 3) * (j + 4) - 8 > 10 * H * C**2
        assert 3 * (2 * j + 7) > 20 * H * C * A
        assert 3 > 10 * H * A**2
    print(
        f"PASS n >= {n}  H/b_n > {data[-1]}  "
        f"({lower} low G intervals, {upper} high reciprocal-p boxes)"
    )


def check_smoothed():
    # Repeat the constants of verify_phase_lower.py at b <= .0141.
    b = F(".0141")
    assert F(10, 3 * 15 * 16 - 8) < b
    A, H, n = F("1.015"), F(5, 2), F("2.015")
    h, r = F("1.28"), F(".3")
    assert 1 / (1 - b) < A and 2 + b < n
    assert (4 / PI0) ** 2 * (1 + b / 4) < h**2
    assert (1 + r * h * n) * H < F("4.44")
    assert (r * h * 4 * (2 + b / 4) * H) ** 2 * A < F("7.8") ** 2
    assert (h / 4 + r * 2 * h) ** 2 * H < F("1.73") ** 2
    S = F("2.38")
    assert 1 + 4 / b < sum((S * S) ** i / factorial(i) for i in range(26))
    assert 1 - b * (F("4.44") + F("7.8") * S) > F(".67")
    print("PASS smoothed mean bound with coefficient 0.67 up to b = 0.0141")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O to check all inequalities.")
    check_smoothed()
    for band in BANDS:
        check_band(band)
