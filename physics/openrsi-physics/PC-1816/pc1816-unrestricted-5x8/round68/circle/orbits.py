"""Check the rotation argument of ORBITS.md using rational arithmetic."""
from fractions import Fraction as F
from verify import cos_lower, positive


def check(m, A, low, high):
    D = F(120, m) - (120-A)
    B = 90 - F(90, m)
    assert 100 <= A <= 107 and 120-A >= D > 0 and A+D < 120
    # cos(x) = -cos(180-x) for obtuse x. These checks certify the
    # center separation bound and the final strict trigonometric gap.
    assert cos_lower(F(80)) + cos_lower(F(30)) > 1
    assert cos_lower(180-A-D) + cos_lower(F(A-60)) > 1
    assert B >= 60
    c = cos_lower(B)
    positive(lambda g: 2*g*g+(1-g)**2*(1+c*c)-1, F(0), low)
    c = cos_lower(F(A, 2))
    positive(lambda g: (2*g*g+(1-g)**2-1)*(g+(1-g)*(1+c)**2)
             + g*(1-g)**2*(1+2*c)**2, high, F(1))
    print(f"{m} inputs, unrestricted off-axis entries, g <= {low} or >= {high} OK")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Use Python without -O.")
    for m, A, low, high in [
            (5, 100, 466, 1628),
            (6, 103, 329, 2025),
            (7, 105, 244, 2270),
            (8, 107, 188, 2501)]:
        check(m, A, F(low, 10000), F(high, 10000))
