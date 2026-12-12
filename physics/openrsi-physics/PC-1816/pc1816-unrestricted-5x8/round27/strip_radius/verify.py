"""Exact certificate for the centered-strip bounds and the sharp realization."""
from fractions import Fraction as F


def require(ok, message):
    if not ok:
        raise ArithmeticError(message)


def verify():
    # For s in [1/2, 1/sqrt(2)], the concave 3s(1-s^2) attains its
    # minimum at an endpoint. At the irrational endpoint square its value.
    require(3*F(1,2)*(1-F(1,2)**2) > 1 and F(9,8) > 1,
            "large-angle vertex branch")
    require(1/(1-F(1,2)**2) <= F(3,2) and 2 <= F(3,2)**2,
            "small-angle vertex branch and x axis")
    # At the vertex/edge transition the sign is determined by 2s-1.
    # Clearing the denominators gives a quadratic in s.
    for s in range(3):
        require(s*(1+s)-(1-s*s) == (2*s-1)*(s+1), "location of the crossing")
    # The vertex-branch crossing has R=B/(2*s*(1-s^2)).
    # Check its squared contact after clearing both positive denominators.
    for s in range(7):
        c2 = 1-s*s
        require(4*s*s*c2+(2*c2-1)**2 == 1, "vertex crossing")
    # Direct checks after substitution r at enough points for the separately
    # cleared degree-two identities in r^2.
    for r in [F(1), F(1,2), F(1,4)]:
        b, c = (1/r+r)/4, (1/r-r)/4
        t = (b-c)/(3*b+c)
        radius = 1/(2*r)+r/4
        require(radius == (3*b+c)/2 and t == r*r/(2+r*r), "slope and angle formula")
        require(radius == b+c+t*radius == (b-c)/t-radius, "tangent disk")
        require(0<t<=F(1,3) and radius+c/t >= b*t/(1-t*t), "side projection")


if __name__ == "__main__":
    verify()
    print("PASS two-strip radius bounds, angular endpoints and tangent-disk identities.")
