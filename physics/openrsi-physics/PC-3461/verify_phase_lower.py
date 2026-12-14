"""Exact arithmetic for PHASE_LOWER.md. The differential inequalities are in the note."""
from fractions import Fraction as F
from math import factorial

if not __debug__:
    raise RuntimeError("Run without -O to check all inequalities.")


def atan_partial(x, terms):
    return sum((-1)**j*x**(2*j+1)/(2*j+1) for j in range(terms))


def exp_lower(x):
    return sum(x**j/factorial(j) for j in range(26))


def hom(m):
    return 8*m**3*(1-m)**2*(1-2*m)


# Machin's identity with alternating-series bounds.
pi0 = F("3.14159")
assert pi0 < 16*atan_partial(F(1, 5), 6)-4*atan_partial(F(1, 239), 3)

# Uniform for 0 < b <= bmax. E^2 <= A*H*b*T.
bmax = F("0.01")
A, H, n = F("1.011"), F(5, 2), F("2.01")
assert 1/(1-bmax) <= A
assert 2 + bmax <= n
h, r = F("1.28"), F("0.3")
assert (4/pi0)**2*(1+bmax/4) < h**2
assert h/4 == F("0.32")
# Coefficients of b*T, b*S*T, b*S*sqrt(b*T).
assert (1+r*h*n)*H < F("4.44")
assert (r*h*4*(2+bmax/4)*H)**2 * A < F("7.8")**2
assert (h/4+r*2*h)**2 * H < F("1.73")**2
assert 401 < exp_lower(F(6)) and 6 < F("2.45")**2
assert 1-bmax*(F("4.44")+F("7.8")*F("2.45")) > F("0.76")
assert F("1.73")**2 < 4*F("0.76")
assert bmax**2*6 < F("0.002")
# The strip in TRANSITION_DIAGRAM.md.
K = hom((1+F(121,4096)**2)/3)
for b, length in [(F("0.000874"), F("106.15")), (F("0.0008731"), F("106.32"))]:
    assert hom((1-b)/3) < K
    assert 1+4/b < exp_lower(F("8.5"))
    assert length**2 * b * (1+b*b*F("8.5")) < pi0**2
print("PASS smoothed weight, B <= b + b^3 log(1+4/b), length > 106.32 at K dagger")
