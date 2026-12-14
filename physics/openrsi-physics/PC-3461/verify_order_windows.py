"""Exact arithmetic for ORDER_WINDOWS.md. Run verify_diagram_strip.py and
verify_phase_lower.py too, for the phase inequalities used in this note.
"""
from fractions import Fraction as F
from math import factorial
import verify_diagram_strip as phase

if not __debug__:
    raise RuntimeError("Assertions must be enabled")

A, L, pi_lower = F("0.54915"), F("5.642"), F("3.14159")
assert phase.alpha == A
# Independently recover the integrated upper bound from the phase data.
Q = phase.shift/phase.p0**2
tail = 4/phase.p0*(sum(Q**j/(2*j+1) for j in range(8))+Q**8/(17*(1-Q)))
gamma = 2*sum((d-c)*h + k*(d-c)**2/2 for c,d,h,k in phase.segments)
prev = 0
drift = 0
for end, weight in phase.groups:
    drift += 2*(end-prev)*weight
    prev = end
assert tail + gamma + drift < L
assert sum(F(9**j, factorial(j)) for j in range(18)) > 4001


def C(n):
    return A*(n+1) + L/pi_lower


def bound(n):
    return 1/(C(n)**2+F("0.009"))


def gap(n, q):
    j = n+q
    return F(3*(j+3)*(j+4)-8,10)-1/bound(n)


assert bound(54) < F("0.0009767")
assert phase.hom((1-bound(54))/3) > phase.floor
assert A*A > F(3, 10)  # Negative quadratic coefficient for every q.
assert F(35,40)+F("0.009") == F("0.884")
for q, stop in enumerate((76, 466, 850, 1234, 1618), 1):
    assert gap(54,q) > 0 and gap(stop,q) > 0
    for n in (54,stop):
        assert phase.hom((1-bound(n))/3) < phase.level(n+q)
    print(f"PASS M_i < U_n < K_(n+{q}) for i <= n and 54 <= n <= {stop}")
for n in range(54,77):
    assert phase.level(n) < phase.hom((1-bound(n))/3) < phase.level(n+1)
print("PASS exact order lists for 23 nonempty angular intervals")
