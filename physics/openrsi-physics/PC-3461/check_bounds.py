"""Rational arithmetic for the uniform contraction in COUNTEREXAMPLE.md.

Every decimal below is an exact rational. The estimates, including the
derivative bounds that enter the Lipschitz constants, are proved in the note.
"""
from fractions import Fraction as F


def below(name, value, upper):
    if not value < upper:
        raise ArithmeticError(f"{name}: {value} is not below {upper}")


e = F(1, 10000)
g0, q0 = F(3, 14), F(5, 14)
lo, hi, w = F("0.21"), F("0.22"), F("1.5")
below("G lower", lo, g0-e)
below("G upper", g0+e, hi)
below("Q/(1-x^2) lower", F(1, 3), q0-3*e)
below("Q/(1-x^2) upper", q0+3*e, F("0.4"))
below("b upper", 2*(q0+3*e), F(3, 4))
below("Q prime", 2*q0+6*e, F("0.72"))
print("PASS  Dirichlet and endpoint bounds")

# Lip(log Q^3) <= 27e. The derivative of a normalized weighted
# mean costs at most twice the sup norm times the log-density variation.
R, dR = 28*e*w, 28*e*(w+1)
dalpha = dR + 2*R*27*e
below("alpha derivative", dalpha, 71*e)
factor = 3**4*F(3, 4)**3/4
below("T", factor*2*R, 720*e)
below("T derivative", factor*(dR + dalpha + 2*R*7*18*e), 1400*e)
T, dT = 720*e, 1400*e
Q, dQ = F("0.4"), 3*e
C = (Q*T+18*e)/10
dC = (dQ*T+Q*dT+18*e)/10
below("C", C, F("0.0031"))
below("beta", C/2 + hi*w/6, F("0.06"))
below("beta derivative", dC/2 + (e*w+hi)/6, F("0.041"))
dg_new = 2*F("0.041") + 2*F("0.06")*(2+27*e)
below("g contraction", dg_new, F(1, 3))
below("w contraction", dT, F(1, 3))
below("g invariant ball", 2*F("0.06"), 1)
below("w invariant ball", T, F(1, 2))
print("PASS  invariant ball and contraction factor below 1/3")

d1, d2, Qp = F("0.17")*e, F("0.34")*e, F("0.72")
below("G prime", e*(C + hi*w/2), d1)
below("G second", e*(C + hi*w), d2)
below("G third at positive amplitude", F(1, 100000), e*lo/2)
correction = Qp*d1 + Q*(d2+d1**2/lo)
pmin, pmax = F("0.32"), F("0.35")
below("P lower", pmin, 2*lo*(1-lo)-correction)
below("P upper", 2*hi*(1-hi)+correction, pmax)
dP = 2*hi*d1+2*Qp*d2+Qp*d1**2/lo
below("axis P derivative", dP, F("0.6")*e)
Kmin = pmin*(pmin*(pmin-2*hi**2)-hi*Qp*F("0.6")*e)
below("angular constant K", F("0.02"), Kmin)
print("PASS  derivative, P and K bounds for |epsilon| <= 1/10000")
