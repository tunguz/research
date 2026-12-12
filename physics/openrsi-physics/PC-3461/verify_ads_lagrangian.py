"""Cap gradient and exactness checks for ADS_LAGRANGIAN.md."""
import sympy as s


def check(lhs, rhs=0):
    assert s.simplify(lhs-rhs) == 0, (lhs, rhs)


U, tau, H, t = s.symbols("U tau H t")
dU, dtau, dH, dt = s.symbols("dU dtau dH dt")
kappa, V, lam = s.symbols("kappa V lam")
a = 1 - s.cos(tau) + s.sin(tau)/s.sqrt(3)
b = -2*s.sin(tau)/s.sqrt(3)
B = a+b-s.Rational(2, 3)
alpha = -s.cos(tau)*dU+s.sin(tau)*(2*s.sqrt(3)*dH+4*dtau)
zeta = alpha-B*dt
check(zeta.subs(tau, 0), -dU+2*dt/3)
check(s.diff(zeta, tau).subs({tau: 0, dtau: 0}), 2*s.sqrt(3)*dH+dt/s.sqrt(3))

duR = dU-2*dt/3
duL = V*dt-kappa*duR
X1 = duL-lam*duR
P1 = -1/(kappa+lam)
P2 = V/(kappa+lam)
check(P1*X1+P2*dt, duR)
check(s.diff(P1, kappa)*s.diff(P2, V), 1/(kappa+lam)**3)
print("Angular covectors and exact immersion algebra verified.")
