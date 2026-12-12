"""Regular-shooting covector and fixed-v endpoint signs for ADS_ISOLAS.md."""
import sympy as s


def check(lhs, rhs=0):
    assert s.trigsimp(s.simplify(lhs-rhs)) == 0, (lhs, rhs)


k, tau, ell, e = s.symbols("k tau ell e")
C, S = s.cos(tau), s.sin(tau)
a, b = 1-C+S/s.sqrt(3), -2*S/s.sqrt(3)
B = a+b-s.Rational(2, 3)
A = 1/(k*C)
Z = A*(2*(ell+1)/3-k*B)
p = S/C
dt, dH, dU = s.symbols("dt dH dU")
dUr = p*dH-A*dU+Z*dt
check(dU-2*dt/3, k*(-C*dUr+S*dH-B*dt)+2*ell*dt/3)
check(s.diff(A, k), -A/k)
check(s.diff(Z, ell), 2*A/3)

dF = dUr.subs({dU: 0, dt: 0, dH: 2*s.sqrt(3)*e})/2+e
dP = -2*e
dl = dP-dF
dv = 1+b-a
dxi = -dl/dv
check(dv, C-s.sqrt(3)*S)
check(dv+(2*a-b), 1+a)
check(dv-3*b, 1-a-2*b)
check(2*dF-dP+(2*a-b)*dxi, 2*(3*C+s.sqrt(3)*S-1)*e/(C*dv))
check(-3*dP-3*b*dxi, 6*e/(C*dv))

c1, c2, Dh = s.symbols("c1 c2 Dh")
pu, pt = -c1*p, -c2*p
check(-pu*Dh/(p*Dh), c1)
check(-pt*Dh/(p*Dh), c2)
print("Verified the angular gradient tests and both sign multipliers.")
