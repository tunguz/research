"""Cut, exterior-derivative, and slope identities in ADS_MAXIMUM.md."""
import sympy as s


def check(lhs, rhs=0):
    assert s.simplify(lhs-rhs) == 0, (lhs, rhs)


q, p, y, r, G, L, J, x, k, ell = s.symbols("q p y r G L J x k ell")
D = 6*G+L+J-4
Dh = 6*G-3*L+3*J
A = q*(p/2-y)-2*(q*r-x)/3
flow = {q: r*q/2, p: D-r*p/2, y: -r*y/2-Dh/6, r: 6*G-2-r*r/2, x: q}
check(sum(s.diff(A, v)*dv for v, dv in flow.items()), q*J)

tau = s.symbols("tau")
a = 1-s.cos(tau)+s.sin(tau)/s.sqrt(3)
b = -2*s.sin(tau)/s.sqrt(3)
B = a+b-s.Rational(2, 3)
check(-k*(a+b)+2*(k+ell)/3, -k*B+2*ell/3)
check((-k*B+2*ell/3)-A.subs({q: 1, x: 0})+k*B,
      -p/2+y+2*r/3+2*ell/3)
du, db, dh, dt, dtau, dUi, dhi = s.symbols("du db dh dt dtau dUi dhi")
zeta = -s.cos(tau)*dUi+s.sin(tau)*(2*s.sqrt(3)*dhi+4*dtau)-B*dt
check(zeta.subs(tau, 0), -dUi+2*dt/3)
check(s.diff(zeta, tau).subs({tau: 0, dtau: 0}), 2*s.sqrt(3)*dhi+dt/s.sqrt(3))

lr, c = s.symbols("lr c")
for p0, y0, dp0, dh0 in [(0, y, 0, db), (p, 0, db, dh)]:
    right = 2*dp0+6*y0*dh0-(r-p0/2)*du+(-p0/2+y0+2*r/3+2*ell/3)*dt
    # Both sections have y_r = p_r = 0. Only the p=0 section has nonzero y.
    exterior_r = s.diff(right, r)+lr*s.diff(right, ell)
    check(exterior_r.subs({du: 0, dt: 0, db: 1}), 0)
    check(exterior_r.subs({du: c, dt: 1, db: 0}), -c+2*(1+lr)/3)

m = s.symbols("m")
K = 8*m**3*(1-m)**2*(1-2*m)
U = s.log(2*m**3*(1-m))
slope = s.diff(U, m)*K/s.diff(K, m)
check(s.diff(K, m), 8*m**2*(1-m)*(1-3*m)*(3-4*m))
check(3*slope/2-1, -1/(2*(3*m-1)))
print("Verified the wing primitive, regular-cut rank identities, and critical slope.")
