"""Algebraic checks for ADS_FAST_CAP.md."""
import sympy as s

tau, kp, dt, du, dh, k1, a1, x1 = s.symbols("τ κ dt du dh κ1 τ1 x1")
co, si = s.cos(tau), s.sin(tau)
rt = s.sqrt(3)
alpha, beta = 1-co+si/rt, -2*si/rt
dU = (2*(1+alpha)+2+beta)/6
dH = -rt*(2+beta)/6
omega = -co*du+si*dh-(s.Rational(1,3)-co-si/rt)*dt
radial = {du: dU, dh: dH, dt: 1}
assert s.trigsimp(dU-1+co/3) == 0
assert s.trigsimp(dH+1/rt-si/3) == 0
assert s.trigsimp(omega.subs(radial)) == 0
assert s.trigsimp(s.diff(omega, tau).subs(radial)) == 0
pairing = k1*omega+kp*a1*s.diff(omega, tau)-2*x1*dt/3
regular = -pairing.subs({tau: 0, dh: 2*rt*dh})
assert s.expand(regular-(k1*(du-2*dt/3)-kp*a1*(2*rt*dh+dt/rt)+2*x1*dt/3)) == 0
coeffs = s.Matrix([s.diff(regular, u) for u in [dt,du,dh]])
assert s.simplify(coeffs.jacobian([x1,k1,a1]).det()+4*rt*kp/3) == 0
print("Verified the cap pairing with the radial variation and the full derivative map.")
