"""Local and asymptotic oscillator identities in ADS_CRITICAL.md."""
import sympy as s


def check(lhs, rhs=0):
    assert s.factor(lhs - rhs) == 0, (lhs, rhs)


gamma, omega, a, q, u, h, y, R, I, m = s.symbols("gamma omega a q u h y R I m")
lam = omega**2 + gamma**2/4
check(lam.subs({omega**2: (25-35*m)/4, gamma**2: 3*m-1}), 6-8*m)
b = a**2-gamma**2
E = y**2+lam*h**2
flow = {q: u, u: gamma**2*q, h: y, y: -u*y/q-lam*h}


def dot(expr):
    return sum(d*s.diff(expr, v) for v, d in flow.items())


check(dot(u**2-gamma**2*q**2))
check(dot(E), -2*u*y**2/q)
check(dot(u*E+gamma**2*q*h*y), -2*(u**2-gamma**2*q**2)*y**2/q)
z = s.sqrt(q)*h
check(dot(dot(z))+(omega**2+(u**2-gamma**2*q**2)/(4*q**2))*z)
check((u*E+gamma**2*q*h*y-gamma*(dot(z)**2+omega**2*z**2)).subs(u, gamma*q))

# Varying the start of the translated oscillator with a'=-b
z0 = h
dz0 = y+a*h/2
var0 = -dz0
dvar0 = -b*h/2+(omega**2+b/4)*h
W = z0*dvar0-dz0*var0
check(W, E+a*h*y)
phase = (W/(omega*R**2)-omega)/b
corrected = phase-omega/(gamma*(a+gamma))
rhs = -(E-2*a*I/3)/(gamma**2*omega*R**2)
relation = gamma*omega**2*R**2 - a*E - gamma**2*h*y + 2*b*I/3
check((corrected-rhs)*b*gamma**2*omega*R**2, -a*relation)

# At the lower homogeneous point the regular line has nonzero speed.
mu, lamlo = s.symbols("mu lamlo", positive=True)
check(s.diff(-s.atan(a/mu)/mu, a), -1/(a**2+mu**2))
check((h*(-lamlo*h-a*y)-y*y).subs(a, 0), -lamlo*h**2-y**2)
print("Verified the homogeneous oscillator, energy identity and strict phase formula.")
