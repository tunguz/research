"""Exact algebra for ORDER_ZERO.md. Run alongside verify_order_zero.cpp."""

from pathlib import Path
import re

import sympy as s


def check(expr):
    if s.cancel(expr) != 0:
        raise AssertionError(s.factor(expr))


x = s.symbols("x")
R = s.Rational
d = 1 - x**2
m = R(3, 14)
b = 1 - 3*m
k = 6*m/b
L = 2*(1-m)
J = 2*(1-2*m)
K0 = m**3*L**2*J
check(k - R(18, 5))
check(6 - 28*m)
check(1 - 6*R(8, 9)/(2/m) - R(3, 7))
check(R(3, 7)/b - R(6, 5))


def D(expr):
    return s.diff(expr, x)


# Mode, conjugated potential, and reference solution.
G, Q, Q1, W, W1 = s.symbols("G Q Q1 W W1")
Q2 = 6*G - 2
W2 = (6-28*G)*W/Q - 4*Q1*W1/Q
V = (16*G-2)/Q - 2*(Q1/Q)**2
check(2*(Q*Q2+Q1**2)*W + 4*Q*Q1*W1 + Q**2*W2 + V*Q**2*W)
check(V - R(10, 3)/Q - R(8, 3)*(Q2/Q - (Q1/Q)**2) - R(2, 3)*(Q1/Q)**2)
check(D(D(d**2)) + V.subs({G:m, Q:b*d, Q1:b*D(d)})*d**2)

# First integration by parts in the difference of potentials.
r, h1, h2, z, lam = s.symbols("r h1 h2 z lam")
raw = b*d**4 * (R(10, 3)/(b*d)*(1-1/r) - R(8, 3)*h2
                 - R(2, 3)*(2*D(d)*h1/d + h1**2))
T = R(10, 3)*d**3*(1-1/r+D(d)*h1-d*h1**2/14)
check(raw + R(8, 3)*b*(D(d**4)*h1+d**4*h2) - T)
y = d*(r-1)
check(z - D(d)*(r-1) - d*r*((d*z+2*x*y)/(r*d**2)))

# Linear part in r-1, derivative of D(h), and remaining spectral terms.
lin = R(10, 3)*d**3*(r-1+D(d)*r*h1)
check(R(10, 3)*(d**3-D(d**3*D(d))) + R(5, 3)*D(D(d**3))*d)
check(-R(5, 3)*k + 6)
rem = T-lin + R(10, 3)*(D(d**3*D(d))*lam*(r-1)**2 + d**3*D(d)*(r-1)*h1)
spec = R(10, 3)*(d/r+(2*d-12*x**2)*lam)
check(rem.subs(h1,(d*z+2*x*y)/(r*d**2)) + spec*y**2 + R(5, 21)*(d*z+2*x*y)**2/r**2)

# Read exactly the coefficient arrays used by the inequality checker.
cpp = Path(__file__).with_name("verify_order_zero.cpp").read_text()


def poly(name, denom):
    text = re.search(r"const Poly " + name + r" = \{([^}]+)\}", cpp)[1]
    return sum(R(int(a), denom)*x**i for i, a in enumerate(text.split(",")))


A = poly("Ap", 625)
B = poly("Bp", 1250)
p = poly("p0", 10**6)
q = poly("q0", 10**6)
t = poly("t0", 10**6)
for even in (A, B, q):
    check(even.subs(x, -x)-even)
for odd in (p, t):
    check(odd.subs(x, -x)+odd)
check(t.subs(x, 1))
check(D(b*d*D(A)) - (-8*A+6*B)/7 + 6*d**3)
check(D(b*d*D(B)) - (11*A-27*B)/7)

# Compare the full integrated-by-parts expression before and after the
# adjoint substitution. Each exponential is expanded as 1 + w + nu*w^2.
y, u, v, mu, nu, nl, nj = s.symbols("y u v mu nu nl nj")
Eu = 1+u+nu*u**2
El = 1+v-u+nl*(v-u)**2
Ej = 1-u-2*v+nj*(u+2*v)**2
H1 = 2*m*Eu - 2 + L*El
H2 = 2*m*Eu - L*El + J*Ej
Qa = D(b*d*D(A)) + b*(y*D(D(A))+z*D(A))
Qb = D(b*d*D(B)) + b*(y*D(D(B))+z*D(B))
g = 6*d**3-3*(A+B)/7
l = -11*(A-B)/7
j = -8*B/7
expterms = g*nu*u**2 + l*nl*(v-u)**2 + j*nj*(u+2*v)**2
mixed = b*(y*D(D(A))+z*D(A))*u + b*(y*D(D(B))+z*D(B))*v
check(-6*d**3*(Eu-1) + A*H1 + B*H2 - Qa*u - Qb*v + expterms + mixed)

# Storage derivative and quadratic residual.
deriv = D(p)*y**2 + (2*p+D(q))*y*z + (q+D(t))*z**2 + k*mu*u*(q*y+2*t*z)
M = -q-D(t)
ay = -p-D(q)/2
au = b*D(A)/2-k*t*mu
av = b*D(B)/2
cu = (b*D(D(A))-k*q*mu)/2
cv = b*D(D(B))/2
N = ay*y+au*u+av*v
check(mixed-deriv - (M*z**2+2*N*z-D(p)*y**2+2*y*(cu*u+cv*v)))

# Schur square in z, and the entries used by Profile::Q.
M, N, ay, au, av, Y, Z, cu, cv, g, l, j = s.symbols("M N ay au av Y Z cu cv g l j")
d0 = s.symbols("d")
Z0 = 5/(21*r**2+5*d0**2/M)
elim = -N**2/M + Z0*(2*x*y-d0*N/M)**2
zstar = -(N+R(10, 21)*d0*x*y/r**2)/(M+R(5, 21)*d0**2/r**2)
check(M*z**2+2*N*z+R(5, 21)*(d0*z+2*x*y)**2/r**2
      - elim - (M+R(5, 21)*d0**2/r**2)*(z-zstar)**2)
N = ay*y+au*u+av*v
e, f, h = 2*x-d0*ay/M, -d0*au/M, -d0*av/M
yy = Y-ay**2/M+Z*e**2
uu = g*nu+l*nl+j*nj-au**2/M+Z*f**2
vv = l*nl+4*j*nj-av**2/M+Z*h**2
yu = cu-ay*au/M+Z*e*f
yv = cv-ay*av/M+Z*e*h
uv = 2*j*nj-l*nl-au*av/M+Z*f*h
check(Y*y**2+2*y*(cu*u+cv*v) + g*nu*u**2 + l*nl*(v-u)**2+j*nj*(u+2*v)**2
      - N**2/M + Z*(2*x*y-d0*N/M)**2
      - yy*y**2-uu*u**2-vv*v**2-2*(yu*y*u+yv*y*v+uv*u*v))

# Scalar tail constants and exact doubling identities for the divided differences.
assert 2*32*12 < 160000
assert R(160000**2,100*(32*12)**2) > 500+40*12
assert R(10,3)*20*12 > 500
assert R(1,100*(32*12)**2) < R(5,21)
assert R(90,1024)**11/s.factorial(13)/(1-R(90,1024)/14) < R(1,2**66)
a, E = s.symbols("a E")
check((E**2-1)/(2*a)-(E-1)/a*(E+1)/2)
check((E**2-1-2*a)/(4*a**2)-(E-1-a)/(2*a**2)-((E-1)/a)**2/4)

# Convert (11) of BRANCH_TOPOLOGY.md to the log slope ratio.
rho, eps = s.symbols("rho eps")
tilt = -R(5,28)*rho - R(3,140)*eps
Qvar = tilt*(x**3-x)+3*eps*(x**5-x)/280
check(-(D(Qvar).subs(x,1)+D(Qvar).subs(x,-1))/(2*b)-rho)
check(11160240*tilt**2+393120*tilt*eps+8221*eps**2
      - 355875*rho**2-15210*rho*eps-R(24608,5)*eps**2)
assert 4*355875*24608 > 5*15210**2

print(f"Order-zero algebra and scalar constants verified. K_0 = {K0}.")
