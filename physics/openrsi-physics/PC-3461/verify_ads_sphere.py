"""Exact local algebra in ADS_SPHERE.md."""
import sympy as s


def check(lhs, rhs=0):
    value = s.factor(s.trigsimp(lhs-rhs))
    assert value == 0, value


R, A, B, Q, G, L, J = s.symbols("R A B Q G L J")
D = 6*G+L+J-4
flow = {Q: R, R: 6*G-2, A: 2*G-2+L, B: 4*G-2+J,
        G: G*A/Q, L: L*(B-2*A)/Q, J: J*(A-2*B)/Q}


def dx(expr):
    return sum(v*s.diff(expr, u) for u, v in flow.items())


energy = R*(A+B)-A**2+A*B-B**2-Q*D
check(dx(energy))
check((A-R)**2-(A-R)*(B-R)+(B-R)**2, R**2-Q*D-energy)
check(dx(R+B-2*A), 6*G+J-2*L)
check(dx(R+A-2*B), L-2*J)
check(Q*dx(Q*L)/(Q*L), R+B-2*A)
check(Q*dx(Q*J)/(Q*J), R+A-2*B)

t = s.symbols("tau", real=True)
a = 1-s.cos(t)+s.sin(t)/s.sqrt(3)
b = -2*s.sin(t)/s.sqrt(3)
U = 2*a+b
H = -b/2
check((a-1)**2+(a-1)*b+b**2, 1)
check(1+b-a, s.cos(t)-s.sqrt(3)*s.sin(t))
check(1-a-2*b, s.cos(t)+s.sqrt(3)*s.sin(t))
check(U, U**2/4+3*H**2)
du, dh, dl, dt = s.symbols("du dh log_x dtau")
flux = (2*s.diff(U, t)*dt - (1-U/2)*(du+s.diff(U, t)*dl*dt)
        + 6*H*(dh+s.diff(H, t)*dl*dt))
check(flux, -s.cos(t)*du+s.sin(t)*(2*s.sqrt(3)*dh+4*dt))

# Polar Jacobian and regular offset derivative.
angle, k, rho = s.symbols("angle k rho", positive=True)
b = rho*s.sin(2*angle)
root = s.sqrt(1-rho**2)
matrix = s.Matrix([[1, s.diff(s.log(1+b)/2, angle)], [-k, -root/(1+b)]])
check(matrix.det(), (-root+k*rho*s.cos(2*angle))/(1+b))
check(-root/k/(1+b)-root/k/(1-b), -2*root/k/(1-b**2))
print("Past cap exponents, energy, cap flux and spherical projection verified.")
