"""Symbolic reduction and conserved form in ADS_JACOBI.md."""
import sympy as s

Q, R, u, h, G, L, J = s.symbols("Q R u h G L J")
T, a, e, b = s.symbols("T T_x e e_x")
D = 6*G + L + J - 4
Dh = 6*G - 3*L + 3*J
Dhu = 6*G - Dh/2
Dhh = 6*G + 9*(L+J)
Z = u**2/4 + 3*h**2
w = h/u
V = Dhh/6 + 2*Dh*w + 6*D*w**2
flow = {Q: R, R: 6*G-2, u: -Z, h: (-Dh/6-R*h)/Q, G: G*(u/2+h),
        L: L*(-u/2-3*h), J: J*(-u/2+3*h),
        T: a, a: -6*w*b, e: b, b: -(R*b+V*e)/Q}


def dx(expr):
    return s.factor(sum(v*s.diff(expr, z) for z, v in flow.items()))


def check(expr):
    value = s.factor(expr.subs(J, R*u-Q*Z-6*G-L+4))
    assert value == 0, value


# h denotes h_x in these volume-coordinate expressions.
dU = u*T
dh = h*T+e
dQ = R*T-2*Q*a-6*Q*w*e
check(u*dQ + 2*Q*dx(dU) - (R-Q*u/2)*dU + 6*Q*h*dh)
check(dx(dx(dU)) + u*dx(dU)/2 + 6*h*dx(dh))
check(dx(dQ*h + Q*dx(dh)) + (Dhu*dU + Dhh*dh)/6)
check(dx(dx(dQ)) - 6*G*(dU/2+dh))
check(V - Dhh/6 + 6*dx(Q*h*w))
check(V - (6-8*G+2*dx(Q*(u+dx(u)/u))))
check(dx(dx(Q*w)) + V*w + G)
check(dx(a+6*w*e) - 6*dx(w)*e)

# Cartan identity for the proper-time form on the energy shell.
# Check the contraction against the energy differential. Coordinates are q,r,U,h,p,y.
q, r, U, H, p, y, K = s.symbols("q r U H p y K")
coords = s.Matrix([q, r, U, H, p, y])
g = s.exp(U/2+H)
l = s.exp(-U/2-3*H)
j = K*s.exp(-U/2+3*H)
energy = r*p - p**2/4 - 3*y**2 - (6*g+l+j-4)
velocity = s.Matrix([q*r/2, 6*g-2-r**2/2, p, y,
                     r*p/2-p**2/4-3*y**2, -r*y/2-g+l/2-j/2])
form = q*s.Matrix([0, 0, -r+p/2, 6*y, 2, 0])
twoform = form.jacobian(coords).T-form.jacobian(coords)
assert s.expand(form.dot(velocity)) == 0
for f in velocity.T*twoform - q*s.Matrix([energy]).jacobian(coords) - q*energy*s.Matrix([[0, 0, 1, 0, 0, 0]])/2:
    assert s.simplify(f) == 0, f
assert (s.Matrix([[q, 0, 0, 0, 0, 0]])*twoform-form.T).is_zero_matrix
# Vary K, retaining x as a state.
x = s.Symbol("x")
coords = coords.col_join(s.Matrix([x, K]))
velocity = velocity.col_join(s.Matrix([q, 0]))
A = q*(p/2-y-2*r/3)+2*x/3
assert s.simplify(velocity.dot(s.Matrix([A]).jacobian(coords)) - q*j - q*energy/2) == 0
form = form.col_join(s.Matrix([0, -A/K]))
twoform = form.jacobian(coords).T-form.jacobian(coords)
res = velocity.T*twoform - q*s.Matrix([energy]).jacobian(coords)
for f in res.subs(K, (r*p-p**2/4-3*y**2-6*g-l+4)*s.exp(U/2-3*H)):
    assert s.simplify(f) == 0, f
print("Stable Jacobi equation, moments and variational two-forms verified.")
