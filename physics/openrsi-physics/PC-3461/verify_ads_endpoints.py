"""Exact algebra in ADS_ENDPOINTS.md. Run with python3 -B."""
import sympy as s


def check(lhs, rhs=0):
    value = s.factor(s.trigsimp(lhs - rhs))
    assert value == 0, value


# One-sided virial formula including the boundary contribution at the origin.
a, Y, W, k = s.symbols("a Y W k")
V = 1 - a**2
D = k**2 - V/4


def dt(f):
    return s.expand(V*s.diff(f, a) + W*s.diff(f, Y) - D*Y*s.diff(f, W))


primitive = (V*Y*W - (dt(V)+V*a)*Y**2/2
             + (dt(V)*Y**2-2*V*Y*W+2*a*(W**2+D*Y**2))/4)
check(dt(primitive), V*(W-a*Y/2)**2)
check(primitive.subs(a, 0), Y*W/2)
check(primitive.subs(a, 1), (W**2+k**2*Y**2)/2)

# E_L,E_R scales, b = rho*sin(2t), z = db/dt.
L, R, b, z, d = s.symbols("L R b z d")
UL = L*(R+b*(L+R))
UR = R*(L-b*(L+R))
check(-L**2+L*(L+R)*(1+b), UL)
check(-R**2+R*(L+R)*(1-b), UR)


def angle_deriv(f):
    return -d*L/(1+b)*s.diff(f, L) + d*R/(1-b)*s.diff(f, R) + z*s.diff(f, b)


check(angle_deriv(UL)/L + angle_deriv(UR)/R)
check(angle_deriv(s.log(L/R)), -2*d/(1-b**2))
check(angle_deriv(s.log(L*s.sqrt(1+b))), (-d+z/2)/(1+b))
check(angle_deriv(UL)/(L*(L+R)),
      z+2*d*b*(R/(1-b)-L/(1+b))/(L+R))
check(s.limit(angle_deriv(UL)/L**2, R, 0), z-2*d*b/(1+b))
check(s.limit(angle_deriv(UL)/(L*R), L, 0), z+2*d*b/(1-b))
check(angle_deriv(s.log(L*R*(1+b))), (z+2*d*b/(1-b))/(1+b))

# Root equations and cusp determinant.
x, rho = s.symbols("x rho", real=True)
for sign in (1, -1):
    check(((1+sign*b)*z-2*sign*d*b).subs({b: rho*s.sin(x), z: 2*rho*s.cos(x)}),
          2*rho*s.sin(x)*(s.cot(x)+sign*rho*s.cos(x)-sign*d))

v, w, r, dr = s.symbols("v w r dr")
accel = s.Matrix([v, -s.exp(-r)*v])
jerk = s.Matrix([w, s.exp(-r)*(2*dr*v-w)])
check(s.Matrix.hstack(accel, jerk).det(), 2*v**2*dr*s.exp(-r))
print("Endpoint virial, variation, oscillation and cusp algebra verified.")
