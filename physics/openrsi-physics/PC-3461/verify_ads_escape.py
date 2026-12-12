"""Algebra and asymptotic flux checks for ADS_ESCAPE.md."""
import sympy as s

rat = s.Rational


def check(lhs, rhs=0):
    assert s.factor(lhs-rhs) == 0, (lhs, rhs)


G, Q, R, L, J, f, m = s.symbols("G Q R L J f m")
# m=(log L)_x, f=(log G)_x.
E = Q*m**2/2+2*L-2*s.log(L)+J/2
flow = {G: G*f, L: L*m, J: -(3*f+2*m)*J, Q: R,
        m: (2+J-2*L-R*m)/Q}
check(sum(s.diff(E, v)*dv for v, dv in flow.items()), -(R*m**2+3*J*f)/2)

a, d, r, v, g = s.symbols("a d r v g")
R = r/v**2
u, w = R/3+a/v, 2*R/3+d/v
en = (R*(u+w)-u**2+u*w-w**2-v**(-3)*(6*g/v+L+J-4))*v**4
check(en, 2*r**2/3+v*r*a-v**2*(a*a-a*d+d*d)-6*g-v*(L+J-4))
vx = -r*v**2/3
check((vx*g/v+g*v**3*u)/vx, -3*g*a/r)
check(L*v**3*(w-2*u)/vx, 3*L*(2*a-d)/r)
check(v*(vx*a/v+v*(L-rat(4, 3)))/vx, a-3*(L-rat(4, 3))/r)
check(v*(vx*d/v+v*(J-rat(2, 3)))/vx, d-3*(J-rat(2, 3))/r)
dG, dL = s.symbols("dG dL")
check(-(R-(u+w)/2)*(3*dG+dL)-3*(u-w)*(dG+dL)/2,
      -(R-3*d/v)*dG-(a-2*d)*dL/v)

b, A, D, h = s.symbols("b A D h")
a0, d0 = b-rat(4, 3), -rat(2, 3)
g1, l1, r1 = -a0, 2*b*(b-1), 2*(1-b)
a1, d1 = -l1+a0*r1/3, d0*r1/3
g2 = -a1/2
gs = (-A+a0**2+a0*r1/3-g2)/2
r2 = -3*a1/2
rs = (6*gs+l1-3*A-r1*a0-2*r1**2/3+a0**2-a0*d0+d0**2)/4
# h denotes log(v). Check energy and the g equation through second order.
asym = {g: 1+g1*v+(g2*h+gs)*v**2, r: 3+r1*v+(r2*h+rs)*v**2,
        L: b+l1*v, a: a0+v*(a1*h+A), d: d0+v*(d1*h+D), J: 0}
for j in range(3):
    check(en.subs(asym).expand().coeff(v, j))
for j in range(2):
    gv = s.diff(asym[g], v)+s.diff(asym[g], h)/v
    check((asym[r]*gv+3*asym[g]*asym[a]).expand().coeff(v, j))

Y = A/2+2*D+2*b**2/3-5*b/3
Z = A-2*D
for z in [b, A, D]:
    def diff(expr):
        return s.diff(expr, z)
    leading = 2*diff(r1+a0+d0)-3*diff(g1)-(a0-2*d0)*diff(b)/b
    finite = (2*diff(r2*h+rs+a1*h+A+d1*h+D)
              -3*diff(g2*h+gs-g1**2/2)-(r1-3*d0)*diff(g1)
              -(a1*h+A-2*d1*h-2*D)*diff(b)/b-(a0-2*d0)*diff(l1/b))
    check(leading)
    check(finite, diff(Y)-Z*diff(b)/b)

check(d1+2*r1/9)
check(-(2*(-4*D)-D)/6, 3*D/2)
print("Verified the escape energy, infinity expansions, contact form and moment coefficients.")
