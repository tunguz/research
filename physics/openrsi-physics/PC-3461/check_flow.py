"""Exact identities for the two-axis shooting problem, C^2=1, Lambda=-1.

Requires SymPy. The calculations take place on G,P,Q>0 and use K=k^2.
They do not assume that any trajectory reaches a second regular axis.
"""

from sympy import Rational, cancel, diff, factor, symbols


def check(name, expression):
    residue = cancel(expression)
    if residue != 0:
        raise ArithmeticError(f"{name} has residual {factor(residue)}")


def derivative(expression, jets):
    return cancel(sum(diff(expression, key)*value for key, value in jets.items()))


# x is the volume coordinate. R=Q', u=(log G)', v=(log P)'.
G, P, Q, R, u, v, K = symbols("G P Q R u v K")
L = P/G
J = K/(G*P**2)
c = 6*G-2
H1 = 2*G-2+L
H2 = 2*G-L+J
D = 2*H1+H2
flow = {G: G*u, P: P*v, Q: R, R: c, u: (H1-R*u)/Q, v: (H2-R*v)/Q}


def dx(expression):
    return derivative(expression, flow)


e = R*(2*u+v)-Q*(u**2+u*v+v**2)-D
check("conservation of Qe", dx(Q*e))
check("P reconstruction", G*dx(Q*u)+2*G*(1-G)-P)
check("K reconstruction", G*P**2*dx(Q*v)-2*G**2*P**2+P**3-K)
W = dx(dx(dx(G)))/G
check("undifferentiated horizon ODE", Q*dx(W)+3*R*W+10*dx(dx(G))+P*e/(G*Q))
# Divide by A=(GP^2)^(1/3) after differentiating A times U',
# where U=log(G^2 P) and V=log(P/G).
check("monotonicity identity",
      dx(2*u+v)+(u+2*v)*(2*u+v)/3+(v-u)**2/3+e/Q)
print("PASS  Conservation, reconstruction, original ODE and monotonicity")

# At a regular axis choose x inward with Q'=1. From (Q u)'=H1,
# (Q v)'=H2 we get u=H1, v=H2 and 2u'+c u=H1' there.
axis = {Q: 0, R: 1, u: H1, v: H2}
check("axis energy", e.subs(axis))
G1 = dx(G).subs(axis)
u1 = (dx(H1).subs(axis)-c*H1)/2
v1 = (dx(H2).subs(axis)-c*H2)/2
G2 = G*(H1**2+u1)
check("axis G'", G1-P+2*G*(1-G))
check("axis G''", G2-K/(2*G*P)+2*(1-G)*(P-G))
check("axis P'", dx(P).subs(axis)-2*G*P+P**2/G-K/(G*P))
# Differentiate once more to evaluate H1''=(Q u)''' at the axis.
H1_second = derivative(dx(H1), {G: G1, P: P*H2, u: u1, v: v1}).subs(axis)
u2 = (H1_second-6*G1*H1-3*c*u1)/3
check("axis W", 3*(u2+3*H1*u1+H1**3)+10*G2)
check("axis angular constant", G*P*dx(P).subs(axis)-2*G**2*P**2+P**3-K)
print("PASS  Inward axis jets and angular constant")

# ds=dx/sqrt(Q), r=(log Q)_s, f=(log G)_s, b=(log P)_s.
# Use q=sqrt(Q) as an algebraic variable to avoid fractional powers.
q, r, f, b = symbols("q r f b")
s_flow = {G: G*f, P: P*b, q: r*q/2, r: c-r**2/2,
          f: H1-r*f/2, b: H2-r*b/2}
mapping = {Q: q**2, R: r*q, u: f/q, v: b/q}
for var, value in flow.items():
    check(f"change of variable for {var}",
          derivative(mapping.get(var, var), s_flow)-q*value.xreplace(mapping))
shell = r*(2*f+b)-f**2-f*b-b**2-D
check("energy shell", e.xreplace(mapping)-shell)
check("shell propagation", derivative(shell, s_flow)+r*shell)
check("velocity matching", diff(shell, f)+diff(shell, b)-3*(r-f-b))
print("PASS  Change to s, energy shell and scalar matching derivative")

# With t=1/r and s increasing inward, use the regular integral equations
# for Z=(log G,log P) and t*z, where z=(f,b).
t = symbols("t")
h = 1-2*c*t**2
check("time derivative", derivative(1/r, s_flow).subs(r, 1/t)-h/2)
for field, z, H in ((G, f, H1), (P, b, H2)):
    check(f"log {field} derivative", s_flow[field]/field/(h/2)-2*z/h)
    check(f"regularized {z} equation",
          derivative(z/r, s_flow).subs(r, 1/t)/(h/2)-(2*t*H-2*c*t**2*z)/h)
print("PASS  Regularized Volterra equations at either axis")

# The pointwise identity under the sixth root gives the Holder bound
# after averaging. The remaining checks concern its homogeneous RHS.
m = symbols("m")
Khom = 8*m**3*(1-m)**2*(1-2*m)
check("Holder product", G**3*L**2*J-K)
check("homogeneous saturation", Khom-m**3*(2-2*m)**2*(2-4*m))
check("homogeneous derivative", diff(Khom, m)-8*m**2*(1-m)*(1-3*m)*(3-4*m))
check("limiting upper bound", Khom.subs(m, Rational(1, 3))-Rational(32, 729))
print("PASS  Algebraic inputs to the sharp fixed-mean bound on K")
