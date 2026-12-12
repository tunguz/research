"""Local algebra of SPECTRAL_COMPARISON.md. Requires SymPy."""
from sympy import cancel, symbols, diff


def check(expr):
    assert cancel(expr) == 0, expr


x, Q, R, G, A, d, L = symbols("x Q R G A d L")
S = R+2*x
X = (S**2-R**2-4*Q)/4
h = 6*Q*G
Z = h - 2*S**2/3 + 4*X
B = (R + 5*A)/3
E = R**2/4 + 3*R*A/2 - 3*A**2/4
check(E-((R+A)/2-d)**2 - (R*(A+d)-A**2+A*d-d**2))
check(E.subs(A,(R-4*x)/3) - 2*(R**2-2*R*x-2*x**2)/3)


def dx(u):
    return (diff(u,x) + R*diff(u,Q) + (6*G-2)*diff(u,R)
            + G*A*diff(u,G)/Q + (2*G-2+L)*diff(u,A))


def prime(u):
    return cancel(dx(u)/(6*G))


check(prime(X)-x)
check(prime(Z)-(2*S/3-R+A))
check(h*prime(prime(X))-(S*x-X-x**2))
check(h*prime(prime(Z))-Q*L)
check(prime(Q)/Q-R/h)
check(prime(Q*G**5)/(3*Q*G**5)-B/h)
check(prime(h)-R-A)

C1 = h*(prime(B/h)+(B/h)**2)-R*B/h+1-4/(6*G)
C0 = h/4*(B/h)**2-R*B/h+1-4/(6*G)
def bound(C):
    return cancel(C*6*G).subs(G,(4-L+E/Q)/6)
check(36*bound(C1)+16+8*L+(3*R**2-10*R*A+11*A**2)/Q)
check(18*(bound(C0)+L)+(R-A)**2/Q)
assert 3*11-5**2 > 0

# All J=0 faces with the common translation, d=2(R-x)/3.
e = (R*(A+d)-A**2+A*d-d**2).subs(d,2*(R-x)/3)
g = (4-L+e/Q)/6
check((h*prime(prime(Z)) - S*prime(Z)+Z+prime(Z)**2).subs(G,g))
a = (R-x)/3 - A
check((X-Z-Q*(L-1)-R*a-a**2).subs(G,g))
print("PASS  second symmetric functions and both comparison inequalities")
