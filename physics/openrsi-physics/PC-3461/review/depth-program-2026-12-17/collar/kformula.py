"""Derive the conserved quantity K(r,G,A,u,v) of UNIFORM_SHOT (6) symbolically and check it."""
import sympy as sp
r,G,A,u,v=sp.symbols('r G A u v')
X=[r,G,A,u,v]
F=[6*G-2-r**2/2, A, r*A/2+u, r*u-G*v, 10*u-sp.Rational(3,2)*r*v]
def Ds(e): return sum(sp.diff(e,x)*f for x,f in zip(X,F))
P=r*A+u-A**2/G+2*G*(1-G)
P1=sp.together(Ds(P)); P2=sp.together(Ds(P1))
Kx=G*(P*(r/2*P1+P2)-P1**2)-2*G**2*P**2+P**3
Kx=sp.simplify(sp.together(Kx))
print('K =',Kx)
print('dK/ds =',sp.simplify(Ds(Kx)))
num,den=sp.fraction(sp.together(Kx)); print('den',sp.factor(den))
print('numerator expanded terms', len(sp.expand(num).args))
