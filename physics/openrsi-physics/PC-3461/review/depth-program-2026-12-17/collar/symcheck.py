"""Exact identities used by the block lemma (symbolic check with sympy).
Symbols: g = gamma > 0, w = omega > 0, with m = (g^2+1)/3 and the relation w^2 = (40 - 35 g^2)/12
(equivalent to gamma = sqrt(3m-1), omega = sqrt(25-35m)/2). Checks
  (1) M P = P D,  D = diag(g, -2g, [[-g/2, -w], [w, -g/2]], 0);
  (2) S^{-1} N0 S = -g/2 I + w J with S = [[1, 0], [5g/(2m), w/m]] and the (u,v) rows of P equal S on the focus columns.
The columns of P are written in closed form in block_lemma.py (function basis); this script prints them."""
import sympy as sp
g,w=sp.symbols('g w',positive=True)
m=(g**2+1)/3
rel={w**2:(40-35*g**2)/12}
def red(e):
    e=sp.expand(sp.together(e)); num,den=sp.fraction(sp.together(e))
    num=sp.expand(num)
    for k in range(8,1,-1):
        num=sp.expand(num.subs(w**k, ((40-35*g**2)/12)**(k//2)*w**(k%2)))
    return sp.simplify(num/den)
M=sp.Matrix([[-2*g,6,0,0,0],[0,0,1,0,0],[0,0,g,1,0],[0,0,0,2*g,-m],[0,0,0,10,-3*g]])
lam=-g/2+sp.I*w
e=[None]*5
e[3]=sp.Integer(1); e[4]=(2*g-lam)/m
e[2]=-e[3]/(g-lam); e[1]=e[2]/lam; e[0]=6*e[1]/(2*g+lam)
def reim(z):
    z=sp.together(sp.expand(z)); num,den=sp.fraction(z)
    dc=sp.conjugate(den); num=sp.expand(num*dc); den=sp.expand(den*dc)
    return sp.simplify(sp.re(num)/den), sp.simplify(sp.im(num)/den)
cols=[reim(z) for z in e]
exi1=[c[0] for c in cols]; exi2=[-c[1] for c in cols]
P=sp.Matrix.hstack(sp.Matrix([2/g**2,1/g,1,0,0]),sp.Matrix([1,0,0,0,0]),sp.Matrix(exi1),sp.Matrix(exi2),sp.Matrix([3/g,1,0,0,0]))
D=sp.zeros(5); D[0,0]=g; D[1,1]=-2*g; D[2,2]=-g/2; D[2,3]=-w; D[3,2]=w; D[3,3]=-g/2
R=(M*P-P*D).applyfunc(red)
print('M P - P D =', R)
S=sp.Matrix([[1,0],[5*g/(2*m),w/m]])
print('S^-1 N0 S + g/2 I - w J =', (S.inv()*M[3:,3:]*S-sp.Matrix([[-g/2,-w],[w,-g/2]])).applyfunc(red))
print('P[3:,2:4]-S =', (P[3:,2:4]-S).applyfunc(red))
print('focus columns (rho,g,a rows):')
for i in range(3): print(' ',i, sp.simplify(exi1[i]), '|', sp.simplify(exi2[i]))
