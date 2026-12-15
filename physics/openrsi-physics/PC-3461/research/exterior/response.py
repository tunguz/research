"""All-order stationary exterior response at an equal-spin bifurcation.

This file verifies rational identities with symbolic s, not a numerical
integration. See matching.md for the gauge and response.md for the proof.
"""
import sympy as sp

s, y, t, R = sp.symbols('s y t R')
c = 1+3*s
L = 6+10*s
M = 2*s*(1+s)**2
d = s**2*(1+2*s)
e = M*d                       # square of the physical M a
I = sp.eye(3)
E = sp.diag(0,0,1)
D = sp.diag(1,0,-1)
T = sp.Matrix([[1,0,0],[-1/(s*s+d),1,0],[1/s,-2*s*s,1]])
S = sp.diag(y,1,1/y)*T


def equal(matrix):
    for entry in matrix:
        v = sp.cancel(entry)
        if v != 0:
            raise ArithmeticError(sp.factor(v))


def comm(A,B):
    return A*B-B*A


def operators():
    # These are affine in the compact radial coordinate t.
    Z0 = sp.Matrix([[2*s,-4*s**3*(s+1)**2*(2*s+1),0],
                    [0,2*s,-1],[-1/(s**2*(s+1)),-6*s*(s+1),-4*s]])/c
    Z1 = sp.Matrix([[1,0,0],[0,1,0],[0,-2,-2]])
    C0 = sp.Matrix([[0,0,0],[0,0,0],[-3/(s**2*(s+1)),-12*s*(s+1),-6*s]])/c
    C1 = sp.Matrix([[0,0,0],[0,0,0],[0,-6,-6]])
    return (1-t)*Z0+t*Z1,(1-t)*C0+t*C1


def frame():
    # Congruence scaling by diag(1/(M a),1,1) precedes the S conjugation.
    x = y+s
    B = y**2*(y+c)
    gram = sp.Matrix([[(-x-1+M/x)/e,-1/x],[-1/x,x+d/x]])
    w = sp.Matrix([-1/x,-x+d/x,-1])
    H = sp.diag(gram,0)-x/B*w*w.T
    J = sp.Matrix([[d+M+x**2,-2*e,0],[2,-d-M+x**2,-1],
                   [-2*(3*x+1),-2*(-3*d*x-2*d+x**3),-2*x**2]])
    equal(B*H.diff(y)-H*J)
    equal(J.diff(y)-6*B*(E*H-sp.trace(E*H)*I/3))
    Z,C = operators()
    Si = S.inv()
    equal(y*S.diff(y)*Si-D)
    equal(S*J*Si/(y*(y+c))-Z.subs(t,y/(y+c)))
    equal(6*y*y*S*E*H*Si-C.subs(t,y/(y+c)))
    print('PASS  congruence, radial frame and reduced coefficients')
    return (Si.T*H*Si).applyfunc(sp.factor)


def horizon():
    Z,C = [A.subs(t,0) for A in operators()]
    a = sp.Matrix(sp.symbols('a:18'))
    Y,P = [sp.Matrix(3,3,a[i:i+9]) for i in (0,9)]
    lhs = P-comm(Z-D,Y)
    rhs = -P+comm(D,P)+L*Y/c+Z*sp.trace(Z*Y)/2+C*Y-sp.trace(C*Y)*I/3
    A = sp.Matrix(list(lhs)+list(rhs)).jacobian(a)
    p = sp.Symbol('p')
    b = p*(p+1)
    H = c**2*b**2-(132*s**2+122*s+26)*b+388*s**2+436*s+120
    Q = c**2*b**2-(78*s**2+68*s+14)*b+100*s**2+100*s+24
    expected = b*(c*b-L)**2*H*Q**2/c**8
    equal([A.charpoly(p).as_expr()-expected])
    for i in range(1,5):
        print('p =',i,'factors',*(sp.factor(f.subs(p,i)) for f in [c*b-L,H,Q]))
        for f in c*b-L,H,Q:
            if i==3 and f==H:
                assert not sp.sqrt(sp.discriminant(f.subs(p,3),s)).is_integer
            else:
                coefficients = sp.Poly(f.subs(p,i),s).coeffs()
                assert all(v>0 for v in coefficients) or all(v<0 for v in coefficients)
    for f in c*b-L,H,Q:
        assert all(v>0 for v in sp.Poly(f.subs(p,p+5),s,p).coeffs())
    print('PASS  18-dimensional indicial polynomial and nonresonance for rational s>0')


def closed_form():
    # Y = Y0 + t Y1 + t^2 Y2 + A t^3/(1-t) + R(t) H3.
    # R(t) = sum_{j>=3} t^j/(j(j+1)) on 0 <= t < 1.
    u,v = s+1,2*s+1
    Y0 = sp.Matrix([[1,0,0],[-3/(2*s**3*u**2),-2,0],
                    [3/(s**3*u),6*u,1]])
    Y1 = sp.Matrix([
        [-(13*s+7)/(2*u),-6*s**3*u*v,0],
        [9/(4*s**3*u**2),(s**2-5*s-3)/(s*u),-3*v/(2*s*u)],
        [-3*(s+2)/(2*s**3*u**2),3*(s**2+4*s+2)/s,(11*s+6)/(2*s)]])
    Y2 = sp.Matrix([
        [-(11*s**2+29*s+12)/(12*s*u),-s**2*v*(8*s**2+23*s+9),-s**2*v*(13*s+7)/2],
        [-3/(4*s**3*u**2),-(11*s**2-43*s-24)/(12*s*u),3*v/(2*s*u)],
        [-3/(2*s**2*u**2),(13*s**2+31*s+12)/(2*u),(11*s**2-7*s-6)/(6*s*u)]])
    A = sp.zeros(3)
    A[0,1] = -3*s*u*v*c**2
    H3 = (5*s+2)*(5*s+3)*sp.Matrix([
        [1/(2*s*u),6*s**2*v,-3*s*v],
        [0,1/(2*s*u),0],[0,3/u,-1/(s*u)]])
    return Y0+t*Y1+t*t*Y2+A*t**3/(1-t)+R*H3


def check_solution(h):
    Z,C = operators()
    Y = closed_form()
    equal([Y.trace(),*(Y.subs({t:0,R:0}).diagonal()-sp.Matrix([[1,-2,1]]))])
    # Using the power series for R, t(1-t) R' = -R + t^3/3.
    def dot(A):
        return t*(1-t)*A.diff(t)+(t**3/3-R)*A.diff(R)
    P = (dot(Y)+comm(Z-D,Y)).applyfunc(sp.cancel)
    equal(dot(P)+(1+t)*P-comm(D,P)-L*(1-t)*Y/c
          -Z*sp.trace(Z*Y)/2-C*Y+sp.trace(C*Y)*I/3)
    h = h.subs(y,c*t/(1-t)).applyfunc(sp.cancel)
    equal(h*Y-Y.T*h)
    print('PASS  exact solution, regular horizon amplitude, symmetry and trace')
    # X = S^-1 Y S. The (1,2) entry before time rescaling is X12/(M a).
    X = (S.inv()*Y.subs(t,y/(y+c))*S).applyfunc(sp.cancel)
    X12 = sp.limit(X[0,1],y,sp.oo)
    X13 = sp.limit(y*X[0,2],y,sp.oo)
    equal([X12+3*s*(s+1)*(2*s+1)*c,X13])
    print('PASS  scaled X12 at infinity =',sp.factor(X12))
    print('PASS  physical off-diagonal boundary response = 3(1+3s)*sqrt((1+2s)/(2s))')
    for j in (3,4):
        val = sp.Rational(j*(j+1)-6,10)
        print('ell',j,'response',(-X12/sp.sqrt(e)).subs(s,val).evalf(14))


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Leave assertions enabled.')
    h = frame()
    horizon()
    check_solution(h)
