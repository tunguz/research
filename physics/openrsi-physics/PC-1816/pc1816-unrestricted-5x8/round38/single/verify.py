"""Exact identities and rational membership test for the joint ellipsoid bound.

Run without arguments for the checks, or pass x y h g Re(c) Im(c), in that
order, after normalizing G_ww=1 and rephasing G_uw=h, G_vw=g to be nonnegative.
Optionally append Re(rho) Im(rho) to check (4) for one chosen T.
"""
from fractions import Fraction as F
import sys


def require(ok, why):
    if not ok:
        raise ArithmeticError(why)


class Poly:
    """Integer polynomials in formal variables and their conjugates."""

    def __init__(self, x):
        if isinstance(x, str):
            self.terms = {x: 1}
        elif isinstance(x, int):
            self.terms = {'': x} if x else {}
        elif isinstance(x, dict):
            self.terms = {key: n for key, n in x.items() if n}
        else:
            raise TypeError(x)

    def __add__(self, x):
        out = dict(self.terms)
        for key, n in poly(x).terms.items():
            out[key] = out.get(key, 0) + n
        return Poly(out)

    __radd__ = __add__

    def __mul__(self, x):
        out = {}
        for first, m in self.terms.items():
            for second, n in poly(x).terms.items():
                key = ''.join(sorted(first+second))
                out[key] = out.get(key, 0) + m*n
        return Poly(out)

    __rmul__ = __mul__

    def __neg__(self):
        return -1*self

    def __sub__(self, x):
        return self+(-poly(x))

    def __rsub__(self, x):
        return poly(x)+(-self)

    def __pow__(self, n):
        require(isinstance(n, int) and n >= 0, 'bad exponent')
        result = Poly(1)
        for _ in range(n):
            result = result*self
        return result


def poly(x):
    return x if isinstance(x, Poly) else Poly(x)


def equal(lhs, rhs, label):
    residue = (poly(lhs)-rhs).terms
    require(not residue, (label, residue))


def det2(a, b, c, d):
    return a*d-b*c


def adj(matrix):
    result = []
    for i in range(3):
        row = []
        for j in range(3):
            minor = [matrix[a][b] for a in range(3) if a != j for b in range(3) if b != i]
            row.append((-1)**(i+j)*det2(*minor))
        result.append(row)
    return result


def matrix_checks():
    # Independent variables for a complex quantity and its conjugate.
    z, Z, t, T, c, C, a, A, b, B = map(Poly, 'zZtTcCaAbB')
    x, y, h, g = map(Poly, 'xyhg')
    H = ((1+t*T, -z*T, z), (-Z*t, 1+z*Z, t), (Z, T, -1))
    G = ((x,c,h), (C,y,g), (h,g,1))
    D = 1+z*Z+t*T
    R = ((-1,0,-z), (0,-1,-t), (-Z,-T,1))
    signed = adj(H)
    for i in range(3):
        for j in range(3):
            equal(signed[i][j], D*R[i][j], 'adjugate')
    equal(sum(H[0][j]*signed[j][0] for j in range(3)), -D**2, 'det H')
    equal(det2(H[0][0], H[0][1], H[1][0], H[1][1]), D, 'anchor determinant')
    trace = sum(G[i][j]*H[j][i] for i in range(3) for j in range(3))
    equal(trace, x+y-1+y*z*Z+x*t*T-c*Z*t-C*z*T+h*(z+Z)+g*(t+T), 'trace')
    for i, j, w, W in ((0,1,z,Z), (1,0,t,T)):
        # Compression to span(e_j, a e_i + b e_w), without normalizing a,b.
        uv = H[j][i]*a+H[j][2]*b
        vu = H[i][j]*A+H[2][j]*B
        vv = A*(H[i][i]*a+H[i][2]*b)+B*(H[2][i]*a-b)
        equal(det2(H[j][j], uv, vu, vv), D*(A*a-B*b+A*w*b+B*W*a),
              'local compression determinant')

    p, s, r = x*y-c*C, x+y, Poly('r')
    num = (x+r)*h*h+(y+r)*g*g+(c+C)*h*g
    M = ((y+r,-c,h), (-C,x+r,g), (h,g,s+r-1))
    cof = adj(M)
    equal(sum(M[0][j]*cof[j][0] for j in range(3)),
          (s+r-1)*(p+s*r+r*r)-num, 'scalar condition')


def scalar_checks():
    u, v, q = map(Poly, 'uvq')
    s, p, total = u**3+v**3, (u*v)**3, u+v
    # gamma = n/d and the cubic after clearing d.
    n, d = u*u*v*v, 4*total
    equal(64*s*n**3+48*p*n*n*d-p*p*d**3, 0, 'positive root')
    equal(total**2-4*u*v, (u-v)**2, 'square root bound')
    equal(s*s-4*p, (u**3-v**3)**2, 'arithmetic mean bound')
    # Per eigenline B_i = u^3, Q_i = u/(u+v).
    bi = u**3
    equal(d*bi*v*v, 4*n*u*total, 'B(I-Q)^2=4 gamma Q')
    equal(d*bi*(total+u)**2, 4*u*total*(d*bi+n), '4Q/(1+Q)^2')
    # m = (2q/(1+q)) ell and shift Q^{-1}m = (2/(1+q)) ell.
    equal((1-q)*2, 2*((1+q)-2*q), 'centering')
    equal((1+q)**2-(1-q)**2, 4*q, 'residual penalty')
    equal(64*s*(s**3)+48*p*s*s*16-p*p*16**3,
          64*(s*s-4*p)*(s*s+16*p), 's/16 substitution')



def transform_checks():
    # T = [[1,w],[W,1]], adj(T) = [[1,-w],[-W,1]].
    x, y, h, g, c, C, w, W = map(Poly, 'xyhgcCwW')
    T, V = ((1,w),(W,1)), ((1,-w),(-W,1))
    A = ((x,c),(C,y))
    d = 1-w*W
    VA = [[sum(V[i][k]*A[k][j] for k in range(2)) for j in range(2)] for i in range(2)]
    equal(VA[0][0]+VA[1][1], x+y-w*C-W*c, 'a d')
    equal(det2(*VA[0],*VA[1]), d*(x*y-c*C), 'p d^2')
    for i in range(2):
        for j in range(2):
            equal(sum(T[i][k]*V[k][j] for k in range(2)), int(i==j)*d, 'inverse')
    num = sum((h,g)[i]*V[i][j]*(h,g)[j] for i in range(2) for j in range(2))
    equal(num, h*h+g*g-h*g*(w+W), 'd ||b prime||^2')
    num = sum((h,g)[i]*VA[i][k]*V[k][j]*(h,g)[j]
              for i in range(2) for j in range(2) for k in range(2))
    equal(num, x*(h-W*g)*(h-w*g)+y*(g-w*h)*(g-W*h)
          +c*(h-W*g)*(g-W*h)+C*(h-w*g)*(g-w*h), 'd^2 b prime A prime b prime')
    # For detector e=(a,b) the selected ray is (-conjugate(b),conjugate(a)).
    a, U, b, B = map(Poly, 'aUbB')
    z, Z, v, V = map(Poly, 'zZvV')
    K = ((-1,-w,-z), (-W,-1,-v), (-Z,-V,1))
    for i, vector, r, R in ((0,(-B,0,U),z,Z),(1,(0,-B,U),v,V)):
        bra = (-b,0,a) if i == 0 else (0,-b,a)
        equal(sum(bra[j]*K[j][k]*vector[k] for j in range(3) for k in range(3)),
              a*U-b*B+U*r*b+B*R*a, 'transformed selection')
    s, a, p, t, R = map(Poly, 'saptR')
    # Reduction by R^2=p+at+t^2 after comparing squares.
    L = a*p-14*p*t+4*s*(a-s)*t-8*s*t*t
    M = 2*(p-4*s*t)
    equal((p+2*t*s)**2*(a+2*t+2*R)-4*t*(2*p+(t+R)*s)**2,
          p*(L+M*R)-4*t*s*s*(R*R-p-a*t-t*t), 'weighted trace sign')
    # a0(s-a0)=|c|^2 in the minimizing identity.
    equal(a*(s-c*W-C*w-a*d), (a*w-c)*(a*W-C)+a*(s-a)-c*C, 'minimum')


def trim(coeffs):
    while coeffs and coeffs[-1] == 0:
        coeffs.pop()
    return coeffs


def gcd(a, b):
    """Euclidean algorithm on polynomials in ascending coefficient order."""
    a, b = list(map(F, a)), list(map(F, b))
    while b:
        while len(a) >= len(b):
            factor, offset = a[-1]/b[-1], len(a)-len(b)
            for j, coeff in enumerate(b):
                a[j+offset] -= factor*coeff
            trim(a)
        a, b = b, a
    return a


def value(coeffs, r):
    result = 0
    for c in reversed(coeffs):
        result = result*r+c
    return result


def root_sign(test, coeffs):
    """Sign of a rational polynomial at the unique positive zero of test."""
    coeffs = trim(list(coeffs))
    if not coeffs:
        return 0
    # Here test is negative at zero and has a unique simple positive root.
    lo, hi = F(0), F(1)
    while value(test, hi) <= 0:
        hi *= 2
    common = gcd(test, coeffs)
    if value(common, lo)*value(common, hi) < 0:
        return 0
    while True:
        # Evaluate by interval Horner at nonnegative lo, hi.
        low = high = F(0)
        for c in reversed(coeffs):
            low = c+low*(lo if low >= 0 else hi)
            high = c+high*(hi if high >= 0 else lo)
        if low > 0:
            return 1
        if high < 0:
            return -1
        mid = (lo+hi)/2
        if value(test, mid) > 0:
            hi = mid
        else:
            lo = mid


def times(a, b):
    c = [F(0)]*(len(a)+len(b)-1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            c[i+j] += x*y
    return c


def weighted_passes(s, a, p, b2, bAb):
    """Check (4) after transforming the input to five rational invariants."""
    test = [(a-1)*p-bAb, p+(a-1)*a-b2, 2*a-1, 1]
    if test[0] >= 0:
        return True
    L = [a*p, 4*s*(a-s)-14*p, -8*s]
    M = [2*p, -8*s]
    left, right = root_sign(test,L), root_sign(test,M)
    if not left or not right or left == right:
        return left+right > 0
    L2, M2R2 = times(L,L), times(times(M,M),[p,a,1])
    diff = [L2[i]-M2R2[i] for i in range(5)]
    return left*root_sign(test,diff) > 0


def passes(x, y, h, g, real, imag, u=0, v=0):
    """Necessary condition only. Inputs are rational and rho = u + i v."""
    x, y, h, g, real, imag, u, v = map(F, (x,y,h,g,real,imag,u,v))
    s, P = x+y, x*y-real**2-imag**2
    require(x > 0 and P > 0 and min(h,g) >= 0, 'invalid rephased anchor data')
    require(P-y*h*h-x*g*g+2*real*h*g > 0, 'G must be positive definite')
    d = 1-u*u-v*v
    require(d > 0, 'rho must have modulus less than one')
    a, p = (s-2*(u*real+v*imag))/d, P/d
    b2 = (h*h+g*g-2*u*h*g)/d
    e, f = h-u*g, g-u*h
    bAb = (x*(e*e+v*v*g*g)+y*(f*f+v*v*h*h)
           +2*(real*(e*f-v*v*h*g)-imag*v*(e*h+f*g)))/(d*d)
    return weighted_passes(s,a,p,b2,bAb)


def checks():
    matrix_checks()
    scalar_checks()
    transform_checks()
    for n in range(1, 70):
        a = F(n, 34)
        require(passes(a,a,0,0,0,0) == (17*a > 8), 'axisymmetric threshold')
    require(not passes(F(1,2), F(1,2), F(1,4), 0, 0, 0), 'one coupling')
    require(passes(F(1,2), F(1,2), F(1,8), 0, 0, 0), 'weaker coupling')
    # Cube roots in ratio 1:2 give eigenvalues of B equal to u^3 and 8u^3.
    # Here gamma = u^3/3, so 9u^3 + gamma = 1 at u^3=3/28.
    f = F(3,28)
    require(not passes(f,8*f,0,0,0,0), 'unequal equality point')
    require(not passes(9*f/2,9*f/2,0,0,0,7*f/2), 'imaginary equality point')
    args = (F(1,2), F(1,2), 0, 0, F(1,4), 0)
    require(passes(*args), 'identity T example')
    require(not passes(*args,F(1,4),0), 'strict improvement')
    require(not passes(F(1,2),F(1,2),0,0,0,F(1,4),0,F(1,4)), 'imaginary rho')
    # A=(8/17)T gives equality in (4), with nonreal off-diagonal.
    f = F(8,17)
    require(not passes(f,f,0,0,f/3,f/2,F(1,3),F(1,2)), 'transformed boundary')
    print('PASS joint matrix, selections, cubic, centering, weighted trace and exact boundary checks')


if __name__ == '__main__':
    if len(sys.argv) == 1:
        checks()
    elif len(sys.argv) in (7,9):
        print('Necessary condition satisfied' if passes(*sys.argv[1:]) else 'Excluded')
    else:
        raise SystemExit('Usage: python3 -B verify.py [x y h g real_c imag_c [real_rho imag_rho]]')
