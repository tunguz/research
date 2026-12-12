"""Integer interval certificate for TAIL_CONNECTION.md, with no external dependencies.

All state enclosures and error bounds use units of 1/D, except for
the exact integer substitutions explicitly marked with other units.
"""

from fractions import Fraction
from math import isqrt

if not __debug__:
    raise RuntimeError("Run without -O so that all assertions are checked")

D = 1 << 128
DEG = 32
M = 19
S = 8  # unit time step 1/S
I = range(4)


def up(x, d=D):
    return -(-x//d)


def plus(x, y):
    return tuple(a+b for a, b in zip(x, y))


class Interval:
    """Real interval [lo/D, hi/D] for the initial power series."""

    def __init__(self, lo, hi=None):
        self.l, self.h = lo, (lo if hi is None else hi)

    def __add__(self, y):
        return Interval(self.l+y.l, self.h+y.h)

    def __sub__(self, y):
        return Interval(self.l-y.h, self.h-y.l)

    def __neg__(self):
        return Interval(-self.h, -self.l)

    def __rmul__(self, n):
        assert isinstance(n, int) and n >= 0
        return Interval(n*self.l, n*self.h)

    def __mul__(self, y):
        a = (self.l*y.l, self.l*y.h, self.h*y.l, self.h*y.h)
        return Interval(min(a)//D, up(max(a)))

    def __truediv__(self, y):
        assert y.l > 0
        return self * Interval((D*D)//y.h, up(D*D, y.l))

    def mag(self):
        return max(abs(self.l), abs(self.h))


def bilinear(x, y):
    g, v, r, p = x
    G, V, R, P = y
    z = 3*(p-v)*V-p*P
    return (g*V, r*(2*P-V)+z, -(r*R), r*P+z)


def prepare():
    nu0 = (isqrt(5*D*D)-D)//2
    nu = Interval(nu0, nu0+1)
    one = Interval(D)
    half = Interval(D//2)
    zero = Interval(0)
    C = {
        (1, 0): (-one, -nu, -(3*half/(nu+2*one)), -(3*half)),
        (0, 1): (one, one, half, Interval(7*D//4)),
    }
    for k in range(2, DEG+1):
        for i in range(k+1):
            j = k-i
            rhs = (zero,)*4
            for a in range(i+1):
                for b in range(j+1):
                    if 0 < a+b < k:
                        rhs = plus(rhs, bilinear(C[a, b], C[i-a, j-b]))
            lam = i*nu+j*one
            f1, f2, f3, f4 = rhs
            g = (f2+(lam-2*one)*f1+2*f3/(lam+2*one))/(
                lam*lam-2*lam+2*one-3*one/(lam+2*one))
            V = lam*g-f1
            R = (f3+3*half*g)/(lam+2*one)
            p = (f4+3*V+R)/(lam+one)
            C[i, j] = (g, V, R, p)

    # Absolute power-series norm on |a|,|b| <= 5/32.
    weights = [0] + [
        up(sum(max(v.mag() for v in C[i, k-i]) for i in range(k+1))*5**k, 32**k)
        for k in range(1, DEG+1)
    ]
    mass = sum(weights)
    tail = up(D, 10**20)
    loss = sum(x*y for k, x in enumerate(weights) for y in weights[DEG+1-k:])
    assert (DEG+1)*nu.l >= 20*D
    assert 10*(loss+2*mass*tail+tail*tail) < 14*D*tail
    assert 20*(mass+tail) < 14*D
    sides = []
    for swap in (False, True):
        poly = []
        for j in range(DEG+1):
            row = (zero,)*4
            for i in range(DEG-j+1):
                if i+j:
                    key = (j, i) if swap else (i, j)
                    row = plus(row, tuple(v*Interval(D//(8**i)) for v in C[key]))
            poly.append(row)
        rem = sum(up(max(v.mag() for v in row)*i*(i-1)*5**(i-2), 2*32**(i-2))
                  for i, row in enumerate(poly) if i >= 2)
        assert rem <= 16*D
        sides.append(poly)
    return sides


def initial(poly, center, width):
    """Variable edge coordinate = center + width * zeta, |zeta|<=2."""
    assert 0 <= center and center+2*width <= 5*D//32
    x = Interval(center)
    a = b = (Interval(0),)*4
    for row in reversed(poly):
        b = plus(a, tuple(v*x for v in b))
        a = plus(row, tuple(v*x for v in a))
    b = tuple(v*Interval(width) for v in b)
    er = max(v.h-v.l for v in a+b)
    er = 3*(3*er+up(D, 10**20)+up(64*width*width))
    return (plus((D, 0, D, D), tuple(v.l for v in a)),
            tuple(v.l for v in b), (er,)*4)


# Coefficients of 2304 times the Jacobian in e,v,w,p coordinates.
# Each entry is constant + a*e + b*v + c*w + d*p.
JAC = (
    ((-576,0,2160,0,576), (2160,2160,6408,-576,432),
     (0,0,-576,0,-768), (0,576,432,-768,1280)),
    ((-2304,0,-576,0,768), (-576,-576,-6624,-2304,-960),
     (0,0,-2304,0,3072), (0,768,-960,3072,1024)),
    ((0,-288,-216,-1152,-288), (0,-216,-2178,1440,-120),
     (-2304,-1152,1440,-4608,-384), (0,-288,-120,-384,-256)),
    ((0,0,0,0,576), (0,0,-13824,0,1008),
     (0,0,0,0,2304), (1152,576,1008,2304,0)),
)


def transform(x, base=False):
    """12 times the transformed coefficients, exactly."""
    G, V, R, p = x
    if base:
        G -= D//2
        R -= D//2
    return (24*G+3*V-9*p, 12*V-4*p, 12*R-6*G+6*V-4*p, 12*p)


def check_jacobian():
    """Recover every coefficient of JAC by exact polynomial differences."""
    def field(X):
        e, v, w, p = map(Fraction, X)
        G = Fraction(1, 2)+e/2-v/8+p/3
        V = v+p/3
        R = Fraction(1, 2)+e/4-9*v/16+w+p/3
        assert transform((G-Fraction(1, 2), V, R-Fraction(1, 2), p)) == tuple(12*t for t in X)
        z = 3*(p-V)*V-p*p
        return transform((G*V, 1-2*G+R*(2*p-V)+z, (3*G-1)/2-R*R, R*p+z))

    units = [tuple(int(i == j) for j in I) for i in I]
    zero = (0,)*4
    assert field(zero) == zero
    # JAC is affine. The centered difference is exact since the field is quadratic.
    for X in [zero]+units:
        for j, y in enumerate(units):
            high = field(plus(X, y))
            low = field(plus(X, tuple(-z for z in y)))
            for i in I:
                actual = (high[i]-low[i]) * (2304//24)
                predicted = sum(c*z for c, z in zip(JAC[i][j], (1,)+X))
                assert actual == predicted
    # Bilinear norm bound on the homogeneous quadratic terms.
    for row in JAC:
        assert sum(abs(c) for entry in row for c in entry[1:]) <= 2*5*2304
    print("PASS transformed polynomial and bilinear norm")


def polynomials(y, dy):
    """Affine trial flow, and an absolute defect bound in transformed coordinates."""
    A, B = [y], [dy]
    for k in range(M):
        x = v = r = p = X = V = R = P = 0
        for i in range(k+1):
            g, f, t, h = A[i]
            G, F, T, H = B[i]
            _, b, c, d = A[k-i]
            z = 3*(h-f)*b-h*d
            Z = 3*((H-2*F)*b+F*d)-2*H*d
            x += g*b
            v += t*(2*d-b)+z
            r -= t*c
            p += t*d+z
            X += G*b+F*A[k-i][0]
            V += T*(2*d-b)+c*(2*H-F)+Z
            R -= 2*T*c
            P += T*d+c*H+Z
        g = A[k][0]
        G = B[k][0]
        base = D if k == 0 else 0
        v += D*(base-2*g)
        V -= 2*D*G
        r += (D//2)*(3*g-base)
        R += (D//2)*3*G
        div = D*S*(k+1)
        A.append((x//div, v//div, r//div, p//div))
        B.append((X//div, V//div, R//div, P//div))
    a = [max(map(abs, row)) for row in A]
    b = [max(map(abs, row)) for row in B]
    # Polynomial residual for A+B*zeta, excluding the quadratic zeta term.
    defect = 2*D*(a[-1]+2*b[-1])
    total = 0
    for i in range(M+1):
        total += a[M-i]
        defect += 10*total*(a[i]+4*b[i])
    err = 3*(up(defect, D*S)+3*M*(M+1)//2)
    return tuple(map(sum, zip(*A))), tuple(map(sum, zip(*B))), err, A, B


def enclose(A, B, old, err):
    """Propagate the nonlinear error for |zeta|<=2 over normalized time [0,1]."""
    X = transform(A[0], True)
    widths = [sum(map(abs, v)) for v in zip(*(transform(row) for row in A[1:]))]
    size = up(max(sum(map(abs, v)) for v in zip(*(transform(row) for row in B))), 6)
    matrix = []
    for i in I:
        off = []
        for j in I:
            c, a, b, e, f = JAC[i][j]
            mid = c*12*D + a*X[0]+b*X[1]+e*X[2]+f*X[3]
            rad = abs(a)*widths[0]+abs(b)*widths[1]+abs(e)*widths[2]+abs(f)*widths[3]
            if i == j:
                diag = up(mid+rad, 2304*12*S)
            else:
                off.append((j, up(abs(mid)+rad, 2304*12*S)))
        if abs(diag) > D:
            return None
        # e^x <= 1+x+3x^2/4 and (e^x-1)/x <= 1+x/2+x^2/4, |x|<=1
        exp = D+diag+up(3*diag*diag, 4*D)
        phi = D+up(diag, 2)+up(diag*diag, 4*D)
        matrix.append((exp*old[i], phi, off))
    sup = old
    for _ in range(18):
        forcing = err + up(5*(max(sup)+size)**2, D*S)
        new = [up(a + phi*(forcing+up(sum(c*sup[j] for j, c in off))))
               for a, phi, off in matrix]
        if all(max(old[i],new[i]) < sup[i] for i in I):
            return tuple(new)
        sup = tuple(max(old[i], new[i])*17//16+1 for i in I)
        if max(sup) > D:
            return None
    return None


def exclusion(x, dx, err):
    """Return -1 for p<0, 1 for G^3 L>1/8, 2 for G>1 and 0 for inconclusive."""
    _, _, _, p = x
    P = abs(dx[3])+err[3]
    if p+P < 0:
        return -1
    e, v, w = err[:3]
    g = x[0]-D//2
    dg = abs(dx[0])+up(e, 2)+up(v, 8)+up(err[3],3)
    if g-dg > D//2:
        return 2
    if p-P <= 0 or g-dg <= -D//2:
        return 0
    E, V, W, _ = transform(x, True)
    dE,dV,dW,_ = transform(dx)
    vu = v+up(abs(V)+abs(dV), 12)
    wu = w+up(abs(W)+abs(dW), 12)
    uu = up(e, 2)+up(v, 8)+up(abs(4*E-V)+abs(4*dE-dV), 96)
    gu = abs(g)+dg
    t = (p-P)*(2*D)-4*(p+P)*wu-2*(p+P)*uu-6*vu*vu
    return int(t > 0 and (D+2*(g-dg))**3*t > gu**2*(24*D**2+64*D*gu+48*gu**2)*D)


def middle(x, dx, err):
    """Test the small box, both opposite endpoint exits, and the derivative cone."""
    for sign in (-1, 1):
        endpoint = plus(x, tuple(sign*t for t in dx))
        assert exclusion(endpoint, (0,)*4, err) == sign
    X = transform(x, True)
    dX = transform(dx)
    boxes = tuple(abs(a)+abs(b)+12*c for a,b,c in zip(X,dX,err))
    if 100*boxes[3] >= 12*D or 100**2*sum(a*a for a in boxes[:3]) >= (12*D)**2:
        return False
    dp = dX[3]-12*err[3]
    return dp > 0 and dp**2 > sum((abs(dX[i])+12*err[i])**2 for i in range(3))


def follow(poly, center, width, target=False):
    x, dx, err = initial(poly, center, width)
    for step in range(24*S+1):
        if target:
            if step == 18*S:
                return middle(x, dx, err)
        elif exclusion(x, dx, err):
            return True
        y, dy, defect, A, B = polynomials(x, dx)
        err = enclose(A, B, err, defect)
        if err is None:
            return False
        x, dx = y, dy
    return False


def exterior(poly, lo, hi, depth=0):
    center = (lo+hi)//2
    width = hi-center
    assert width > 0 and depth < 65
    if center+2*width <= 5*D//32:
        if follow(poly, center, width):
            return 1
    return exterior(poly, lo, center, depth+1)+exterior(poly, center, hi, depth+1)


def certify():
    check_jacobian()
    edge, other = prepare()
    print("PASS incoming series and remainder", flush=True)
    center = 945850283*D//(10**11)
    width = D//(2**29)
    assert 0 < center-width < center+width < D//8
    assert follow(edge, center, width, True)
    print("PASS connection bracket, endpoint exits and derivative cone", flush=True)
    print("PASS second edge", exterior(other, 0, D//8), flush=True)
    print("PASS lower edge", exterior(edge, 0, center-width), flush=True)
    print("PASS upper edge", exterior(edge, center+width, D//8), flush=True)


if __name__ == "__main__":
    certify()
