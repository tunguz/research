"""Independent exact coefficient checks for the Round 35 chart.

This file imports no project code. A monomial is the sorted string of
the variables in its product, so e.g. 'dkkq' denotes d*k^2*q.
"""
from collections import defaultdict
from fractions import Fraction as F


class Poly:
    def __init__(self, value):
        if isinstance(value, dict):
            self.terms = {m: c for m, c in value.items() if c}
        elif isinstance(value, str) and len(value) == 1:
            self.terms = {value: F(1)}
        elif isinstance(value, (int, F)):
            self.terms = {'': F(value)} if value else {}
        else:
            raise TypeError(value)

    def __add__(self, other):
        terms = defaultdict(F, self.terms)
        for m, c in poly(other).terms.items():
            terms[m] += c
        return Poly(terms)

    __radd__ = __add__

    def __mul__(self, other):
        terms = defaultdict(F)
        for m, a in self.terms.items():
            for n, b in poly(other).terms.items():
                terms[''.join(sorted(m+n))] += a*b
        return Poly(terms)

    __rmul__ = __mul__

    def __neg__(self):
        return self * (-1)

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return other + (-self)

    def __truediv__(self, n):
        return self * F(1, n)  # n is always a nonzero integer

    def __pow__(self, n):
        if not isinstance(n, int) or n < 0:
            raise ValueError(n)
        result = Poly(1)
        for _ in range(n):
            result = result * self
        return result


def poly(value):
    return value if isinstance(value, Poly) else Poly(value)


def equal(label, lhs, rhs):
    residue = (poly(lhs)-rhs).terms
    if residue:
        raise ArithmeticError((label, residue))


def interlacing():
    """Use independent h and phase coordinate t. Clear powers of the gap squared."""
    k, d, h, t = map(Poly, 'kdht')
    x = (11+k)/2+d
    W = 10-k
    S = x+W
    y = 21-S
    H = h*h
    gap = W-x
    G = gap*gap+4*H
    delta = x*W-H
    f5 = (x-5)*(W-5)-H
    f6 = H-(x-6)*(W-6)
    f10 = (10-x)*(10-W)-H
    xi, eta = x-5, y-5
    equal('interlacing endpoints', f5+f6, 5-eta)
    equal('interlacing endpoints', f6+f10, 4*eta)
    U = delta+y*S-140
    B = -S**3+3*S*delta+21*(S*S-2*delta)-140*S+600
    equal('border norm', U, (1-k)**2/4-d*d+k*(5-k)-H)
    equal('shifted numerator', B, gap*U+2*xi*(xi-1)*(5-xi)-4*d*H)
    equal('border product', G*U**2-B**2, 4*f5*f6*f10)
    # Each expression below carries the common factor G.
    c0 = (G*U-gap*B)/2
    g0 = G*U-c0
    c2 = c0+2*G*h*t
    g2 = g0-2*G*h*t
    real = h*B+G*gap*t
    equal('border determinant', G*y*delta-x*g2-W*c2+2*h*real, 300*G)
    equal('border imaginary part', c2*g2-real**2, G*(f5*f6*f10-G**2*t*t))
    equal('border uv cofactor', W**2*c2+H*g2-2*W*h*real,
          W**2*c0+H*g0-2*W*H*B+2*G*h*delta*t)
    equal('border vw cofactor', x*x*g2+H*c2-2*x*h*real,
          x*x*g0+H*c0-2*x*H*B-2*G*h*delta*t)


def main():
    interlacing()
    k, o, d, q = map(Poly, 'kodq')
    Z = k*o
    s = (k+Z)/5
    C = 1-s
    # The two diagonals of the eigenprojectors, then the diagonal of
    # G^n from its eigenvalues. No off-diagonal formulas are assumed.
    a = [s/2+q, s/2-q, C]
    b = [(1-Z)/2+d-5*q, (1-Z)/2-d+5*q, Z]

    def diagonal(n, spectrum=(5, 6, 10)):
        l, m, h = (v**n for v in spectrum)
        return [l+(h-l)*top+(m-l)*mid for top, mid in zip(a, b)]

    x, y, W = diagonal(1)
    U, V, T = diagonal(2)
    X = (11+k)/2
    j = 15+4*o
    beta = 3-2*o
    L = 5-4*o-k
    D = (1-k)**2/4+4*Z
    M = k*L/2
    z = 20*q
    E = z-k*d
    for i, sign in enumerate((1, -1)):
        equal('diagonal G', (x, y)[i], X+sign*d)
        equal('diagonal G^2', (U, V)[i], (61+j*k)/2+sign*(11*d+z))
    equal('ww G', W, 10-k)
    equal('ww G^2', T, 100-j*k)

    # For R=G^p, |R_uv|^2=R_uu R_vv-adj(R)_ww. Then read the
    # squared iw moduli from the diagonal of R^2. adj(G^p)=adj(G)^p.
    def couplings(p):
        r = diagonal(p)
        r2 = diagonal(2*p)
        uv = r[0]*r[1]-diagonal(p, (60, 50, 30))[2]
        return uv, [r2[i]-r[i]**2-uv for i in (0, 1)]

    c2, H = couplings(1)
    c4, J = couplings(2)
    equal('|c|^2', c2, D-d*d)
    equal('|(G^2)_uv|^2', c4, (11-j*k)**2/4+704*Z-(11*d+z)**2)
    equal('sum H', H[0]+H[1], 2*M)
    for i, sign in enumerate((1, -1)):
        equal('H', H[i], M+sign*E)
        equal('J', J[i], k*(1125-404*o-j*(j*k+22*sign*d))/2
              +sign*(240-j*k)*z)
        equal('diagonal from opposite H', (U, V)[i],
              (61+20*k-k*k)/2-H[1-i]+sign*(11+k)*d)

    # Cofactors for both choices of retained coordinate.
    adj = diagonal(1, (60, 50, 30))
    eta = 10*d-z
    equal('ww cofactor', adj[2], 30+2*k*beta)
    equal('uv cofactor modulus squared', adj[0]*adj[1]-300*W,
          (5-k*beta)**2+200*Z-eta**2)
    for i, sign in enumerate((1, -1)):
        delta = adj[1-i]
        equal('elimination denominator', delta, 55-k*beta+sign*eta)
        equal('principal minor', delta, (x, y)[i]*W-H[i])
        equal('other cofactor modulus squared', delta*adj[2]-300*(x, y)[i],
              10*k*(9-16*o-k*beta**2/5+2*sign*beta*d)
              -sign*(30+2*k*beta)*z)

    # The determinant fixes the real part of the triple product.
    tau = (300-x*y*W+x*H[1]+y*H[0]+W*c2)/2
    angular = c2*H[0]*H[1]-tau**2
    products = [a[i]*b[i] for i in range(3)]
    u, v, w = products
    triangle = 4*u*v-(w-u-v)**2
    equal('triangle and triple product', angular, 100*triangle)
    # s*A and s^2*B from the eigenvector chart. Clearing s ensures
    # the identities are checked even at the singular endpoint.
    sA = s*(k-1)/2+Z
    ssB = C*Z*(s-Z)
    equal('first ellipse radius', sA**2+ssB, s*s*D)
    equal('first ellipse', s*s*triangle,
          ssB*(s*s-4*q*q)-(s*s*d-2*q*sA)**2)
    equal('first ellipse, completed square', D*triangle,
          ssB*(D-d*d)-(2*q*D-sA*d)**2)

    # In the coupling chart these are L*p, L*nu, L*mu, L^2*R^2.
    lp = 4*o*(4-k)
    ln = L*(k-1)/2+lp
    lm = 15*L+lp
    lr2 = 80*C*o*(1-4*o)
    equal('second ellipse radius', L*L*D-ln*ln, lr2)
    equal('second ellipse shift', L*tau, M*ln-L*E*d)
    drift = L*M*d-E*ln
    equal('second ellipse', L*L*angular, lr2*(M*M-E*E)-drift**2)
    equal('p parametrization of L', L*(4-k)+lp, (5-k)*(4-k))
    equal('p parametrization of R^2', lr2*((4-k)*L+lp), lp*(L-lp)*(4*L+lp))
    equal('rotated block, second coefficient', X*X-D+2*W*X-2*M, 140)
    equal('rotated block, determinant', L*W*(X*X-D)-2*M*(L*X-ln), 300*L)

    for i, sign in enumerate((1, -1)):
        P = ((x, y)[i]+W)*H[i]+tau
        equal('real coupling product', P, 11*H[i]+10*k*C
              +sign*((9-k)*z/2-10*s*d))
        equal('spectral real coupling product', 22*P, J[i]+121*H[i]-400*C*a[i])
        equal('imaginary coupling product squared', H[i]*J[i]-P**2, angular)
        equal('circle center shift', L*P-lm*H[i], sign*drift)
        equal('circle radius', L**2*J[i]-2*lm*L*P+lm**2*H[i], lr2*H[1-i])
        equal('cofactor coupling circle', L**2*(adj[i]*adj[2]-300*(y, x)[i]),
              ((lm-21*L)**2*H[i]+lr2*H[1-i]+2*sign*(lm-21*L)*drift))

    print('PASS unequal top weights, both ellipses, spectral and cofactor entries, '
          'complex phases, coupling circles and interlacing by exact polynomial expansion')


if __name__ == '__main__':
    main()
