"""Exact scalar-sector calculation for equal-spin MP-AdS5.

Run with Python 3 and SymPy. See research/literature.md.
Source: Durkee & Reall, arXiv:1012.4805, (B.58) with N=1, m=0, kappa>=2.
The result concerns the angular operator, without metric reconstruction.
"""
from sympy import Matrix, Rational, diff, eye, factor, prod, sqrt, symbols


def equal(lhs, rhs):
    difference = factor(lhs - rhs)
    if difference != 0:
        raise ArithmeticError(difference)


def main():
    x, S, z, mu = symbols("x S z mu")
    k, n = symbols("k n", integer=True)

    # x=r_+^2/ell^2.  L2 is the AdS2 radius, ell is the AdS5 radius.
    # (3.4), (3.9), (3.10), (B.8), (B.39), (3.22).
    lam = -4*x                        # Lambda r_+^2
    scale = 4 + 12*x                  # r_+^2/L2^2
    b = 2*(1 + x)                     # B^2/r_+^2
    e = (lam + scale)/2               # r_+^2/E^2
    equal(lam, -2*e + 2*b)
    equal(lam, 4 - 2*b)
    d = e + b                         # z = xi r_+^2/L2^2
    zb = d/z                          # conj(z)
    u = sqrt(S)                       # S = 4 k(k+1)
    spec = 4*k*(k+1)

    # M = r_+^2 O^(2)/L2^2.  Remove h^{+-} as prescribed after (B.60).
    D = S - 8
    A = 2*lam + 12*b + 4*e
    C = lam + 2*e + 10*b
    M = D*eye(5) + Matrix([
        [A,       2*zb*u, 2*z*u, 0,      0],
        [3*z*u,   C,      0,     D*zb/u, 0],
        [3*zb*u,  0,      C,     0,      D*z/u],
        [0,       4*z*u,  0,     0,      0],
        [0,       0,      4*zb*u, 0,     0],
    ])
    F, G = D + A, D + C
    Q = (G-mu)*(D-mu) - 4*D*d
    P = (F-mu)*Q - 12*S*d*(D-mu)
    equal((M - mu*eye(5)).det(method="berkowitz"), Q*P)
    equal(Q.subs(mu, 0), S*D)
    equal(P.subs(mu, 0), S*D*(S - 24 - 40*x))

    # Check all five eigenvalues against the flat limit (3.30), omitting
    # the fourth of the six entries in that equation when N=1.
    flat = (Q*P).subs({S: spec, x: 0})
    equal(flat, prod(4*(k+j)*(k+j+1)-mu for j in range(-2, 3)))

    # Simplicity and transversality of the zero.  P_mu < 0 and P_x < 0.
    xc = (S - 24)/40
    equal(diff(P, mu).subs(mu, 0).subs(x, xc),
          -(S*D + 12*d*(S+8+24*x)).subs(x, xc))
    equal(diff(P, x).subs(mu, 0), -40*S*D)

    # Effective BF threshold in the same separation problem, (2.32).
    # Q>0 for mu<=0. The derivative below is strictly negative there.
    equal(diff(P/Q, mu), -1-12*S*d*((D-mu)**2 + 4*D*d)/Q**2)
    bf = P.subs(mu, -scale/4)
    second = S**2 - (10*x+14)*S - 15*(3*x+1)**2
    equal(bf, (S - 21*x - 15)*second)
    left = (S-15)/21
    right = (sqrt(640*S*(S-9)) - 10*S - 90)/270
    equal(second.subs(x, left), 32*(S-15)*(S+6)/147)
    equal(second.subs(x, right), 0)
    equal(left.subs(S, 24), Rational(3, 7))
    equal(right.subs(S, 24), Rational(5, 9))

    # Homogeneous horizon metric in Ric=-g units, ell^2=4.
    a = n*(n+7)
    warp = (a+6)/(3*a+28)
    t = 1/warp
    horiz = 4/(t-3)
    fibre = 8*(t-2)/(t-3)**2
    xs = factor(horiz/4)
    equal(xs, warp/(1-3*warp))
    equal((spec-24-40*x).subs(k, n+3), 4*(a+6-10*x))
    equal(xs, xc.subs(S, spec).subs(k, n+3))
    equal(fibre/horiz, b.subs(x, xs))
    ratio = horiz/fibre
    equal(-fibre, 4/ratio - 2/ratio**2)  # Bahuaud et al., (A.5)
    equal(xs.subs(n, 0), Rational(3, 5))
    print("PASS  det(M) = [S(S-8)]^2 (S-24-40x)")
    print("PASS  flat spectrum (3.30), simple downward zero for k>=3")
    print("PASS  BF threshold polynomial and k=2 interval (3/7, 5/9)")
    print("PASS  horizon Jacobi factor and equal-spin seed x =", xs, "at k=n+3")


if __name__ == "__main__":
    main()
