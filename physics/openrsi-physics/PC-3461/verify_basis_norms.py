"""Exact Legendre product bounds in the normalized measure dX/2.

For l=j+3, let y=(1-X)/2.  Then
   k_jj = (2l+1)(l-3)!/(l+3)! * p(y),
   p(y) = y^3 (1-y)^3 * (8 P_l'''(1-2y))^2.
The coefficients of P_l(1-2y) are (-1)^r C(l,r) C(l+r,r).
The substitution turns dX/2 into dy up to orientation.
Since k_ij^2=k_ii*k_jj, Cauchy-Schwarz gives the L2 bound for cross
terms, and their sup bound follows pointwise.

For the sup test write X=cos(theta) and F=sin^3(theta)*P_l'''(X).
The associated Legendre equation gives F''+cot(theta)*F'+R*F=0
with theta derivatives and R=l(l+1)-9/sin^2(theta). Its square F^2 is
p(y). By symmetry use 0<=y<=1/2. On [0,A] use the convex hull of the
Bernstein coefficients. On [A,1/2] we have R>0 and R' >= 0, hence
  (F^2+(F')^2/R)' = -(2*cot(theta)/R+R'/R^2)*(F')^2 <= 0.
At y=A the term (F')^2 is A*(1-A)*p'(A)^2/(4*p(A)) since
dy/dtheta=sin(theta)/2. All checks use rational arithmetic.
"""

from fractions import Fraction as F
from math import comb, factorial, gcd, isqrt


if not __debug__:
    raise RuntimeError("Run without -O to check all inequalities.")


def square(a):
    b = [0] * (2 * len(a) - 1)
    for k, x in enumerate(a):
        b[2 * k] += x * x
        for j in range(k):
            b[k + j] += 2 * x * a[j]
    return b


def diagonal(l):
    v = [
        (-1) ** (r - 3) * comb(l, r) * comb(l + r, r) * r * (r - 1) * (r - 2)
        for r in range(3, l + 1)
    ]
    p = [0] * 3 + square(v)
    for _ in range(3):
        p = [a - b for a, b in zip(p + [0], [0] + p)]
    assert len(p) == 2 * l + 1
    return p, F((2 * l + 1) * factorial(l - 3), factorial(l + 3))


def integral(p):
    d = 1
    for k in range(1, len(p) + 1):
        d = d * k // gcd(d, k)
    return F(sum(a * (d // k) for k, a in enumerate(p, 1)), d)


def sup_bound(p, l):
    # Write p(y)=F(theta)^2 with y=(1-cos(theta))/2. Use Bernstein
    # on [0,A] and F^2+(F')^2/R on [A,1/2], where R=l(l+1)-9/sin².
    a, b = 9, 2 * l * (l + 1)
    A = F(a, b)
    U = A * (1 - A)
    R = l * (l + 1) - 9 / (4 * U)
    assert 0 < A < F(1, 2) and R > 0
    # For D=deg p, represent p(A*t) in the Bernstein basis on [0,1].
    # beta_j=sum_{k<=j} binom(j,k)*p_k*A^k/binom(D,k).
    # With common denominator b^D*D! the k-th forward difference at
    # zero is the integer p_k*a^k*b^(D-k)*k!*(D-k)!.
    D = len(p) - 1
    scale = b**D * factorial(D)
    diff = []
    coeff = scale
    for k, c in enumerate(p):
        if k:
            coeff, extra = divmod(coeff * a * k, b * (D - k + 1))
            assert extra == 0
        diff.append(c * coeff)
    high = diff[0]
    for m in range(D, 0, -1):
        prev = diff[0]
        for j in range(m):
            diff[j] += diff[j + 1]
        high = max(high, diff[0])
    # d/dt p(A*t) at 1 is D*(beta_D-beta_(D-1)).
    pA = F(diff[0], scale)
    der = F(D * (diff[0] - prev), scale) / A
    assert pA > 0
    return max(F(high, scale), pA + U * der**2 / (4 * pA * R))


def sqrt_up(x):
    # Strict upper endpoint, at most 10^-12 above the exact root.
    grid = 10**12
    return F(isqrt(grid**2 * x.numerator // x.denominator) + 1, grid)


def bounds():
    """Map l=3,...,201 to rational upper bounds (L2,Linf) for i,j<=l-3.

    The L2 bound is strictly above the true maximum by at most 10^-12.
    The Linf bound is absolute. Divide by l for the coefficient of l.
    """
    out = {}
    peak_sq = peak_inf = F(0)
    for l in range(3, 202):
        p, c = diagonal(l)
        assert c * integral(p) == 1
        norm_sq = c * c * integral(square(p))
        if l == 201:
            assert norm_sq > peak_sq
        peak_sq = max(peak_sq, norm_sq)
        peak_inf = max(peak_inf, c * sup_bound(p, l))
        assert peak_sq < F("1.897") ** 2
        assert peak_inf < F("0.3811") * max(59, l)
        out[l] = sqrt_up(peak_sq), peak_inf
    assert F("1.896854954115") ** 2 < peak_sq < F("1.896854954116") ** 2
    return out


if __name__ == "__main__":
    table = bounds()
    for l, cut in [
        (59, "1.691"),
        (73, "1.729"),
        (81, "1.747"),
        (97, "1.777"),
        (121, "1.815"),
        (141, "1.840"),
        (161, "1.862"),
        (181, "1.881"),
    ]:
        assert table[l][0] < F(cut)
    print("PASS normalized L2 maximum for i,j<=198 occurs at i=j=198")
    print("PASS 1.896854954115 < maximum < 1.896854954116")
    print("PASS sup norm < 0.3811*l for 59<=l<=201 and i,j<=l-3")
