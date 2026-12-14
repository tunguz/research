"""Legendre moments of the last-diagonal kernel in EFFECTIVE_EVEN.md.

All norms are for dX/2 on [-1,1]. Write d=1-X^2, p=k_nn, n=l-3.
The diagonal is a polynomial p=sum a_j d^j starting at j=3. Since
   T* d^j = (sqrt(d)-d^j)/(2j-1)
by integration on each half, B=35(-p/6+T*p/2) has the exact form
   B = b(d) + s sqrt(d),
   b_j = -35 a_j(1/6+1/(4j-2)),  s = 35 sum a_j/(4j-2).
Expand b by the Legendre recurrence. The coefficients of 4 sqrt(d)/pi
are 1 at degree zero and h_j from EFFECTIVE_EVEN.md §2 at even j>=2.

For the mean-zero part B0 let c_j be its P_j coefficient. Parseval gives
   ||B0||_2^2 = sum c_j^2/(2j+1).
For rho divide c_j by lambda-j(j+1), for rho2 divide again by j(j+1)-nu.
Sum absolute coefficients for the sup bounds using |P_j|<=1. A second
bound on the finite part first changes to cosines using the generating
function of the Legendre polynomials. Both yield upper bounds because
the sup norm of each basis element is one. For rho2 the input nu is an
upper bound on the actual shift. For every j, its multiplier therefore
lies between 0 and 1/(j(j+1)-nu).

Beyond N>=2l only s sqrt(d) contributes. Removing |s| pi/4 leaves
|h_j|<=3/j^2, j(j+1)-lambda>=3j^2/4 and j(j+1)-nu>=j^2. Bound
sum_{j>N even} j^(-q) by 1/(2(q-1)N^(q-1)) by integration. This gives
the tail constants below, including 9/(16 N^4) and 1/(2 N^8) for the
squared norms of B0 and rho after removing (s pi/4)^2.

Only rational operations are used. Rounding always enlarges the bounds.
"""

from fractions import Fraction as F
from functools import lru_cache
from math import comb
from typing import NamedTuple
from verify_basis_norms import diagonal, sqrt_up


if not __debug__:
    raise RuntimeError("Run without -O to check all inequalities.")


class Estimates(NamedTuple):
    B0_l2: F
    mean_abs: F
    rho_sup: F
    rho2_sup: F
    rho_l2: F
    B0_sup: F


def up(x, grid=1 << 100):
    assert x >= 0
    return F(1 + x.numerator * grid // x.denominator, grid)


def atan_bounds(q):
    # Alternating Taylor series of arctan(1/q).
    lo = sum(F((-1) ** j, (2 * j + 1) * q ** (2 * j + 1)) for j in range(34))
    return lo, lo + F(1, 69 * q**69)


# Machin's identity pi/4 = 4 arctan(1/5) - arctan(1/239).
a, b = atan_bounds(5)
c, d = atan_bounds(239)
PI4 = (4 * a - d, 4 * b - c)


def times_x(p):
    # X P_k=((k+1)P_{k+1}+k P_{k-1})/(2k+1).
    q = [F(0)] * (len(p) + 1)
    for k, v in enumerate(p):
        if v:
            r = v / (2 * k + 1)
            q[k + 1] += (k + 1) * r
            if k:
                q[k - 1] += k * r
    return q


@lru_cache(None)
def expand(l):
    # Convert the integer polynomial in y=(1-X)/2 to y(1-y)=d/4.
    p, c = diagonal(l)
    a = []
    for j in range(l + 1):
        v = p[j]
        a.append(c * v / 4**j)
        for k in range(j + 1):
            p[j + k] -= v * (-1) ** k * comb(j, k)
    assert not any(p) and not any(a[:3])
    s = sum(35 * v / (4 * j - 2) for j, v in enumerate(a))
    b = [-35 * v * (F(1, 6) + F(1, 4 * j - 2)) for j, v in enumerate(a)]
    # Horner iteration in d acting on the Legendre coefficients.
    z = [b[-1]]
    for t in reversed(b[:-1]):
        xx = times_x(times_x(z))
        z = [v - u for v, u in zip(z + [0, 0], xx)]
        z[0] += t
    assert len(z) == 2 * l + 1 and not any(z[1::2])
    return tuple(z), s


@lru_cache(None)
def h(j):
    assert j >= 2 and j % 2 == 0
    return -F(2 * (2 * j + 1) * comb(j, j // 2) ** 2, 4**j * (j - 1) * (j + 2))


@lru_cache(None)
def weights(N):
    # The Legendre generating function gives
    # P_(2k)(cos theta) = sum_{r=0}^k (2-[r=0]) a_(k-r) a_(k+r)
    #                                         * cos(2r theta),
    # where a_j=C(2j,j)/4^j. Store these weights multiplied by 4^N.
    C = [comb(2 * j, j) for j in range(N + 1)]
    rows = []
    for k in range(1, N // 2 + 1):
        row = [
            ((2 if r else 1) * C[k - r] * C[k + r]) << (2 * (N - 2 * k))
            for r in range(k + 1)
        ]
        assert sum(row) == 4**N
        rows.append(row)
    return rows


def cosine_bound(seq, N):
    # Positive weights preserve coefficient order. Enclose each input
    # on a 2^-100 grid before summing in the common denominator.
    S = 1 << 100
    assert len(seq) == N // 2
    a = [0] * (len(seq) + 1)
    b = a.copy()
    for (lo, hi), row in zip(seq, weights(N)):
        x = lo.numerator * S // lo.denominator
        y = -((-hi.numerator * S) // hi.denominator)
        for k, c in enumerate(row):
            a[k] += x * c
            b[k] += y * c
    return F(sum(max(-x, y) for x, y in zip(a, b)), S * 4**N)


def bounds(l, nu=F(5, 2), N=512):
    """Absolute upper bounds with no l-dependent scaling."""
    nu = F(nu)
    assert l >= 3 and l % 2 == 1 and N >= 2 * l and N % 2 == 0 and nu < 6
    lam = l * (l + 1)
    poly, s = expand(l)
    left, right = [s * c for c in PI4]
    alpha = max(abs(left), abs(right))
    mean_abs = up(max(abs(poly[0] + left), abs(poly[0] + right)))
    B0_sup = up(alpha * F(3, 2 * N))
    B0_sq = up(alpha**2 * F(9, 16 * N**4))
    # Exact alternative: the squared norm of sqrt(d) is 2/3. Expand
    # ||B||² - (mean B)² using the finite polynomial and its cross
    # term with sqrt(d). The only nonrational number involved is pi.
    poly_sq = sum(v * v / (2 * j + 1) for j, v in enumerate(poly))
    cross = poly[0] + sum(poly[j] * h(j) / (2 * j + 1) for j in range(2, len(poly), 2))
    raw = poly_sq + 2 * max(left * cross, right * cross) + 2 * s * s / 3
    mean_lower = max(F(0), poly[0] + min(left, right), -poly[0] - max(left, right))
    direct_sq = raw - mean_lower**2
    rho_sup = up(alpha * F(2, 3 * N**3))
    rho_sq = up(alpha**2 * F(1, 2 * N**8))
    rho2_sup = up(alpha * F(2, 5 * N**5))
    B_seq, r_seq, t_seq = [], [], []
    for j in range(2, N + 1, 2):
        shift = j * (j + 1)
        u = poly[j] if j < len(poly) else 0
        lo, hi = sorted((u + left * h(j), u + right * h(j)))
        B_seq.append((lo, hi))
        coeff = up(max(-lo, hi))
        a, b = sorted((lo / (lam - shift), hi / (lam - shift)))
        r_seq.append((a, b))
        t_seq.append((min(a, F(0)) / (shift - nu), max(b, F(0)) / (shift - nu)))
        B0_sup += coeff
        B0_sq += up(coeff**2 / (2 * j + 1))
        r = up(coeff / abs(lam - shift))
        rho_sup += r
        rho_sq += up(r**2 / (2 * j + 1))
        rho2_sup += up(r / (shift - nu))
    B0_sq = min(B0_sq, direct_sq)
    B0_sup = min(B0_sup, cosine_bound(B_seq, N) + alpha * F(3, 2 * N))
    rho_sup = min(rho_sup, cosine_bound(r_seq, N) + alpha * F(2, 3 * N**3))
    rho2_sup = min(rho2_sup, cosine_bound(t_seq, N) + alpha * F(2, 5 * N**5))
    return Estimates(
        sqrt_up(B0_sq),
        up(mean_abs, 10**12),
        up(rho_sup, 10**12),
        up(rho2_sup, 10**12),
        sqrt_up(rho_sq),
        up(B0_sup, 10**12),
    )


if __name__ == "__main__":
    print("l", *Estimates._fields)
    for l in range(15, 32, 2):
        row = bounds(l)
        assert row.B0_l2 < F("6.790") and row.mean_abs < F("1.509")
        assert row.rho_sup * l < F("6.78")
        assert row.rho2_sup * l**2 < F("2.8")
        assert row.rho_l2 * l < F("0.633")
        assert row.B0_sup < F("3.86") * l
        units = [x * 10**12 for x in row]
        assert all(k.denominator == 1 for k in units)
        print(l, *(f"{int(k) // 10**12}.{int(k) % 10**12:012d}" for k in units))
    print("PASS odd l from 15 to 31, nu <= 5/2")
