"""Prove the strict divided contact inequality on the displayed joint boxes.

Standard library only. No stored ordinates, polynomial coefficients, or
other checkers are inputs. This verifies the sign given the joint edge
enclosures in the supplement, not the enclosures themselves.
"""
from fractions import Fraction as F
from functools import lru_cache
from itertools import product
from math import comb, factorial, lcm
from operator import mul


# Bounds on 1000 times k_b (lower/upper), |n_b| (lower), |W| (upper).
STRIPS = ((0, 470, 0, 202), (470, 490, 124, 178),
          (490, 500, 150, 169), (500, 510, 165, 162),
          (510, 520, 180, 155), (520, 525, 197, 144),
          (525, 530, 208, 137), (530, 536, 221, 128))


def require(condition, message):
    if not condition:
        raise ArithmeticError(message)


def source(k, Q, q):
    return (2*k-1)*Q + 2*(1+k)*q**3 - 3*k*q


def samples(j, ell):
    """Evaluate D_j H / ((1-z) z^(4-ell)) + 1/1000 on the integer grid."""
    L = F(7, 20)
    values = []
    for z, k in product(range(2, 36+ell), range(3)):
        def D(i):
            return 1+k+(F(i, 4)-k)*z**(4+i)
        K = (1+F(j, 4))*(1+k)/D(j)-1
        X = z**(4-ell)*D(ell)/(1+F(ell, 4))
        f = z**10
        B = F(2*(z**4-f), 3)
        for n, W, p in product(range(4), repeat=3):
            q = z**4*n+B*W+(1-z**4-B)*p
            Q = f*W+(1-f)*L
            H = X*source(K, Q, q)-f*(source(k, W, n)+F(5, 2)*(1-X)*(L-W))
            values.append(D(j)*H/((1-z)*z**(4-ell)) + F(1, 1000))
    denominator = lcm(*(v.denominator for v in values))
    return [v.numerator*(denominator//v.denominator) for v in values]


@lru_cache(None)
def transform(d, a, b, D, start):
    """Integer homogeneous Lagrange map for the interval [a/D, b/D]."""
    require(d > 0 and a < b and D > 0, 'invalid interval')
    columns = []
    for i in range(d+1):
        coeff = [(-1)**(d-i)*comb(d, i)]
        for m in range(d+1):
            if i == m:
                continue
            # Multiply by (a-node*D)+(b-node*D)*s.
            node = start+m
            lo, hi = a-node*D, b-node*D
            coeff = [lo*x+hi*y for x, y in zip(coeff+[0], [0]+coeff, strict=True)]
        columns.append(coeff)
    rows = tuple(zip(*columns, strict=True))
    # Check all basis monomials against the binomial expansion of
    # d! D^(d-r) (a+b*s)^r (1+s)^(d-r), independently of Lagrange.
    for r in range(d+1):
        powers = [(start+i)**r for i in range(d+1)]
        for k, row in enumerate(rows):
            expected = factorial(d)*D**(d-r)*sum(
                comb(r, h)*a**(r-h)*b**h*comb(d-r, k-h)
                for h in range(max(0, k-d+r), min(k, r)+1))
            require(sum(map(mul, row, powers)) == expected, 'monomial identity')
    return rows


def axis(data, d, a, b, D=1000, start=0):
    """Transform the first axis and put the new coefficient axis last."""
    matrix = transform(d, a, b, D, start)
    stride, rem = divmod(len(data), d+1)
    require(stride > 0 and rem == 0, 'tensor length')
    blocks = [data[i*stride:(i+1)*stride] for i in range(d+1)]
    return [sum(map(mul, row, line)) for line in zip(*blocks, strict=True)
            for row in matrix]


def main():
    boxes = count = 0
    for j, ell in product(range(2), repeat=2):
        data = samples(j, ell)
        require(len(data) == (34+ell)*3*4**3, 'sample count')
        for half in range(2):
            # Samples start in the order z,k_b,n_b,W,p_0.
            radial = axis(data, 33+ell, half, half+1, D=2, start=2)
            for lo, hi, low_n, cap in STRIPS:
                metric = axis(radial, 2, lo, hi)
                for na, nb in ((-340, -low_n), (low_n, 340)):
                    edge = axis(metric, 3, na, nb)
                    wave = axis(edge, 3, -cap, cap)
                    for a in range(-350, 350, 175):
                        coeff = axis(wave, 3, a, a+175)
                        require(max(coeff) < 0, ('contact', j, ell, half, lo, na, a))
                        boxes += 1
                        count += len(coeff)
    require((boxes, count) == (512, 3391488), 'coverage')
    print(f'PASS given the joint boxes. All {count} shifted coefficients '
          f'are strictly negative across {boxes} boxes.')


if __name__ == '__main__':
    main()
