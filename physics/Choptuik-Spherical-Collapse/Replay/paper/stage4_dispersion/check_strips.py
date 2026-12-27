"""Strict, strip-specific contact margins on the five negative edge boxes.

Compute unshifted samples from the formulas in weak.tex, then use the
monomial-tested integer Bernstein transform of the mass supplement.
Only the Python standard library and that sibling source are needed.
"""
from fractions import Fraction as F
from itertools import product
from math import lcm
from pathlib import Path
from runpy import run_path


axis = run_path(str(Path(__file__).resolve().parents[1] /
                    'stage4_mass' / 'check_contact.py'))['axis']

# 1000 k_b endpoints, 1000 |q_b| floor, 1000 |W| cap, 10000 times margin
STRIPS = ((0, 470, 0, 202, 78), (470, 490, 124, 178, 170),
          (490, 500, 150, 169, 174), (500, 510, 165, 162, 177),
          (510, 520, 180, 155, 179))


def samples(i, j):
    """Sample G_ij in the order z, k_b, q_b, W, P."""
    def source(k, Q, q):
        return (2*k-1)*Q + 2*(1+k)*q**3 - 3*k*q

    cap = F(7, 20)
    for z, b in product(range(2, 36+j), range(3)):
        def D(h):
            return 1+b+(F(h, 4)-b)*z**(4+h)
        K = (1+F(i, 4))*(1+b)/D(i)-1
        X = z**(4-j)*D(j)/(1+F(j, 4))
        f = z**10
        B = F(2*(z**4-f), 3)
        for n, W, P in product(range(4), repeat=3):
            q = z**4*n+B*W+(1-z**4-B)*P
            Q = f*W+(1-f)*cap
            H = X*source(K, Q, q)-f*(source(b, W, n)+F(5, 2)*(1-X)*(cap-W))
            yield D(i)*H/((1-z)*z**(4-j))


def main():
    boxes = count = 0
    for i, j in product(range(2), repeat=2):
        values = list(samples(i, j))
        den = lcm(10000, *(v.denominator for v in values))
        data = [v.numerator*(den//v.denominator) for v in values]
        for lo, hi, floor, cap, margin in STRIPS:
            shift = margin*(den//10000)
            shifted = [v+shift for v in data]
            for half in range(2):
                radial = axis(shifted, 33+j, half, half+1, D=2, start=2)
                metric = axis(radial, 2, lo, hi)
                for a, b in ((-340, -floor), (floor, 340)):
                    edge = axis(metric, 3, a, b)
                    wave = axis(edge, 3, -cap, cap)
                    for p in range(-350, 350, 175):
                        coeff = axis(wave, 3, p, p+175)
                        if max(coeff) >= 0:
                            raise ArithmeticError(('contact', i, j, lo, half, a, p))
                        boxes += 1
                        count += len(coeff)
    if (boxes, count) != (320, 2119680):
        raise ArithmeticError('coverage')
    print(f'PASS given the joint bounds. {count} negative shifted ordinates '
          f'on {boxes} boxes. Margins {[row[-1] for row in STRIPS]} / 10000.')


if __name__ == '__main__':
    main()
