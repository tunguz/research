"""Exact scalar and arc-polynomial checks for the clean companion slope cap."""
from fractions import Fraction as F
from itertools import product


def main():
    b = F(3,5)
    determinant = b*F(1,2)
    limit = b**3/determinant
    cap = 1/(4*limit)
    if not (limit == F(18,25) > F(1,2) and cap == F(25,72)):
        raise ArithmeticError('incorrect clean radius or slope cap')

    # Both sides have degree <=2 in a and <=1 in d. Three distinct a and
    # two distinct d values determine their difference identically.
    for a,d in product((0,1,2),(0,1)):
        left = d*(3*a-1)-a*a
        right = d*(1-a)*(2*a-1)+a*a*(2*d-1)
        if left != right:
            raise ArithmeticError('arc-polynomial identity')
    print(f'PASS clean radius squared {limit}, squared slope <= {cap}, exact arc identity')


if __name__ == '__main__':
    main()
