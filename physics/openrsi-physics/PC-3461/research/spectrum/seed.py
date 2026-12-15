"""Exact invariant BF sign test at every homogeneous bifurcation seed.

Uses the factored characteristic polynomial in ../durkee_reall.py.
See README.md for why these signs persist on the non-Kerr families.
"""
from fractions import Fraction as F


def sign(x,j):
    s = 4*j*(j+1)
    return (s-21*x-15)*(s*(s-10*x-14)-15*(3*x+1)**2)


def test():
    # The factor in square brackets increases and is positive at S=21X+15.
    # Above that value there are no further j's to check.
    strict, touch = {}, {}
    for n in range(16):
        x = F((n+1)*(n+6),10)
        j = 2
        while 4*j*(j+1) <= 21*x+15:
            p = sign(x,j)
            if p<0:
                strict.setdefault(n,[]).append(j)
            if p==0:
                touch.setdefault(n,[]).append(j)
            j += 1
    assert strict == {3:[4],6:[6],7:[7],9:[8],10:[9],11:[10],12:[10],
                      13:[11],14:[12],15:[12]}
    assert touch == {4:[5]}
    print('Strict seed violations below n=16',strict)
    print('Seed saturations below n=16',touch)

    # For n>=16, X>=187/5. The smallest odd integer 2j+1 >= sqrt(18X+15)
    # gives 18X+14 <= S < 18X+18+4 sqrt(18X+15) <= 21X+15.
    # X = 187/5 + y with y >= 0. Check coefficients of the two quadratics.
    x = F(187,5)
    assert min(9*(x-1)**2-16*(18*x+15),18*(x-1)-288,9)>0
    assert min(9*x*x+22*x-15,18*x+22,9)>0
    print('PASS  strict BF violation at every seed n>=16')


if __name__=='__main__':
    test()
