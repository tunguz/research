"""Exact polynomial checks for the marginal formulas and the band junctions.

All identities reduced here have degree at most four in EACH of k, y, d.
Five distinct rational nodes per variable prove equality by interpolation.
This check complements the closed interval and sphere covers.
"""
from fractions import Fraction as F
from itertools import product


def check(k, y, d):
    # Z=|b_w|^2, y=Z/k, and the squared u and v components of b
    # are (1-Z)/2 +/- d. Both signs of d occur on the grid.
    Z = k*y
    s = (k+Z)/5
    C = 1-s
    bu, bv = (1-Z)/2+d, (1-Z)/2-d
    L, B = 15+4*y, 3-2*y
    for power in (1, 2):
        # Determine the squared off-diagonal modulus of G^power from
        # two diagonal entries of G^(2*power) and the ww cofactor.
        def diagonal(p, top, middle):
            return 5**p+(10**p-5**p)*top+(6**p-5**p)*middle
        x, v = (diagonal(power, s/2, b) for b in (bu, bv))
        ww = diagonal(power, C, Z)
        cofactor = 60**power+(30**power-60**power)*C+(50**power-60**power)*Z
        c2 = x*v-cofactor
        h2 = diagonal(2*power, s/2, bu)-x*x-c2
        if power == 1:
            actual = x, v, ww, c2, h2
            target = ((11+k)/2+d, (11+k)/2-d, 10-k, (1-k)**2/4+4*Z-d*d,
                      k*(5-4*y-k-2*d)/2)
            hsq, gu, gv, gw = h2, x, v, ww
        else:
            actual = x, v, ww, c2, h2
            target = ((61+k*L)/2+11*d, (61+k*L)/2-11*d, 100-k*L,
                      (11-k*L)**2/4+704*Z-121*d*d,
                      k*(1125-404*y-L*(L*k+22*d))/2)
            jsq = h2
        if actual != target:
            raise ArithmeticError((power, k, y, d, actual, target))

    # A=adj(G) has eigenvalues 60,50,30. Use adj(A)=300 G.
    au, av, aw = 60-15*s-10*bu, 60-15*s-10*bv, 60-30*C-10*Z
    if (au, av, aw) != (55-k*B-10*d, 55-k*B+10*d, 30+2*k*B):
        raise ArithmeticError('cofactor diagonal')
    if gu*gw-hsq != av or au*av-300*gw != (5-k*B)**2+200*Z-100*d*d:
        raise ArithmeticError('uv cofactor or elimination denominator')
    if av*aw-300*gu != 10*k*(9-16*y-k*B*B/5+2*B*d):
        raise ArithmeticError('vw cofactor')

    # j-11h=20 a_u conjugate(a_w), before or after rephasing.
    dot = (jsq+121*hsq-200*s*C)/22
    if hsq*jsq-dot*dot != 100*(C*Z*(s-Z)-s*s*d*d):
        raise ArithmeticError('imaginary part of the coupling product')


def main():
    nodes = tuple(F(i, 8) for i in range(5))
    for k, y, z in product(nodes, repeat=3):
        check(k, y/2, 2*z-F(1,2))
    # For s <= 23/200, k=s(5-theta) <= 5s. For larger s the
    # projected cover reaches s=1/4 and the earlier proof continues.
    if not (0 < F(2,25) < 5*F(23,200) <= F(3,5) and 1-F(1,4) == F(3,4)):
        raise ArithmeticError('gap between bands')
    print('PASS marginal and cofactor identities by rational interpolation, band junctions')


if __name__ == '__main__':
    main()
