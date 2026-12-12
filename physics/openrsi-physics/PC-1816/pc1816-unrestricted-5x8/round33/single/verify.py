"""Exact fifth basis passing all words of one companion-plane family."""
from fractions import Fraction as F

# For k=1,2,3 return the uu, uv, uw, ww entries of G^k.
# The uw entry is its coefficient of sqrt(38), by symmetry also for vw.
def power(k):
    a, b = 10**k - 5**k, 6**k - 5**k
    return (5**k + F(a,40) + F(b,2), F(a,40) - F(b,2),
            F(a,40), 5**k + F(19*a,20))


def positive(a, d, off_squared):
    if not (a >= 0 and d >= 0 and a*d >= off_squared >= 0):
        raise ValueError(f'nonpositive compression {a}, {d}, {off_squared}')


def main():
    x, c, h, w = power(1)
    X, C, H, W = power(2)
    m, _, k, n = power(3)
    t = H/X  # coefficient of sqrt(38)
    B = W - 38*t*H
    s2 = (n - 76*t*k + 38*t*t*m)/B
    if min(X, B, s2, 21-s2) <= 0:
        raise ValueError('invalid basis')

    # f=e2. The residual plane block D is (48/5) ww*.
    d = F(48,5)
    positive(0, d - B/s2, 0)
    positive(x, w-d, 38*h*h)

    # f=f+ or f-. The sign of the imaginary entry of D is immaterial.
    a = X/(21-s2)
    r = F(4,7)
    for y, z, imag in ((F(4), F(6), 4*r), (F(31,10), F(19,2), 0)):
        slope = r if imag else 1/r
        if z < y*slope*slope:
            raise ValueError('negative weight for the w direction')
        positive(y-a, z-38*a*t*t, imag*imag + 38*(a*t)**2)
        positive(x-y, w-z, imag*imag + 38*h*h)
    print('PASS 12 words with repeated u, both companions and the fifth basis')

    # For f=e2, the complementary plane has a universal obstruction.
    # H_{vw}=H_{wv}=-1, with all other entries zero.
    fu2 = 38*(h-t*x)**2/B
    if 4*38*h*(H-t*C) <= 300*fu2:
        raise ValueError('complementary-plane test failed')
    print('PASS complementary-plane obstruction at the same e2 outcome')

    # The word containing both anchors fails at either f+ or f-.
    # p=(Gf)_u, q=(Gf)_v. Square only after checking the sign.
    fw2 = (1 - (w - 38*t*h)**2/B)/2
    re_pq = C/2
    p2 = X/2
    q2 = (X - 38*(H-t*C)**2/B)/2
    rhs = 300*fw2 + 2*abs(c)*re_pq
    if not (c < 0 and fw2 >= 0 and min(p2,q2) >= 0
            and (rhs < 0 or 4*c*c*p2*q2 > rhs*rhs)):
        raise ValueError('anchor word not certified')
    print('PASS anchor word obstruction at both remaining fifth rays')


if __name__ == '__main__':
    main()
