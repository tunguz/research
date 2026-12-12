"""Trace-one ceiling 5/9 for perpendicular type 3. Exact rational box proof."""
from collections import Counter
from fractions import Fraction as F
from math import isqrt

LIMIT = F(5, 9)
RHO = F(71, 100)
BETA = 1/(4*RHO**2)
SCALE = 10**8


def root(q, upper=False):
    return F(isqrt(q.numerator*SCALE**2//q.denominator) + int(upper), SCALE)


def test(w, t, size):
    """Box of the ww population and half the anchor eigenvalue gap."""
    W = w+size
    p, P = 1-W, 1-w
    T = min(t+size, P/2)
    if t > T:
        return 'outside'
    # A and Z bound the determinant and larger eigenvalue of the anchor block above.
    A = P*P/4-t*t
    Z, V = P/2+T, P/2-t
    if P+min(P/16, root(A, True)/8) <= LIMIT:
        return 'joint ellipsoid'
    if p <= 0 or W >= LIMIT:
        return None
    if (LIMIT-W)*(LIMIT-Z)*(2-V) > W*A:
        return 'coupling sum'

    # Lower bound a on the larger anchor population. D,Q,H bound
    # the determinant of G, total squared coupling, and |G_uw| above.
    ab = min(P*P/4, A*(4-3*w)/(4*p))
    a = p/2+root(max(F(0), p*p/4-ab))
    D = W*A
    Q = D/(2-Z)
    H = root(D/(2*(1+w)), True)

    # Two alternatives from the companion slope lemma.
    x = a-BETA*W
    y = a*a-BETA*(W*W+Q)
    if min(x,y) <= 0 or x*y <= D*BETA:
        return None
    x = a-2*RHO*H
    y = a*a-2*RHO*(a+W)*H-RHO**2*Q
    if min(x,y) > 0 and x*y > D*RHO**2:
        return 'two slopes'
    return None


def main():
    if RHO**2 < F(1,2):
        raise ArithmeticError('invalid slope radius')
    counts = Counter()
    stack = [(F(0), F(0), F(1))]
    finest = 1
    while stack:
        w, t, size = stack.pop()
        reason = test(w, t, size)
        if reason:
            counts[reason] += 1
            finest = max(finest, size.denominator)
        else:
            if size <= F(1, 65536):
                raise ArithmeticError(('uncovered', w, t, size))
            r = size/2
            stack.extend((w+i*r, t+j*r, r) for i in (0,1) for j in (0,1))
    print(f'PASS largest eigenvalue < {LIMIT}, {sum(counts.values())} closed leaves, finest 1/{finest}')
    print(dict(sorted(counts.items())))


if __name__ == '__main__':
    main()
