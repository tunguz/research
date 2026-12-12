"""Exact population-triangle proof of the smallest marginal eigenvalue bound."""
from collections import Counter
from fractions import Fraction as Q
from math import isqrt


TARGET = Q(1, 20)
DETERMINANT_CAP = TARGET*(1-TARGET)**2/4
RADIUS = Q(7, 8)


def sqrt_upper(q):
    scale = 10**8
    n = isqrt(q.numerator * scale * scale // q.denominator)
    return Q(n+1, scale)


def planar(anchor, common, h, j):
    # h bounds the in-plane coupling, j the one from the common
    # perpendicular to the omitted anchor.
    al, au = anchor
    _, cu = common
    q = 1/(4*RADIUS**2)
    small_trace = al-q*cu
    small_squared_trace = al**2-q*(cu**2+j*j)
    if (min(small_trace, small_squared_trace) <= 0
            or small_trace*small_squared_trace <= DETERMINANT_CAP*q):
        return False
    z = min(h, RADIUS*(au+cu))
    large_trace = al-2*h*RADIUS
    large_squared_trace = al**2+z*z-2*RADIUS*z*(au+cu)-RADIUS**2*j*j
    return (min(large_trace, large_squared_trace) > 0
            and large_trace*large_squared_trace > DETERMINANT_CAP*RADIUS**2)


def test(a, b):
    al, au = a
    bl, bu = b
    # The triangle is a>=b>=0 and a+b<=1. Include edges by continuity.
    if bl > au or al+bl > 1:
        return 'outside'
    cl, cu = max(0, 1-au-bu), 1-al-bl
    P = au+bu
    if 2*P <= cl and cl > P:
        return 'common perpendicular low sum'
    if cl > P and (cl-P)*(cl**2-P**2) > max(0, 2*P-cl)*au*bu:
        return 'common perpendicular'
    prod = au*bu*cu
    for lo in (al, bl):
        if lo > cu and (lo+cl)*(lo-cu)**2 > prod:
            return 'traceless'
    hi = [au, bu, cu]
    cross = [sqrt_upper(prod/(4-3*g)) for g in hi]
    for _ in range(3):
        adjusted = []
        for i in range(3):
            linear = 1-hi[i]
            product = cross[(i+1) % 3]*cross[(i+2) % 3]
            if linear > 0:
                root = (product+sqrt_upper(product**2+linear*DETERMINANT_CAP))/(2*linear)
                adjusted.append(min(cross[i], root))
            else:
                adjusted.append(cross[i])
        cross = adjusted
    # Shifted diagonal comparison matrix. A positive determinant with all
    # three shifted diagonal entries positive need not suffice on its own.
    # Check a leading principal minor as well (Sylvester).
    A, B, C = al-TARGET, bl-TARGET, cl-TARGET
    u, v, w = cross
    if (min(A, B, C) > 0 and A*B > w*w
            and A*B*C > A*u*u+B*v*v+C*w*w+2*u*v*w):
        return 'positive comparison matrix'
    if planar(a, (cl, cu), v, u) or planar(b, (cl, cu), u, v):
        return 'companion slopes'
    return None


def cover():
    if 2*RADIUS**2 < 1:
        raise ArithmeticError('radius outside two-slope lemma')
    counts = Counter()
    fine = 0
    stack = [(Q(0), Q(0), Q(1))]
    while stack:
        a, b, side = stack.pop()
        key = test((a, a+side), (b, b+side))
        if key:
            counts[key] += 1
            fine = max(fine, side.denominator)
        else:
            if side < Q(1, 65536):
                raise ArithmeticError(('unresolved cell', a, b, side))
            half = side/2
            stack.extend((a+i*half, b+j*half, half) for i in (0, 1) for j in (0, 1))
    print('PASS smallest eigenvalue > '+str(TARGET)+' throughout the population triangle;',
          sum(counts.values()), 'closed leaves; finest side 1/'+str(fine))
    print(dict(sorted(counts.items())))


if __name__ == '__main__':
    cover()
