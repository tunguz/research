"""Certify spectral bands around the double-largest branch at all eigenvectors."""
from fractions import Fraction as Q
from itertools import product
from math import isqrt


def check(condition, message):
    if not condition:
        raise ValueError(message)


def root_upper(q):
    scale = 10**6
    t = isqrt(q.numerator*scale**2 // q.denominator)
    return Q(t+1, scale)


def witness(dl, dh, wl, wh, tl, th, e):
    # For a traceless planar form use the more heavily occupied anchor of s.
    big = (1-th/2)*(1-wh)
    # L(w,p)^2 is increasing separately in w,p on the whole nonnegative quadrant.
    l2 = (wl+big)**2 if wl >= big else 4*big*wl
    # The word selecting both anchors twice admits a traceless uv coupling.
    anchor_l2 = tl*(2-tl)*(1-wh)**2
    l2 = max(l2, anchor_l2)
    l = Q(isqrt(l2.numerator*10**12 // l2.denominator), 10**6)
    m = dl*l
    M = dl*(2-dl)*l

    def product_pass(m, M, D, N):
        # N bounds the largest eigenvalue. Subtract errors in -T and -S.
        m -= e*N
        M -= e*(2+e)*N
        return m > 0 and M > 0 and m*M > (1-dl)*(1+e)*D

    if product_pass(m,M,1,1):
        return True
    p = th*(1-wl)/2
    h = root_upper(p*wh)

    def passed(m,t,D,N):
        return product_pass(m,(2-dh)*m+(1-dl)*t,D,N)

    def accepted(z):
        b = 1/(4*z*z)
        m = 1-b-max(dl*(p-b*wl), dh*(p-b*wl))
        return passed(m,b-1,b,b) and passed(1-dh*(p+2*z*h),-1,z*z,z)

    # Bisection proposes a grid point. Only the two exact tests accept it.
    low, high = 708, 1500
    while low < high:
        mid = (low+high)//2
        z = Q(mid,1000)
        if passed(1-dh*(p+2*z*h),-1,z*z,z):
            low = mid+1
        else:
            high = mid
    return any(accepted(Q(i,1000)) for i in (708,low-1,low)
               if i >= 708)


def cover(lo, hi, e):
    stack = [((lo,hi),(Q(0),Q(1)),(Q(0),Q(1)),0)]
    leaves = 0
    while stack:
        d, w, t, depth = stack.pop()
        if witness(*d,*w,*t,e):
            leaves += 1
        else:
            check(depth < 48, f'uncovered cell {(d,w,t)}')
            widths = ((d[1]-d[0])/(hi-lo), w[1]-w[0], t[1]-t[0])
            axis = widths.index(max(widths))
            cell = [d,w,t]
            left,right = cell[axis]
            mid = (left+right)/2
            for child in ((left,mid),(mid,right)):
                cell[axis] = child
                stack.append((*cell,depth+1))
    return leaves


def verify_scalar_formula():
    # Interpolation grid covers degrees (3,2,2,1,1) in (d,t,h,k,tr(H^2)).
    for d,t,h,k,tr_h2 in product(range(4),range(3),range(3),range(2),range(2)):
        T = t-d*h
        sigma_twice = t*t-tr_h2
        trace = tr_h2-(3*d-d*d)*k+d*d*(2-d)*h*h
        expanded = 2*trace+(3-d)*(sigma_twice+2*d*(k-t*h))
        reduced = 2*(2-d)*T*T-2*(1-d)*t*T+(1-d)*sigma_twice
        check(expanded == reduced, 'double eigenvalue trace identity')
    m = Q(17,28)
    check(14**2*5 > 31**2 and Q(3,2)*m*m-m/2-Q(1,4) == -Q(1,1568)
          and Q(3,8)*Q(25,36) < Q(1,2), 'interior scalar example')


def main():
    verify_scalar_formula()
    rows = ((0,Q(1,8),Q(1,50)), (0,Q(1,6),Q(1,100)), (0,Q(1,5),Q(1,250)),
            (Q(5,7),1,Q(1,500)), (Q(3,4),1,Q(1,30)), (Q(4,5),1,Q(1,20)),
            (Q(7,8),1,Q(1,10)))
    for lo,hi,e in rows:
        n = cover(Q(lo),Q(hi),e)
        print(f'{lo} <= d <= {hi}, 0 <= e <= {e}: {n} certified closed cells.')


if __name__ == '__main__':
    main()
