"""Exact same-outcome supports for the two unequal companion planes.

The cap tuple contains (alpha_u, radius_u, alpha_v, radius_v) in
hundredths. All other arguments are outward rational enclosures.
The elimination and positive-minor tests are from Round 34.
"""
from fractions import Fraction as F
from math import gcd


def require(condition, why):
    if not condition:
        raise ArithmeticError(why)


def supports(caps, *, x, X, y, Y, w, W, c, h, g, d0, d1, m, n0, n1):
    """Return (slope, hundredths) pairs for the axial inequalities."""
    require(len(caps)==4 and all(isinstance(j, int) and 0 <= j <= 100 for j in caps)
            and 0 < caps[0] < 100 and 0 < caps[2] < 100, 'bad caps')
    require(0 < x <= X and 0 < y <= Y and 0 < w <= W and 0 < d0 <= d1
            and 0 <= n0 <= n1 and min(c, h, g, m) >= 0, 'invalid enclosure')
    a, z, b, t = [F(j, 100) for j in caps]
    A, B = a*(1+t*t/b), b*(1+z*z/a)
    cap = 1+z*z/a+t*t/b
    err = 2*(h*z+g*t+c*z*t)
    low, high = w-X*A-Y*B-err, W-x*a-y*b+err
    require(min(d0, low) > 0 and high >= low, "nonpositive trace bound")

    def lower(P, L, R, theta):
        u = (W*P+m*L+h*R)/d0
        v = (h*P+n1*L+X*R)/d0
        q0 = (m*P+300*L)/d0
        q = q0+n1*R/d0
        q2 = q0**2+150*X*u*u/d0+2*c*h*q*R/d0-(n0*R/d1)**2
        if theta < 0:
            q2 = q*q
        cross = 2*t*q*R if theta <= 0 else theta*q2+t*t*R*R/theta
        loss = A*P*P+B*q2+2*z*t*P*q+2*z*P*R+cross
        adj = 300*cap/low*(b*u*u+a*L*L+2*v*(b*z*u+a*t*L))
        w2 = (x*R/d1)**2-2*X*R*(h*P+n1*L)/d0**2
        return R*R-loss-adj+300*a*b/high*w2

    best = {}
    for num in (-100, 0, 25, 35, 45, 55, 70, 100):
        theta = F(num, 100)
        p, l, r = (lower(*j, theta) for j in [(1,0,0), (0,1,0), (0,0,1)])
        entries = [p, l, r, (lower(1,1,0,theta)-p-l)/2,
                   (lower(1,0,1,theta)-p-r)/2, (lower(0,1,1,theta)-l-r)/2]
        den = 1
        for e in entries:
            den *= e.denominator//gcd(den, e.denominator)
        p, l, r, pl, pr, lr = [int(e*den) for e in entries]
        # Matrix scaled by 20*den, lambda=j/20. Subtract the largest
        # multiple of 1/100 from the last pivot preserving strict positivity.
        unit = 20*den
        for j in range(1, 121):
            bb, cc = 300*unit+j*l, j*r
            if bb <= 0 or cc <= 0:
                continue
            e, f, g0 = j*pl, j*pr, j*lr
            for slope in (1,2,3,4,5,6,7,8,10,12,15,20,25,30,40,50,70,100,200,500,2000):
                aa = slope*unit+j*p
                minor = aa*bb-e*e
                if aa <= 0 or minor <= 0:
                    continue
                det = cc*minor+2*e*f*g0-aa*g0*g0-bb*f*f
                ct = (100*det-1)//(unit*minor)
                if ct > best.get(slope, 0):
                    require(100*det > ct*unit*minor, "indefinite support")
                    best[slope] = ct
    require(best, "no quadratic support")
    return sorted(best.items())
