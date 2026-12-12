"""Same-outcome axial supports from all equatorial ordinary tests.

The cap tuple contains (alpha_u, radius_u, alpha_v, radius_v) in
hundredths. g0 is the lower bound on |G_vw| after choosing the
projection side. det_min is the certified positive lower determinant bound.
The upper bound 300 is used in each necessary inequality.
"""
from fractions import Fraction as F


def require(condition, why):
    if not condition:
        raise ArithmeticError(why)


def supports(caps, *, x, X, y, Y, w, W, c, h, g, d0, d1, m, n0, n1, det_min, g0=0):
    """Return (slope, hundredths) pairs for the axial inequalities."""
    require(len(caps)==4 and all(isinstance(j, int) and 0 <= j <= 100 for j in caps)
            and 0 < caps[0] < 100 and 0 < caps[2] < 100, 'bad caps')
    bounds = (x, X, y, Y, w, W, c, h, g, d0, d1, m, n0, n1, g0, det_min)
    require(all(type(j) in (int, F) for j in bounds), 'expected rational enclosures')
    x, X, y, Y, w, W, c, h, g, d0, d1, m, n0, n1, g0, det_min = map(F, bounds)
    require(0 < det_min <= 300 and 0 < x <= X and 0 < y <= Y and 0 < w <= W and 0 < d0 <= d1
            and 0 <= n0 <= n1 and 0 <= g0 <= g and min(c, h, m) >= 0, 'invalid enclosure')
    a, z, b, t = [F(j, 100) for j in caps]
    A, B = a*(1+t*t/b), b*(1+z*z/a)
    cap = 1+z*z/a+t*t/b
    err = 2*(h*z+g*t+c*z*t)
    low, high = w-X*A-Y*B-err, W-x*a-y*b+err
    require(low > 0 and high >= low, "nonpositive trace bound")
    rho = x*g0-c*h
    rho /= d1 if rho >= 0 else d0

    def lower(P, L, R, theta, lam):
        u = (W*P+m*L+h*R)/d0
        v = (h*P+n1*L+X*R)/d0
        q0 = (m*P+300*L)/d0
        q = q0+n1*R/d0
        if theta < 0:
            loss = B*q*q+2*t*(z*P+R)*q
        elif theta == 0:
            q2 = q0*q0+150*X*u*u/d0+2*c*h*q*R/d0-(n0*R/d1)**2
            loss = B*q2+2*t*(z*P+R)*q
        else:
            # Complete the square in |q| + rho*R before Young's inequality.
            q2 = q0*q0+300*X*u*u/d0-(n0*R/d1)**2
            T = z*t*P+(t-B*rho)*R
            loss = (B+theta)*q2+theta*rho*rho*R*R+T*T/theta-2*rho*R*T
        w2 = (x*R/d1)**2-2*X*R*(h*P+n1*L)/d0**2
        adj = b*u*u+a*L*L+2*v*(b*z*u+a*t*L)-a*b*w2
        return R*R-A*P*P-2*z*P*R-loss-lam*adj

    def endpoint(lam):
        best = {}
        den = 2**24
        unit = 20*den
        for num in (-100, 0, 25, 35, 45, 60, 80, 100):
            theta = F(num, 100)
            p, l, r, pl, pr, lr = (lower(*j, theta, lam) for j in
                                   [(1,0,0), (0,1,0), (0,0,1), (1,1,0), (1,0,1), (0,1,1)])
            entries = (p, l, r, (pl-p-l)/2, (pr-p-r)/2, (lr-l-r)/2)
            # Every monomial is nonnegative on P,L,R >= 0.
            p, l, r, pl, pr, lr = [e*den//1 for e in entries]
            for j in range(1, 121):
                bb, cc = 300*unit+j*l, j*r
                if bb <= 0 or cc <= 0:
                    continue
                e, f, g2 = j*pl, j*pr, j*lr
                for slope in (1,2,3,4,5,6,7,8,10,12,15,20,25,30,40,50,70,100,200,500,2000):
                    aa = slope*unit+j*p
                    minor = aa*bb-e*e
                    if aa <= 0 or minor <= 0:
                        continue
                    det = cc*minor+2*e*f*g2-aa*g2*g2-bb*f*f
                    ct = (100*det-1)//(unit*minor)
                    if ct > best.get(slope, 0):
                        require(100*det > ct*unit*minor, "indefinite support")
                        best[slope] = ct
        return best

    # For every fifth outcome, one of the two exact endpoint forms
    # must be nonpositive. Prove each returned support at both ends.
    left, right = endpoint(det_min/high), endpoint(300*cap/low)
    rows = [(k, min(left[k], right[k])) for k in sorted(left.keys() & right.keys())]

    require(rows, "no quadratic support")
    return rows
