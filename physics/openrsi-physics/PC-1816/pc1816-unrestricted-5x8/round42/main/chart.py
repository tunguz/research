"""Directed bounds on the determinant-300 spectral region of Round 42."""
from fractions import Fraction as F
from math import isqrt

from round37.strong.supports import require


Q = 10**6
GAP = F(11,10)
DOMAIN = ((1115, 1115, 680), (1661, 1661, 858))
TILT = (F(0), F(1,4), F(3,5))


def root(a, up=False):
    return F(isqrt(a.numerator*Q*Q//a.denominator) + int(up), Q)


def chart(index, lo, hi):
    B0, B1 = F(lo,1000), F(hi,1000)
    require(9420 <= lo < hi <= 10050, "height")
    E0, E1 = F(0), GAP
    require(index in (0,1), "tilt band")
    TMIN, TMAX = TILT[index:index+2]
    L0, L1 = (root(1200/B1+E1**2)-E1)/2, (root(1200/B0+E0**2,True)-E0)/2
    M0, M1 = (root(1200/B1+E0**2)+E0)/2, (root(1200/B0+E1**2,True)+E1)/2
    T1 = B1-L0
    R0, R1 = B0-M1, B1-M0
    A0 = root(1200/B1+E0**2)
    A1 = root(1200/B0+E1**2, True)
    J0, J1 = 300/B1+E0**2/2, 300/B0+E1**2/2
    C0 = B0 + root(1200/B0+E0**2)/2
    C1 = B1 + root(1200/B1+E1**2, True)/2
    require(0 < L0 and (2*L0+E1)**2 <= 1200/B1+E1**2, "L minimum")
    require(2*M1 > E1 and (2*M1-E1)**2 >= 1200/B0+E1**2, "M maximum")
    require(L1 > 0 and (2*L1+E0)**2 >= 1200/B0+E0**2 and 2*M0 > E0
            and (2*M0-E0)**2 <= 1200/B1+E0**2, "lower gap")
    require(0 < A0 and A0**2 <= 1200/B1+E0**2 and B0**2*A0 > 300, "A and C")
    require(0 < 2*TMAX < R0 < T1, "variance and interlacing")
    require(F(min(DOMAIN[index][:2]),1000)**2 >= TMAX*(T1-TMAX), "coupling domain")
    require(2*F(DOMAIN[index][2],1000) >= E1+TMAX, "diagonal domain")

    def bounds(cell, side=0):
        """Box in actual couplings and actual diagonal imbalance, in thousandths."""
        h, H, g, G, d, D = [F(n, 1000) for n in cell]
        require(0 <= h <= H and 0 <= g <= G and 0 <= d <= D, "unordered box")
        # k and K enclose t = largest eigenvalue minus G_ww.
        v, V = h*h+g*g, H*H+G*G
        if v > TMAX*(T1-TMAX) or V < TMIN*(R0-TMIN):
            return None
        k = max(TMIN, T1/2-root(T1*T1/4-v, True))
        K = min(TMAX, R0/2-root(max(F(0), R0*R0/4-V)))
        if K < k:
            return None
        V = min(V, K*(T1-K))
        h2, g2 = max(h*h, k*(R0-k)-G*G), max(g*g, k*(R0-k)-H*H)
        H2, G2 = min(H*H, V-g2), min(G*G, V-h2)
        if h2 > H2 or g2 > G2:
            return None
        # Interlacing in each companion plane bounds both signs of the imbalance.
        D = min(D, (E1+K)/2-g2/(T1-k), (E1-k)/2+H2/(R0-K))
        if K > 0:
            D = min(D, (T1+R1-k)/2-h2/K)
        d = max(d, h2/(T1-k)-(E1+K)/2, -(E1-k)/2-G2/(R0-K))
        if D < d:
            return None
        c = root(((E1+K)/2)**2 - d*d, True)
        if side:
            h2, H2, g2, G2 = g2, G2, h2, H2
            d, D = -D, -d
        h, H, g, G = root(h2), root(H2, True), root(g2), root(G2, True)
        w, W = B0-K, B1-k
        x, X = max(L0+h2/(T1-k), (A0+k)/2+d), min(M1+H2/(R0-K), (A1+K)/2+D)
        y, Y = max(L0+g2/(T1-k), (A0+k)/2-D), min(M1+G2/(R0-K), (A1+K)/2-d)
        if X < x or Y < y:
            return None
        # Disk centered at (largest eigenvalue + half the sum of the other two)
        # times the first coupling.
        a = R0/(R0-K)
        r1 = E1*root(V+(a-1)*G2, True)/2
        r2 = E1*root(V+(a-1)*H2, True)/2
        lo = max(w*w+max(v,k*(R0-k)), B0**2-(B0+M1)*K)
        hi = min(W*W+V, B1**2-(B1+L0)*k)

        def plane(x, X, d, D, h, H, G, h2, H2, g2, G2, r):
            kd = (A1+K if d < 0 else A0+k)*d
            KD = (A0+k if D < 0 else A1+K)*D
            U = max(x*x+h2, J0+L0*k+k*k/2+kd+h2, J0+B0*k-k*k/2+kd-G2)
            A = min(X*X+H2+c*c, J1+M1*K+K*K/2+KD+H2, J1+B1*K-K*K/2+KD-g2)
            jl = max(C0*h-r, (C0-K/2+d)*h-c*G)
            ju = min(C1*H+r, (C1-k/2+D)*H+c*G)
            err = min(E1*root(a, True)/2, c)*G
            return x, W, U, lo, A, hi, h, H, err, jl, ju

        u = plane(x, X, d, D, h, H, G, h2, H2, g2, G2, r1)
        v = plane(y, Y, -D, -d, g, G, H, g2, G2, h2, H2, r2)
        # Cofactor entries for the elimination of the opposite coordinate.
        S = K/R0
        d0 = max(300*((1-S)/M1+S/B1), x*w-H2)
        d1 = min(300/L0, X*W-h2)
        m = min(c*W+H*G, (B1*E1+L1*R1*S)/2)
        n0 = max(0, x*g-c*H, A0*g/2-r2)
        n1 = min(X*G+c*H, A1*G/2+r2)
        params = dict(x=x, X=X, y=y, Y=Y, w=w, W=W, c=c, h=H, g=G,
                      d0=d0, d1=d1, m=m, n0=n0, n1=n1)
        C = min((A1+K)*c+H*G, (A1*E1+S*(B1**2-M0**2))/2)
        joint = dict(diag=(X,Y,w), offdiag=(h,H,0,G,c), diag2=(u[4],v[4],u[3]),
                     offdiag2=(*u[9:11],u[8],C1*G+r2,C))
        return u, v, params, joint
    return bounds
