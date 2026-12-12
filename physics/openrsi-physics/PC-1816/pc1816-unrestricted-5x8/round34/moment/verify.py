"""Same-outcome exclusion for 2/25 <= k <= 3/5, every middle eigenray.

All interval bounds and all quadratic supports use rational arithmetic.
A C++17 helper checks the sphere covers, using integers for acceptance.
"""
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction as F
from math import isqrt, gcd
import os
from pathlib import Path
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
SCALE = 10**6

# Consecutive rows in k, columns in d. Each tuple gives
# (alpha_u, radius_u, alpha_v, radius_v), in hundredths.
K_EDGES = [8, 11, 15, 20, 25, 30, 35, 40, 45, 50, 55, 60]
CAPS = [
    [(49, 15, 52, 15), (46, 14, 55, 23), (43, 14, 55, 23), (43, 12, 58, 22), (40, 12, 60, 24)],
    [(49, 17, 49, 19), (46, 16, 52, 21), (46, 14, 55, 23), (43, 14, 55, 23), (43, 12, 58, 22)],
    [(49, 19, 49, 21), (43, 20, 52, 22), (43, 17, 55, 23), (43, 15, 55, 23), (43, 13, 58, 22)],
    [(49, 19, 49, 22), (43, 20, 52, 22), (43, 18, 52, 25), (43, 16, 52, 25), (43, 14, 55, 25)],
    [(49, 21, 49, 24), (43, 22, 49, 26), (43, 20, 49, 26), (43, 17, 52, 25), (43, 15, 52, 27)],
    [(46, 23, 49, 24), (40, 24, 49, 26), (43, 20, 49, 26), (43, 18, 52, 25), (43, 16, 52, 26)],
    [(40, 27, 45, 28), (40, 25, 45, 28), (43, 21, 49, 26), (43, 19, 49, 26), (43, 17, 49, 28)],
    [(40, 28, 45, 28), (40, 26, 45, 28), (43, 22, 45, 28), (40, 21, 49, 26), (40, 19, 49, 27)],
    [(40, 28, 45, 28), (40, 26, 45, 28), (43, 21, 49, 27)],
    [(40, 29, 45, 28), (40, 27, 45, 28), (43, 22, 49, 26)],
    [(40, 29, 45, 28), (40, 27, 45, 28), (43, 22, 49, 26)],
]


def require(condition, why):
    if not condition:
        raise ArithmeticError(why)


def root(q, upper=False):
    n = isqrt((q.numerator*SCALE*SCALE)//q.denominator)
    return F(n+int(upper), SCALE)


def plane(k, K, d, D, i):
    """Endpoints for the (i,w) restrictions of G and G^2."""
    lo, hi = (d, D) if i == 0 else (-D, -d)

    def squares(a, o, z):
        l = 15+4*o
        return (a*(5-4*o-a-2*z)/2,
                a*(1125-404*o-l*(l*a+22*z))/2)

    h2, j2 = squares(k, F(1, 4), hi)
    H2, J2 = squares(K, 0, lo)
    factor = (1-k/5)/4-d*d
    # s^2/h_i^2 increases in k, o and the signed imbalance z.
    E = root(100*(K/4)**2*factor/squares(K, F(1, 4), hi)[0], True)
    x = (11+k)/2+lo
    u, U = (61+15*k)/2+11*lo, (61+16*K)/2+11*hi
    bounds = (x, 10-k, u, 100-16*K, U, 100-15*k,
              root(h2), root(H2, True), E, root(j2-E*E), root(J2, True))
    require(all((v*SCALE).denominator == 1 for v in bounds), "unscaled endpoint")
    return tuple(int(v*SCALE) for v in bounds)


def supports(k, K, d, D, caps):
    a, z, b, t = [F(j, 100) for j in caps]
    x, X = (11+k)/2+d, (11+K)/2+D
    y, Y = (11+k)/2-D, (11+K)/2-d
    w, W = 10-K, 10-k
    c = root((1-k)**2/4+K-d*d, True)
    h = root(K*(5-K-2*d)/2, True)
    g = root(K*(5-K+2*D)/2, True)
    # d0,d1 enclose the vv cofactor. m bounds the uv entry in modulus.
    # n0,n1 enclose the modulus of the vw entry.
    d0, d1 = 55-3*K+10*d, 55-5*k/2+10*D
    m = root((5-5*k/2)**2+50*K-100*d*d, True)
    n0 = root(10*k*(5-5*k/4+5*d))
    n1 = root(10*K*(9-9*K/5+6*D), True)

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


def boxes():
    require(len(CAPS)+1 == len(K_EDGES) and K_EDGES[0] == 8 and K_EDGES[-1] == 60,
            "incomplete k cover")
    for lo, hi, caps in zip(K_EDGES, K_EDGES[1:], CAPS):
        edges = [0, 10, 20, 30, 40, 50] if lo < 45 else [0, 10, 25, 50]
        require(len(caps)+1 == len(edges), "incomplete imbalance cover")
        for d, D, cap in zip(edges, edges[1:], caps):
            require(0 < lo < hi and d < D, "reversed endpoints")
            yield (lo, hi, d, D), cap


def check(exe, box):
    label, caps = box
    k, K, d, D = [F(i, 100) for i in label]
    first, second = (plane(k, K, d, D, i) for i in range(2))
    rows = supports(k, K, d, D, caps)

    def run(bound, extra):
        data = ' '.join(map(str, (*bound, 0, 0, 0, 0, *extra)))
        result = subprocess.run([str(exe)], input=data, text=True, stdout=subprocess.PIPE)
        require(result.returncode == 0, (label, "sphere cover failed", data))
        return tuple(map(int, result.stdout.split()))

    u = run(first, caps[:2])
    v = run(second, caps[2:])
    q = run(first, [0, 0] + [e for row in rows for e in row])
    print("PASS", label, "local", u[0], v[0], "supports", len(rows),
          "final", q[0], "pointwise", q[1], flush=True)
    return u[0]+v[0], len(rows), q[0], q[1]


def main():
    with tempfile.TemporaryDirectory() as tmp:
        exe = Path(tmp)/"cover"
        subprocess.run([os.environ.get("CXX", "c++"), "-std=c++17", "-O3",
                        str(HERE.parent/"cover.cpp"), "-o", str(exe)], check=True)
        workers = max(1, int(os.environ.get("JOBS", min(10, os.cpu_count() or 1))))
        with ThreadPoolExecutor(workers) as pool:
            counts = list(pool.map(lambda box: check(exe, box), boxes()))
    a, b, c, d = map(sum, zip(*counts))
    print(f"PASS {len(counts)} boxes, {a} local leaves, {b} supports, "
          f"{c} final leaves ({d} pointwise), 2/25 <= k <= 3/5")


if __name__ == "__main__":
    main()
