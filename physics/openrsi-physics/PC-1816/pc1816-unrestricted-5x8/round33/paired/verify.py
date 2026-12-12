"""Exact same-outcome proof on 189/200 <= C <= 191/200.

Use Python 3 and a C++17 compiler with signed 128-bit integers.
"""
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations_with_replacement, product
from math import cos, sin, isqrt, pi
import os
from pathlib import Path
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
S, T = F(9, 200), F(11, 200)                 # s = 1-C
ALPHA, Z = F(2, 5), F(13, 50)              # local diagonal and radius
SCALE = 10**6


def require(ok, msg):
    if not ok:
        raise ArithmeticError(msg)


def lower_sqrt(q):
    return F(isqrt((q.numerator*SCALE**2)//q.denominator), SCALE)


def h2(s):
    return F(25, 2)*s*(1-s)


# All bounds are evaluated in units where the marginal has trace 21.
XL, XH = (F(11, 2)+F(5, 2)*s for s in (S, T))
WL, WH = 10-5*T, 10-5*S
UL, UH = (F(61, 2)+F(75, 2)*s for s in (S, T))
LL, LH = 100-75*T, 100-75*S
HL, HH = lower_sqrt(h2(S)), lower_sqrt(h2(T))+F(1, SCALE)
require(0 < S < F(1,20) < T < F(1,5), 'bad s interval')
require(0 < HL and HL**2 <= h2(S) < h2(T) <= HH**2, 'bad h enclosure')


def ordinary(x, y, z, t):
    delta = x*x+y*y+z*z-t*t
    if not 0 <= t <= z or delta <= 0:
        return False
    h = HL if x < 0 else HH
    u = (z+t)*XL-(z-t)*WH-2*x*h
    v = (z+t)*UL-(z-t)*LH-30*x*h
    return u > 0 and v > 0 and u*v > 300*delta


def forms():
    # Propose near-boundary directions at z=t. Only exact tests admit them.
    k = 9
    for j in range(32*k):
        c, s = cos(j*pi/(16*k)), sin(j*pi/(16*k))
        lo, hi = 0, 10**6
        def direction(r):
            return int(c*r), int(s*r), 100000, 100000
        while hi-lo > 1:
            mid = (hi+lo)//2
            if ordinary(*direction(mid)):
                lo = mid
            else:
                hi = mid
        if ordinary(*direction(lo)):
            yield direction(lo)
    for a, b, c in product(range(-k,k+1), range(-k,k+1), range(k+1)):
        if max(abs(a), abs(b), c) != k:
            continue
        n = 1024*a, 1024*b, 1024*c
        lo, hi = -1, n[2]-int(a == b == 0)
        if not ordinary(*n, hi):
            continue
        while hi-lo > 1:
            mid = (hi+lo)//2
            if ordinary(*n, mid):
                hi = mid
            else:
                lo = mid
        require(ordinary(*n, hi), 'failed planar test')
        yield (*n, hi)
    for j in range(96):
        x, y = int(5200*cos(j*pi/48)), int(5200*sin(j*pi/48))
        z, t = -14000, 6000
        require(z < -t <= 0 and F(-z-t,t-z) == ALPHA and
                F(x*x+y*y,(t-z)**2) <= Z**2, 'invalid local witness')
        yield x, y, z, t


def axis_cover():
    """Each pair admits an ordinary contradiction or a bounded local form."""
    entries = list(forms())

    @lru_cache(None)
    def mask(patch):
        face, depth, i, j = patch
        m = 1 << depth
        a, b = 2*i-m, 2*j-m
        pts = [(u,v,m*m+u*u+v*v) for u in (a,a+2) for v in (b,b+2)]
        bits = 0
        for k, row in enumerate(entries):
            base, x, y, t = row[face]*m, row[(face+1)%3], row[(face+2)%3], row[3]
            sign = 1 if base+x*a+y*b > 0 else -1
            for u, v, norm in pts:
                val = base+x*u+y*v
                if t and (sign*val <= 0 or val*val < t*t*norm):
                    break
            else:
                bits |= 1 << k
        return bits

    stack = list(combinations_with_replacement([(i,0,0,0) for i in range(3)], 2))
    leaves = 0
    while stack:
        a, b = stack.pop()
        if mask(a) & mask(b):
            leaves += 1
            continue
        if a[1] > b[1]:
            a, b = b, a
        f, d, i, j = a
        require(d < 9, ('uncovered old axes', a, b))
        for u, v in product((0,1), repeat=2):
            stack.append((b,(f,d+1,2*i+u,2*j+v)))
    print(f'PASS local radius {Z}, {leaves} closed axis pairs', flush=True)


def test_support(k, ct, multiplier, theta):
    """Quadratic in P=|(Gf)_u|, Y=|f_v|, R=|(Gf)_w|.

    Certify 300 Y^2 >= (ct/10) R^2 - k P^2. The coupled determinant
    gives lower(P,Y,R) <= 0, and the opposite plane bounds |(Gf)_v|^2.
    """
    a, z = ALPHA, Z
    cap = a+2*z*z
    trace = WL-2*XH*(a+z*z)-4*HH*z-2*(F(1,2)-F(5,2)*S)*z*z
    d, e = 55-15*T, 55-15*S
    require(min(d, trace, multiplier) > 0, 'nonpositive factor')

    def remainder(P,Y,R):
        u = (WH*P+(5-15*S)*Y+HH*R)/d
        w = (HH*P+6*HH*Y+XH*R)/d
        q0 = ((5-15*S)*P+300*Y)/d
        q2 = q0**2+900*u*u/d-(6*HL/e)**2*R*R
        if theta:
            cross = theta*q2+z*z*R*R/theta
        else:
            cross = 2*z*(q0+6*HH*R/d)*R
        loss = cap*(P*P+q2)+2*z*P*R+cross
        adj_loss = 300*cap/trace*(u*u+Y*Y+2*z*(u+Y)*w)
        lower = R*R-loss-adj_loss
        return 300*Y*Y+k*P*P-F(ct,10)*R*R+multiplier*lower

    a0, b0, c0 = (remainder(*v) for v in [(1,0,0),(0,1,0),(0,0,1)])
    x = (remainder(1,1,0)-a0-b0)/2
    y = (remainder(1,0,1)-a0-c0)/2
    z0 = (remainder(0,1,1)-b0-c0)/2
    det = a0*b0*c0+2*x*y*z0-a0*z0*z0-b0*y*y-c0*x*x
    require(a0 > 0 and a0*b0 > x*x and det > 0, ('failed support', k,ct))


def header():
    rows = [(2,3,10), (5,7,24), (10,12,41), (15,15,50),
            (20,17,55), (30,19,58), (50,20,59)]
    for k, ct, m in rows:
        test_support(k, ct, F(m,20), F(3,5) if k >= 20 else F(0))
    print('PASS seven joint quadratic supports', flush=True)
    # Marginal bound constants for cover.cpp in millionths.
    entries = dict(X=XL,W=WH,U=UL,A=UH,L=LL,B=LH,H=HL,J=HH)
    out = []
    for key, value in entries.items():
        require((value*SCALE).denominator == 1, 'inexact bound')
        out.append(f'constexpr Int {key} = {int(value*SCALE)};')
    out.append('constexpr std::pair<Int,Int> coupled[] = {')
    out.extend(f'    {{{k},{ct}}},' for k, ct, m in rows)
    out.append('};')
    return '\n'.join(out)+'\n'


def main():
    bounds = header()
    axis_cover()
    with tempfile.TemporaryDirectory() as tmp:
        (Path(tmp)/'bounds.h').write_text(bounds)
        exe = Path(tmp)/'cover'
        subprocess.run([os.environ.get('CXX','c++'), '-std=c++17', '-O3',
                        '-I', tmp, str(HERE/'cover.cpp'), '-o', str(exe)], check=True)
        subprocess.run([str(exe)], check=True)
    print(f'PASS symmetric C in [{1-T},{1-S}]')


if __name__ == '__main__':
    main()
