"""Projected upper proof at determinant 300 using Round 38 plane stage 0."""
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction as F
from itertools import product
from math import isqrt
import os
from pathlib import Path
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
Q = 10**6
HIGH = (890, 925, 945, 960, 970, 980, 990, 1000, 1005, 1010, 1015, 1020)
NARROW = (1004, 1010, 1015)


def require(ok, msg):
    if not ok:
        raise ArithmeticError(msg)


def root(x, up=False):
    return F(isqrt(x.numerator*Q**2//x.denominator) + int(up), Q)


def endpoints(values, upper):
    return [-(-a*Q//1) if i in upper else a*Q//1 for i, a in enumerate(values)]


def bounds(cell):
    B0, B1, t, T, h, H = [F(q, 100) for q in cell]
    narrow = t < F(3,4)
    k = F(27,10)
    e1 = F(67,100) if narrow else F(11,10)
    A0 = root(1200/B1)
    A1 = root(1200/B0+e1**2, True)
    M1 = (A1+e1)/2
    L0 = (root(1200/B1+e1**2)-e1)/2
    T = min(T, (3*B1-2*A0)/5)
    if T < t:
        return None

    R, S = B0-M1, B1-L0
    w, W = B0-T, B1-t
    require(0 < t <= T < R and 2*T < S and A0+t > 2*k, ('range', cell))
    v, V = min(t*(R-t), T*(R-T)), T*(S-T)
    h2 = max(h*h, (v+k*(A0+t-2*M1))/(2*(1+k/(R-T))))
    H2 = min(H*H, V)
    if h2 > H2:
        return None
    h, H = root(h2), root(H2, True)
    d = (v-2*H2)/(2*k)
    x = max(L0+h2/(S-t), (A0+t)/2+d, A0+t-3*W/4)
    X = min(3*W/4, M1+H2/(R-T), B1-h2/T)
    if x > X:
        return None

    g2 = V-h2
    G = root(g2, True)
    c = (e1+T)/2
    score = 300/B1+B0*t-t*t/2+H2-v+d*((A1+T) if d < 0 else A0+t)
    U = max(x*x+h2, score)
    A = X*X+H2+c*c
    r = e1*root(V+T*g2/(R-T), True)/2
    C0, C1 = B0+A0/2, B1+A1/2
    jl = max((x+w)*h-c*G, C0*h-r)
    ju = min((X+W)*H+c*G, C1*H+r)
    E = e1*root(R*g2/(R-T), True)/2
    lo = max(w*w+v, B0*B0-(B0+M1)*T)
    hi = min(W*W+V, B1*B1-(B1+L0)*t)
    if U > A or lo > hi or jl > ju:
        return None

    # No correlation corrections, local caps or additional rows.
    values = (x, W, U, lo, A, hi, h, H, E, jl, ju)
    return endpoints(values, (1,4,5,7,8,10))+[0]*6


def segments(cuts):
    require(all(a < b for a,b in zip(cuts, cuts[1:])), 'unordered grid')
    return list(zip(cuts, cuts[1:]))


def boxes():
    b0, b1 = F(HIGH[0], 100), F(HIGH[-1], 100)
    require(b1 == F(51,5), 'upper spectrum')
    require(3*b0-2*root(1200/b0) < 5*F(3,4), 'lower spectral cut')
    require(3*b1-2*root(1200/b1) < 5*F(9,5), 'upper tilt cut')
    low = (root(1200/b1+F(11,10)**2)-F(11,10))/2
    require(b1-low < F(54,10), 'variance cap')
    require((NARROW[0],NARROW[-1]) == (1004,1015), 'narrow spectral limits')
    for a in segments(HIGH):
        for b in segments((75, 85, 100, 120, 140, 160, 180)):
            for c in segments(range(0,271,10)):
                yield a+b+c
    for a, b in product(segments(NARROW), segments(range(0,271,10))):
        yield a+(65,75)+b


def main():
    cells = [(cell, bounds(cell)) for cell in boxes()]
    cells = [(cell, data) for cell, data in cells if data is not None]
    with tempfile.TemporaryDirectory() as tmp:
        exe = Path(tmp)/'cover'
        subprocess.run([os.environ.get('CXX','c++'), '-std=c++17', '-O3', '-DFAST',
                        str(HERE.parents[1]/'round39'/'cover.cpp'), '-o', str(exe)], check=True)

        def run(item):
            cell, data = item
            p = subprocess.run([exe], input=' '.join(map(str, data)), text=True, capture_output=True)
            require(p.returncode == 0, (cell, p.stderr))
            count, pure, depth = map(int, p.stdout.split())
            require(0 <= pure <= count and count >= 6 and 0 <= depth <= 22, ('counts', cell))
            return cell[2], count, pure, depth

        with ThreadPoolExecutor(max(1, int(os.environ.get('JOBS','5')))) as pool:
            stats = list(pool.map(run, sorted(cells, key=lambda job: job[0][2])))
    for label, lo, hi in [('broad',75,180), ('narrow',65,75), ('all',65,180)]:
        s = [row for row in stats if lo <= row[0] < hi]
        print(f'PASS {label} {len(s)} cells, {sum(v[1] for v in s)} axis pairs, '
              f'{sum(v[2] for v in s)} pointwise, depth {max(v[3] for v in s)}')


if __name__ == '__main__':
    main()
