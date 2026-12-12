"""Projected proof for H <= 10.1, M-L <= 1.1, t >= 3/4 at determinant 300.

Uses the population bound of Round 38, plane, stage 0.
"""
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
GAP = F(11, 10)
KAPPA = F(27, 10)
HIGH = (890, 925, 945, 960, 970, 980, 990, 1000, 1005, 1010)
TILT = (75, 85, 100, 120, 140, 170)
COUPLING = tuple(range(0, 261, 10))


def require(ok, msg):
    if not ok:
        raise ArithmeticError(msg)


def root(x, up=False):
    return F(isqrt(x.numerator*Q**2//x.denominator) + int(up), Q)


def bounds(cell):
    B0, B1, t, T, h, H = [F(q, 100) for q in cell]
    A0 = root(1200/B1)
    A1 = root(1200/B0+GAP**2, True)
    M1 = (A1+GAP)/2
    L0 = (root(1200/B1+GAP**2)-GAP)/2
    T = min(T, (3*B1-2*A0)/5)
    if T < t:
        return None

    R, S = B0-M1, B1-L0
    w, W = B0-T, B1-t
    require(0 < t <= T < R and 2*T < S and A0+t > 2*KAPPA, ('range', cell))
    v, V = min(t*(R-t), T*(R-T)), T*(S-T)
    # Compare the score lower bound on x with interlacing at M.
    h2 = max(h*h, (v+KAPPA*(A0+t-2*M1))/(2*(1+KAPPA/(R-T))))
    H2 = min(H*H, V)
    if h2 > H2:
        return None
    d = (v-2*H2)/(2*KAPPA)
    x = max(L0+h2/(S-t), (A0+t)/2+d, A0+t-3*W/4)
    X = min(3*W/4, M1+H2/(R-T), B1-h2/T)
    if x > X:
        return None

    g2 = V-h2
    h, H, G = root(h2), root(H2, True), root(g2, True)
    c = (GAP+T)/2
    # Use the same score to preserve the relation between the two
    # coupling magnitudes in the lower bound on (G^2)_uu.
    U = max(x*x+h2, 300/B1+B0*t-t*t/2+H2-v+d*((A1+T) if d < 0 else (A0+t)))
    A = X*X+H2+c*c
    r = GAP*root(V+T*g2/(R-T), True)/2
    jl = max((x+w)*h-c*G, (B0+A0/2)*h-r)
    ju = min((X+W)*H+c*G, (B1+A1/2)*H+r)
    E = GAP*root(R*g2/(R-T), True)/2
    lo = max(w*w+v, B0*B0-(B0+M1)*T)
    hi = min(W*W+V, B1*B1-(B1+L0)*t)
    if U > A or lo > hi or jl > ju:
        return None
    values = (x, W, U, lo, A, hi, h, H, E, jl, ju)
    # Four zero correlation adjustments. No local caps or extra rows.
    return [-(-a*Q//1) if i in (1,4,5,7,8,10) else a*Q//1
            for i, a in enumerate(values)] + [0]*6


def segments(cuts):
    require(all(a < b for a,b in zip(cuts, cuts[1:])), 'unordered grid')
    return list(zip(cuts, cuts[1:]))


def boxes():
    b0, b1 = F(HIGH[0], 100), F(HIGH[-1], 100)
    t0, t1 = F(TILT[0], 100), F(TILT[-1], 100)
    require(b1 == F(101,10) and t0 == F(3,4), 'theorem endpoints')
    require(3*b0-2*root(1200/b0) < 5*t0, 'lower spectral cut')
    require(3*b1-2*root(1200/b1) < 5*t1, 'upper tilt cut')
    low = (root(1200/b1+GAP**2)-GAP)/2
    require(COUPLING[0] == 0 and b1-low < F(2*COUPLING[-1], 100), 'variance cap')
    for a, b, c in product(segments(HIGH), segments(TILT), segments(COUPLING)):
        cell = a+b+c
        data = bounds(cell)
        if data is not None:
            yield cell, data


def main():
    cells = list(boxes())
    with tempfile.TemporaryDirectory() as tmp:
        exe = Path(tmp)/'cover'
        subprocess.run([os.environ.get('CXX','c++'), '-std=c++17', '-O3', '-DFAST',
                        str(HERE.parent/'cover.cpp'), '-o', str(exe)], check=True)

        def run(item):
            cell, data = item
            p = subprocess.run([exe], input=' '.join(map(str, data)), text=True, capture_output=True)
            require(p.returncode == 0, (cell, p.stderr))
            count, pure, depth = map(int, p.stdout.split())
            require(0 <= pure <= count and count >= 6 and 0 <= depth <= 22, ('counts', cell))
            return count, pure, depth

        with ThreadPoolExecutor(max(1, int(os.environ.get('JOBS','4')))) as pool:
            stats = list(pool.map(run, cells))
    print(f'PASS {len(cells)} upper cells, {sum(v[0] for v in stats)} axis pairs, '
          f'{sum(v[1] for v in stats)} pointwise, depth {max(v[2] for v in stats)}')
    print('PASS H <= 101/10, M-L <= 11/10, H-Gww >= 3/4, det G = 300')


if __name__ == '__main__':
    main()
