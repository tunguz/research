"""Perpendicular type 3 for 9.42 <= H <= 10.05, gap <= 1.1, .58 <= t <= .75."""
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
GAP = F(11,10)
KAPPA = F(23,10)
HIGH = (9420, 9700, 9950, 10050)
TILT = (580, 600, 650, 750)
COUPLING = 1900


def require(ok, msg):
    if not ok:
        raise ArithmeticError(msg)


def root(x, up=False):
    return F(isqrt(x.numerator*Q**2//x.denominator) + int(up), Q)


def endpoints(values, upper):
    return [-(-a*Q//1) if i in upper else a*Q//1 for i, a in enumerate(values)]


def bounds(cell):
    B0, B1, t, T, h, H = [F(q, 1000) for q in cell]
    k, e1 = KAPPA, GAP
    A0 = root(1200/B1)
    A1 = root(1200/B0+e1**2, True)
    M1 = (A1+e1)/2
    L0 = (root(1200/B1+e1**2)-e1)/2
    R, S = B0-M1, B1-L0
    w, W = B0-T, B1-t
    require(0 < t <= T and 2*T < R < S and A0+t > 2*k, ('range', cell))
    v, V = min(t*(R-t), T*(R-T)), T*(S-T)
    h2 = max(h*h, (v+k*(A0+t-2*M1))/(2*(1+k/(R-T))))
    H2 = min(H*H, V)
    if h2 > H2:
        return None
    h, H = root(h2), root(H2, True)
    # Match the upper end of the affine segment to its rounded value.
    H2 = H*H
    # Keep the gap square and the variance contribution together.
    # Only the scalar lower bounds depend on this finer spectral grid.
    xs, us = [], []
    heights = [B0+(B1-B0)*i/10 for i in range(11)]
    gaps = [e1*i/10 for i in range(11)]
    for (lo, hi), (e, f) in product(segments(heights), segments(gaps)):
        a = root(1200/hi+e*e)
        b = root(1200/lo+f*f, True)
        r = lo-(b+f)/2
        require(r >= R, 'subcell gap')
        v0 = t*(r-t)
        d = (v0-2*H2)/(2*k)
        xs.append((a+t)/2+d)
        us.append(300/hi+e*e/2+lo*t-t*t/2+H2-v0+d*((b+T) if d < 0 else a+t))
    xscore, score = min(xs), min(us)
    x = max(L0+h2/(S-t), xscore)
    X = min(M1+H2/(R-T), B1-h2/T)
    if x > X:
        return None

    g2 = V-h2
    G = root(g2, True)
    c = (e1+T)/2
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

    # For h_actual = H - (H-h) lambda, both lower bounds gain
    # a nonnegative slope. Use zero slope for an independent bound.
    slope = (H2-h*h)/k
    dx = slope if x == xscore else F(0)
    du = slope*(A0+t-k) if U == score else F(0)
    if dx > 0 or du > 0:
        size = H-h
        values = (x, W, U, lo, A, hi, H, H, E, C0*H-r, C1*H+r, -size, size, dx, dx)
        data = endpoints(values, (1,4,5,7,8,10,12,14))
        require(data[6]+min(0,data[11]) == h*Q, 'equatorial minimum')
        return data+[-1,0]+endpoints((du, du, C0*size, C1*size), (1,3))
    values = (x, W, U, lo, A, hi, h, H, E, jl, ju)
    return endpoints(values, (1,4,5,7,8,10))+[0]*6


def segments(cuts):
    require(all(a < b for a,b in zip(cuts, cuts[1:])), 'unordered grid')
    return list(zip(cuts, cuts[1:]))


def boxes():
    require((HIGH[0],HIGH[-1]) == (9420,10050) and (TILT[0],TILT[-1]) == (580,750), 'grid endpoints')
    require(GAP == F(11,10), 'gap cap')
    b, t = F(HIGH[-1],1000), F(TILT[-1],1000)
    low = (root(1200/b+GAP**2)-GAP)/2
    require(2*t < b-low and t*(b-low-t) < F(COUPLING,1000)**2, 'variance cap')
    for start, end in segments(TILT):
        step = 50 if start < 650 else 100
        cuts = list(range(0, COUPLING+1, step))
        if start == 580:
            cuts = sorted(cuts+[625])
        require(cuts[-1] == COUPLING, 'coupling endpoint')
        for height,c in product(segments(HIGH), segments(cuts)):
            yield height+(start,end)+c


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
    print(f'PASS {len(stats)} cells, {sum(v[1] for v in stats)} axis pairs, '
          f'{sum(v[2] for v in stats)} pointwise, depth {max(v[3] for v in stats)}')


if __name__ == '__main__':
    main()
