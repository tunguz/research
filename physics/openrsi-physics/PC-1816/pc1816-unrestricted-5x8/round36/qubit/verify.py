"""A closed radius-1/20 spectral box in determinant-300 normalization."""
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction as F
from math import isqrt
import os
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
UNIT = 10**6
RAD = 10**12


def require(ok, message):
    if not ok:
        raise ValueError(message)


def lower(x):
    return F(isqrt(x.numerator*RAD**2 // x.denominator), RAD)


def upper(x):
    return lower(x) + F(1, RAD)


def down(x):
    return int(x*UNIT // 1)


def up(x):
    return -down(-x)


def tangent(f0, f1, correction):
    """Upper bound for sqrt((1-lambda)*f0+lambda*f1)+lambda*correction."""
    r = upper((f0+f1)/2)
    return (r + max(f0/r, f1/r+2*correction))/2


RADIAL_ERROR = F(1, 20)


def middle_limit(k, S, d, D, beta, lo, hi):
    """When the two imbalances oppose, bound theta = |b_w|^2 / s."""
    if D < 0 and lo-beta*D > 0:
        imbalance, z = -D, lo-beta*D
    elif d > 0 and hi-beta*d < 0:
        imbalance, z = d, beta*d-hi
    else:
        return F(1)
    g = 2*RADIAL_ERROR
    share = min(F(1), F(1, 2) + z/((5+g)*(4+g)*S))
    # Test necessary overlap inequalities at the lower end of each tail.
    for i in range(1, 20):
        t = F(i, 20)
        b2 = (1-k*t/5)/2-(imbalance+z/(4+g))/(1+g)
        if b2 < 0 or lower((1-S)*share*t) > upper(b2)+upper((1-share)*(1-t)):
            return t
    return F(1)


def bounds(cell):
    k, K, d, D, beta, lo, hi = (F(n, 1000) for n in cell)
    require(F(3, 5) <= k < K <= F(5, 4) and -F(455, 1000) <= d < D <= F(21, 20)
            and 0 <= beta <= F(8, 5) and lo < hi, 'invalid cell')
    eps = RADIAL_ERROR
    g = 2*eps
    l, r = 1-eps/2, 1+eps/2
    S = min(K/4, F(1, 4))
    theta = middle_limit(k, S, d, D, beta, lo, hi)

    # a, A and b, B enclose the sum and sum of squares of the low eigenvalues.
    lm, LM = 300/(10+eps), 300/(10-eps)
    a, A = lower(4*lm+(1-g)**2), upper(4*LM+(1+g)**2)
    b, B = 2*lm+(1-g)**2, 2*LM+(1+g)**2
    m, M = (15-6*eps)*k, (16+8*eps)*K
    c, C = (15-g)*(16-g)-M, (15+g)*(16+g)-m

    # Half of each total squared coupling, before the signed imbalance.
    hmin = l*l*k*(5-theta-k)/2
    hmax = (r*r*5*K-l*l*K*K)/2
    jmin = hmin*((75-11*theta)/(5-theta))**2
    jmax = (r*r*1125*K-((15-6*eps)*K)**2)/2

    def hlo(p):
        return lower(hmin-(beta+(K*r if p > 0 else k*l))*p+lo)

    def hhi2(p):
        return hmax-(beta+(k*l if p > 0 else K*r))*p+hi

    h0, h1 = hlo(d), hlo(D)
    dh = h0-h1
    require((15-g)*h1 > (4+g)*(1+g)*upper(S), 'second coupling may reverse')
    e = min((4+g)*(1+g)*upper(S), (5+g)*(4+g)*(1+g)*S*upper(1-k/5)/(4*h1))

    def jlo(p):
        return lower(jmin+(lo-beta*p)*(c if lo >= beta*p else C)
                     -(A*M if p > 0 else a*m)*p-e*e)

    def jhi2(p):
        return jmax+(hi-beta*p)*(C if hi >= beta*p else c)-(a*m if p > 0 else A*M)*p

    j0, j1 = jlo(d), jlo(D)
    dj = j0-j1
    require(min(dh, dj) >= 0, 'unexpected endpoint ordering')
    H = min(tangent(hhi2(d), hhi2(D), dh), upper(2*hmax)+dh)
    J = min(tangent(jhi2(d), jhi2(D), dj), upper(2*jmax)+dj)
    x = (a+l*k)/2+d
    u = (b+m)/2+lo+((a if d >= 0 else A)-beta)*d
    U = (B+M)/2+hi+((A if d >= 0 else a)-beta)*d
    dx = D-d
    return (down(x), up(10-k+eps), down(u), down(100-16*K-20*eps),
            up(U), up(100-15*k+20*eps+eps**2), down(h0), up(H), up(e),
            down(j0), up(J), down(dh), up(dh), down(dx), up(dx), -1, 0,
            down((a-beta)*dx), up((A-beta)*dx), down(dj), up(dj))


K_EDGES = (600, 650, 780, 1250)


def cells():
    require(K_EDGES[0] == 600 and K_EDGES[-1] == 1250, 'missing k range')
    for k, K in zip(K_EDGES, K_EDGES[1:]):
        dense = k == 600
        strips = (
            ((-455, -400, -350, -300, -250) if dense else (-455, -340, -250),
              0, (400, 590, 950, 2650)),
            ((-250, -175, -100, -25, 50, 125, 190, 250) if dense else (-250, -125, 0, 125, 250),
              1600, (0, 220, 800, 3050)),
            ((250, 325, 400, 500, 600) if dense else (250, 400, 500, 600),
              0, (-400, -160, 600, 2650)),
            ((600, 850, 1050), 0, (190, 850, 2650)),
        )
        expected = ((-455, -250, 0, 400, 2650), (-250, 250, 1600, 0, 3050),
                    (250, 600, 0, -400, 2650), (600, 1050, 0, 190, 2650))
        require(len(strips) == len(expected), 'missing strip')
        for (edges, beta, levels), targets in zip(strips, expected):
            require((edges[0], edges[-1], beta, levels[0], levels[-1]) == targets,
                    'missing imbalance range')
            for d, D in zip(edges, edges[1:]):
                for lo, hi in zip(levels, levels[1:]):
                    # After covering the strip, choose the opposite plane in
                    # the three cells with a large adverse diagonal imbalance.
                    if beta == 0 and K <= 780 and D <= -340 and hi <= 590:
                        yield k, K, -D, -d, beta, -hi, -lo
                    else:
                        yield k, K, d, D, beta, lo, hi


def main():
    partition = list(cells())
    with TemporaryDirectory() as directory:
        binary = Path(directory)/'qubit'
        subprocess.run([os.environ.get('CXX', 'c++'), '-std=c++17', '-O3',
                        HERE.parent/'cover.cpp', '-o', binary], check=True)

        def certify(cell):
            data = ' '.join(map(str, bounds(cell)))
            result = subprocess.run([binary], input=data, text=True,
                                    stdout=subprocess.PIPE)
            require(result.returncode == 0, ('uncovered', cell))
            total, pure, depth = map(int, result.stdout.split())
            require(0 <= pure <= total and total >= 6 and 0 <= depth <= 22,
                    'invalid coverage counts')
            return total, pure, depth

        with ThreadPoolExecutor(int(os.environ.get('JOBS', '6'))) as pool:
            results = list(pool.map(certify, partition))

    print('k in thousandths    cells   leaves      pure   depth')
    for l, r in zip(K_EDGES, K_EDGES[1:]):
        group = [row for cell, row in zip(partition, results) if cell[:2] == (l, r)]
        print(f'{l:3}-{r:4}             {len(group):3}   {sum(t for t, p, f in group):6}'
              f'    {sum(p for t, p, f in group):6}   {max(f for t, p, f in group):5}')
    print('PASS', len(partition), 'cells, 3/5 <= k <= 5/4, s <= 1/4, radius 1/20')
    print(sum(r[0] for r in results), 'axis pairs,', sum(r[1] for r in results),
          'using the pure fifth test')


if __name__ == '__main__':
    main()
