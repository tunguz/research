"""Exact projected fifth-outcome test for any top eigenray, k >= 3/5, s <= 1/4."""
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


def bounds(cell):
    # d here denotes the signed half-difference of the G diagonals.
    k, K, d, D, beta, lo, hi = (F(x, 1000) for x in cell)
    require(F(3, 5) <= k < K <= F(5, 4) and -F(2, 5) <= d < D <= 1
            and 0 <= beta <= F(8, 5) and lo < hi, 'invalid cell')
    # 15*k <= 100-(G^2)_ww <= 16*K.  The residual is z+beta*d.
    m, M = 15*k, 16*K
    low_residual = lo*(240-(M if lo >= 0 else m))
    high_residual = hi*(240-(m if hi >= 0 else M))

    def hlo(p):
        return lower(min(a*(4-a-2*p)/2 for a in (k, K)) - beta*p + lo)

    def hhi2(p):
        return K*(5-K-2*p)/2-beta*p+hi

    h0, h1 = hlo(d), hlo(D)
    dh = h0-h1
    S = min(K/4, F(1, 4))
    require(15*h1 > 4*upper(S), 'real part may be negative')
    e = min(4*upper(S), 5*S*upper(1-k/5)/h1)

    def jlo(p):
        return lower(k*(1024-16*(16*k+22*p))/2
                     - beta*p*(240-16*k)+low_residual-e*e)

    def jhi2(p):
        return K*(1125-15*(15*K+22*p))/2 - beta*p*(240-15*K) + high_residual

    j0, j1 = jlo(d), jlo(D)
    dj = j0-j1
    require(min(dh, dj) >= 0, 'unexpected endpoint ordering')
    # Global upper bounds from the sums of the two squared couplings.
    hmax = min(tangent(hhi2(d), hhi2(D), dh), upper(K*(5-K))+dh)
    jmax = min(tangent(jhi2(d), jhi2(D), dj), upper(K*(1125-225*K))+dj)
    dx = D-d
    du = (11-beta)*dx
    x = (11+k)/2+d
    u = (61+m)/2+(11-beta)*d+lo
    U = (61+M)/2+(11-beta)*d+hi

    return (down(x), up(10-k), down(u), down(100-M), up(U), up(100-m),
            down(h0), up(hmax), up(e), down(j0), up(jmax),
            down(dh), up(dh), down(dx), up(dx), -1, 0,
            down(du), up(du), down(dj), up(dj))


# All cuts in thousandths. In the middle strip the third variable is
# z + (8/5)d. The outer strips use z directly.
K_EDGES = (600, 680, 800, 1250)
STRIPS = (
    ((-400, -250), 0, (400, 750, 2500)),
    ((-250, -125, 0, 125, 250), 1600, (0, 350, 1100, 2900)),
    ((250, 400, 600, 1000), 0, (-400, 50, 750, 2500)),
)


def cells():
    require(K_EDGES[0] == 600 and K_EDGES[-1] == 1250, 'missing k range')
    expected = ((-400, -250, 0, 400, 2500), (-250, 250, 1600, 0, 2900),
                (250, 1000, 0, -400, 2500))
    require(len(STRIPS) == len(expected), 'missing strip')
    for (edges, beta, levels), targets in zip(STRIPS, expected):
        require((edges[0], edges[-1], beta, levels[0], levels[-1]) == targets,
                'missing imbalance range')
        for k, K in zip(K_EDGES, K_EDGES[1:]):
            for d, D in zip(edges, edges[1:]):
                for lo, hi in zip(levels, levels[1:]):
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
    print('PASS', len(partition), 'cells, 3/5 <= k <= 5/4, s <= 1/4')
    print(sum(r[0] for r in results), 'axis pairs,', sum(r[1] for r in results),
          'using the pure fifth test')


if __name__ == '__main__':
    main()
