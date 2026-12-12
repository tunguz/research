"""Exact marginal bounds and closed interval partition for the pure fifth test."""
from fractions import Fraction as F
from math import isqrt
from pathlib import Path
from tempfile import TemporaryDirectory
from concurrent.futures import ThreadPoolExecutor
import os
import subprocess

HERE = Path(__file__).resolve().parent
UNIT = 10**6
RAD = 10**12


def downward(x):
    return int(x*UNIT // 1)


def upward(x):
    return -downward(-x)


def lower(x):
    return F(isqrt(x.numerator*RAD**2 // x.denominator), RAD)


def upper(x):
    return lower(x) + F(1, RAD)


def bounds(a, b, c, d):
    """s in [a,b] and theta in [c,d], with endpoints in thousandths."""
    s, S, t, T = (F(x, 1000) for x in (a, b, c, d))
    if not F(1,100) <= s < S <= F(1,4) or not 0 <= t < T <= 1:
        raise ValueError('invalid parameter cell')
    center = max(t, min(T, F(1,2)))
    f = center*(1-center)
    excess = upper(f*(1-s))
    gl, gh = lower(s*(1-s)/2), upper(S*(1-S)/2)
    kl, kh = lower(s/(2*(1-s))), upper(S/(2*(1-S)))
    base = (5-T)*lower(1-S) - upper(f)
    if base <= 0:
        raise ValueError('nonpositive coupling denominator')
    X = F(11,2)+s*(5-T)/2
    W = 10-s*(5-T)
    U = F(61,2)+s*(75-11*T)/2
    A = F(61,2)+S*(75-11*t)/2
    L, B = 100-S*(75-11*t), 100-s*(75-11*T)
    h0 = gl*(5-T)
    h1 = gh*(5-t)+upper(S/2)*f/(2*base)
    j0 = 11*h0 + 20*gl*base/upper(base**2+f)
    j1 = 11*h1 + 20*gh
    e = 20*gh*upper(f)/base
    return (downward(X), upward(W), downward(U), downward(L), upward(A), upward(B),
            downward(h0), upward(h1), upward(e), downward(j0), upward(j1),
            downward(excess*kl), upward(excess*kh), downward(excess), upward(excess))


# Adjacent s bands and their theta cuts. Every band includes the full d range.
BANDS = (
    (115, 120, (0, 600, 800, 950, 1000)),
    (120, 130, (0, 750, 1000)),
    (130, 175, (0, 1000)),
    (175, 250, (0, 1000)),
)


def cells():
    previous = 115
    for a, b, cuts in BANDS:
        if a != previous or not a < b or cuts[0] != 0 or cuts[-1] != 1000:
            raise ValueError('incomplete partition')
        for c, d in zip(cuts, cuts[1:]):
            if c >= d:
                raise ValueError('unsorted theta cuts')
            yield a, b, c, d
        previous = b
    if previous != 250:
        raise ValueError('wrong upper endpoint')


def main():
    partition = list(cells())
    with TemporaryDirectory() as directory:
        binary = Path(directory)/'qubit'
        subprocess.run([os.environ.get('CXX', 'c++'), '-std=c++17', '-O3',
                        HERE.parent/'cover.cpp', '-o', binary], check=True)

        def certify(cell):
            data = ' '.join(map(str, (*bounds(*cell), 0, 0)))
            result = subprocess.run([binary], input=data, text=True,
                                    stdout=subprocess.PIPE, check=True)
            total, pure, depth = map(int, result.stdout.split())
            if not 0 <= pure <= total or total < 6 or not 0 <= depth <= 22:
                raise ValueError('invalid coverage counts')
            return total, pure, depth

        with ThreadPoolExecutor(int(os.environ.get('JOBS', '8'))) as pool:
            results = list(pool.map(certify, partition))
    print('  s band    theta band   leaves    pure   depth')
    for (a,b,c,d), (total,pure,depth) in zip(partition, results):
        print(f'{a:3}-{b:3}    {c:3}-{d:4}   {total:6}   {pure:5}      {depth:2}')
    print('PASS   s in [115,250]/1000, every middle eigenray')
    print(sum(r[0] for r in results), 'axis pairs,', sum(r[1] for r in results),
          'using the pure fifth test')


if __name__ == '__main__':
    main()
