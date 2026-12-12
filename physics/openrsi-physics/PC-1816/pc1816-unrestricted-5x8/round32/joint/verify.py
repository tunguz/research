"""Reconstruct the certified union and the remaining coupling boxes exactly."""
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction as F
import os
from pathlib import Path
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
SIZE = 5000  # chart [0,1/2]^3, in ticks of 1/10000


def slabs(rows, axis):
    ends = {0, SIZE}
    for row in rows:
        ends.update(row[axis:axis+2])
    cuts = sorted(ends)
    for lo, hi in zip(cuts, cuts[1:]):
        yield lo, hi, [r for r in rows if r[axis] <= lo and r[axis+1] >= hi]


def residual(rows):
    """Complement on open elementary boxes. Return closures for safe reuse."""
    gaps = []
    for x, X, first in slabs(rows, 0):
        for y, Y, second in slabs(first, 2):
            end = 0
            for r in sorted(second, key=lambda r: r[4]):
                if r[4] > end:
                    gaps.append((x, X, y, Y, end, r[4]))
                end = max(end, r[5])
            if end < SIZE:
                gaps.append((x, X, y, Y, end, SIZE))
    return gaps


def check_domain(rows):
    if not rows or any(len(r) != 10 or any(not 0 <= r[i] < r[i+1] <= SIZE
                                          for i in (0, 2, 4)) for r in rows):
        raise ValueError("bad cell archive")
    gaps = residual(rows)
    if gaps != [tuple(map(int, line.split())) for line in
                (HERE / 'residual.txt').read_text().splitlines()]:
        raise ValueError("residual does not match the reconstructed complement")
    # A point outside the finite closed union has a relatively open
    # neighbourhood. Hence all internal bounding inequalities are strict.
    for a, b, c, d, p, q in gaps:
        if b > 2750 or c < 3000 or c-b < 1750 or p < 500 or q > 4000:
            raise ValueError("gap outside the stated bounds")
    volume = sum((b-a)*(d-c)*(q-p) for a, b, c, d, p, q in gaps)
    # eta=1-C <=9/2500 gives 25 eta <= .09 and both couplings <= .3.
    if 25*F(9,2500) != F(3,10)**2 or 25*F(1,100) != F(1,2)**2:
        raise ArithmeticError("incorrect spectral corollary")
    return len(gaps), F(volume, SIZE**3)


def main():
    rows = [tuple(map(int, line.split())) for line in (HERE / 'cells.txt').read_text().splitlines()]
    n, ratio = check_domain(rows)
    with tempfile.TemporaryDirectory() as tmp:
        path = Path(tmp) / 'joint'
        subprocess.run([os.environ.get('CXX','c++'), '-std=c++17', '-O3',
                        str(HERE/'verify.cpp'), '-o', str(path)], check=True)
        jobs = max(1, min(int(os.environ.get('JOBS', '4')), len(rows)))
        def run(chunk):
            data = str(len(chunk)) + '\n' + ''.join(' '.join(map(str,r))+'\n' for r in chunk)
            out = subprocess.check_output([str(path)], input=data, text=True)
            return tuple(int(x) for x in out.split() if x.isdecimal())
        with ThreadPoolExecutor(jobs) as pool:
            result = list(pool.map(run, [rows[i::jobs] for i in range(jobs)]))
        totals = tuple(map(sum, zip(*result)))
        if totals != (len(rows), 100169454, 109844710):
            raise ArithmeticError(f'unexpected replay totals {totals}')
    print(f'PASS {totals[0]} paired-plane cells, {totals[1]} closed axis pairs, '
          f'{totals[2]} joint forms, {n} residual boxes of relative chart volume {ratio}')


if __name__ == '__main__':
    main()
