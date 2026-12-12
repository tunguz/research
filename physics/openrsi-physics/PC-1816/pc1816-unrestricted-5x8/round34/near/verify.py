"""Exact reduction of the near-endpoint case to the paired Schur cover."""
from concurrent.futures import ThreadPoolExecutor
from fractions import Fraction as F
from pathlib import Path
from tempfile import TemporaryDirectory
import os
import subprocess

COVER = Path(__file__).resolve().parents[2] / 'round32' / 'joint'
M = 5000  # half in units of 1/10000


def require(condition, message):
    if not condition:
        raise ArithmeticError(message)


def slabs(cells, index):
    edges = {0, M}
    for r in cells:
        edges.update(r[index:index+2])
    edges = sorted(edges)
    for a, b in zip(edges, edges[1:]):
        yield a, b, [r for r in cells if r[index] <= a and b <= r[index+1]]


def partition():
    # k = 10-G_ww, y = |b_w|^2/k in [0,1/4].  The larger and
    # smaller h_i^2 are k(5-4y-k +/- 2d)/2, where 0 <= 2d <= 1.
    k = F(2, 25)
    U = 5 - 4*F(1, 4) - k
    require(k*6/2 <= F(1, 4) and (U-1)/(U+1) > F(9, 16), 'bad coupling bounds')
    require(1-k/4 >= F(41, 50), 'outside the earlier chart')
    rows = []
    for line in (COVER / 'cells.txt').read_text().splitlines():
        r = tuple(map(int, line.split()))
        require(len(r) == 10 and all(0 <= r[j] < r[j+1] <= M for j in (0, 2, 4)),
                'invalid Round 32 cell')
        if 3*r[0] <= 4*r[3] and 3*r[2] <= 4*r[1]:
            rows.append(r)
    # On the interior of each elementary rectangle, either it misses
    # the open sector entirely or we require every p in [0,1/2].
    for a, b, first in slabs(rows, 0):
        for c, d, second in slabs(first, 2):
            if 3*a >= 4*d or 3*c >= 4*b:
                continue
            end = 0
            for r in sorted(second, key=lambda r: r[4]):
                require(r[4] <= end, ('gap in p', a, b, c, d, end))
                end = max(end, r[5])
            require(end == M, ('incomplete p interval', a, b, c, d))
    require(rows, 'empty archive')
    return rows


def main():
    rows = partition()
    with TemporaryDirectory() as tmp:
        exe = Path(tmp) / 'schur'
        subprocess.run([os.environ.get('CXX', 'c++'), '-std=c++17', '-O3',
                        str(COVER / 'verify.cpp'), '-o', str(exe)], check=True)
        jobs = max(1, min(int(os.environ.get('JOBS', '4')), len(rows)))

        def run(chunk):
            data = str(len(chunk)) + '\n' + ''.join(' '.join(map(str, r))+'\n' for r in chunk)
            text = subprocess.check_output([str(exe)], input=data, text=True)
            return tuple(int(x) for x in text.split() if x.isdecimal())

        with ThreadPoolExecutor(jobs) as pool:
            totals = tuple(map(sum, zip(*pool.map(run, [rows[i::jobs] for i in range(jobs)]))))
    require(len(totals) == 3 and totals[0] == len(rows), 'incomplete Schur replay')
    print(f'PASS 0 <= k <= 2/25, {totals[0]} cells, {totals[1]} closed axis pairs, '
          f'{totals[2]} joint forms')


if __name__ == '__main__':
    main()
