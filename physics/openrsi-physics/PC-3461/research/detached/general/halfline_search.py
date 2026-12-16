"""Exploratory half-line normal search. See halfline_search.md."""
import argparse
from math import sqrt
from pathlib import Path
import subprocess
import tempfile
import numpy as np


def grid():
    m = np.unique(np.r_[np.arange(3, 94, 3) / 576 + 1/3,
                        1/3 + 2.0**(-np.arange(8, 16)),
                        .5 - 2.0**(-np.arange(5, 50))])
    c = np.unique(np.r_[np.geomspace(1e-4, .02, 7),
                        np.arange(.02, .55, .005),
                        np.geomspace(.55, 20, 16)])
    for x in m:
        for y in c:
            yield x, y
            yield x, -y


def solve(sample, jobs):
    src = Path(__file__).resolve().with_suffix('.cpp')
    with tempfile.TemporaryDirectory() as folder:
        exe = Path(folder) / 'probe'
        subprocess.run(['clang++', '-std=c++17', '-O3', '-ffp-contract=off',
                        str(src), '-o', str(exe)], check=True)
        data = ''.join(f'{m:.17g} {c:.17g}\n' for m, c in sample)
        return subprocess.run([str(exe), str(jobs)], input=data, text=True,
                              capture_output=True, check=True).stdout


def analyze(data):
    lines = data.splitlines()
    complete = [list(map(float, line.split())) for line in lines
                if len(line.split()) == 41]
    if not complete:
        raise RuntimeError("No trajectories with both resolutions")
    x = np.array(complete)
    m, c, V, g, P, D, time = x[:, :7].T
    s = x[:, 7:].reshape(-1, 2, 17)
    minJ = np.min(s[:, :, -2], axis=1)
    minR = np.min(s[:, :, -1], axis=1)
    states = s[:, :, :15].reshape(-1, 2, 3, 5)
    N = states[:, 1, -1, 2:]
    gap = np.max(abs(states[:, :, 1:, 2:]-N[:, None, None, :]), axis=(1, 2, 3))
    dist = np.max(states[:, :, -1, 0], axis=1)
    error = np.max(states[:, :, :, 1], axis=(1, 2))
    ok = np.isfinite(x).all(axis=1) & (gap < 1e-5) & (dist < .01)
    ok &= (error < 1e-8) & (time > 10)
    print(f'{len(lines)} attempted, {len(x)} integrated, {ok.sum()} retained')
    if not ok.any():
        raise RuntimeError("All integrations inconclusive")
    K = 8*m**3*(1-m)**2*(1-2*m)
    print('distinct m', len(set(m[ok])), 'K range', K[ok].min(), K[ok].max())
    gh = g*np.exp(c*V)
    B = g*g*P
    sigma = (2*B-gh**3)/(3*B+gh*(B-gh**3)/(1-gh))+c
    Vpush = np.array([-g*sigma, P*(2*sigma-1), D*(1-sigma)]).T
    orientation = np.sum(Vpush*N, axis=1)
    X = N[:, 1]+2*(1-g)*N[:, 2]
    print('maximum normal discrepancy', gap[ok].max())
    for key, a in [('X.N', X), ('N_g', N[:, 0]), ('N_P', N[:, 1]),
                   ('N_D', N[:, 2]), ('N.Vpush', orientation), ('Xr', minJ),
                   ('XG/Xr', minR)]:
        i = np.argmin(np.where(ok, a, np.inf))
        print(f'{key:10s} min {a[i]:.10g} nonpositive {(a[ok] <= 0).sum()} '
              f'at m={m[i]:.17g} c={c[i]:.8g}')
    i = np.argmin(np.where(ok, X, np.inf))
    print('jets at minimum X.N', tuple(map(float, (g[i], P[i], D[i]))))
    print('below 1/sqrt(2)', (X[ok] < 1/sqrt(2)).sum())
    print('below -1/64', (minR[ok] < -1/64).sum())


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--jobs', type=int, default=1)
    parser.add_argument('--save', type=Path)
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("jobs must be positive")
    data = solve(grid(), args.jobs)
    if args.save:
        args.save.write_text(data)
    analyze(data)
