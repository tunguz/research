"""Coverage table (markdown) from the ray census, via cx_analyze.analyze. Floating point.

Run:  python cx_table.py SCRATCH [subdir] > table.md
"""
import glob
import math
import pathlib
import sys

import numpy as np

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import cx_analyze as A  # noqa: E402


def main():
    scratch = pathlib.Path(sys.argv[1])
    sub = sys.argv[2] if len(sys.argv) > 2 else 'census'
    files = sorted(glob.glob(str(scratch/sub/'K*.npz')), key=lambda f: float(pathlib.Path(f).stem[1:]))
    print('| K | rays | star-shaped | It samples (failed) | min It | orders on every ray | orders on some ray '
          '| rays with 0 or >= 2 crossings (orders >= 4) | affine marks as expected | decreasing runs: '
          'smallest margin to an integer (It >= 5) | least transverse dIt/du (median) |')
    print('|---|---|---|---|---|---|---|---|---|---|---|')
    for f in files:
        r = A.analyze(f)
        lev = r['levels']
        bad = sum(v['c0'] + v['c2p'] for n, v in lev.items() if n >= A.NMIN)
        marks_ok = all(v['marks'] == v['expected'] for n, v in lev.items() if v['unreached'] == 0 and v['marks'] >= 0)
        sector = all(v['marks'] < 0 for v in lev.values())
        runs = r['runs_ge4']
        m = ('%.3f' % runs[0][0]) if runs else 'none'
        lt = r['least_transverse']
        lts = ('%.2f (%.2f)' % (lt[0], lt[1])) if lt else '-'
        nmin = min(lev) if lev else -1
        print('| %.6g | %d | %s | %d (%d) | %.3f | %d–%d | up to %d | %d | %s | %s | %s |'
              % (r['K'], r['nrays'], 'yes' if r['nonstar'] == 0 else 'no (%d)' % r['nonstar'],
                 r['nsamples'], r['failed_samples'], r['It_min_grid'], nmin, r['nmax'], r['nmax_any'], bad,
                 ('n/a (sector)' if sector else ('yes' if marks_ok else 'NO')), m, lts))


if __name__ == '__main__':
    main()
