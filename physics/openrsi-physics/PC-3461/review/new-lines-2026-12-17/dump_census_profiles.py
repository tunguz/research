"""Join every row of the census research/census_roots.csv.gz (33,912 solutions of orders 0-5) with the
independent integrator of the second review pass, and pickle the joined profiles. FLOATING POINT.

The joining is order_four_vs_census.profile (review/independent-2026-12-17-order-four/), which uses
census_check.py (review/independent-2026-12-14-followup/). That integrator shares no code with the notes'
shooters or with exp1_shoot.cpp. The pickle is a list of dicts with keys K, n, L and R (end data g, p, D,
w, q, d at unit inward slope), k, l, a, h, proper, ..., plus 'sign' = the census row's initial_sign.
Several checks of this folder take it as their census profile file (CENSUS_PKL, PROF).

Run from anywhere:  python3 -B dump_census_profiles.py OUT.pkl [processes, default 2]
"""
import csv
import gzip
import pathlib
import pickle
import sys
import time
from multiprocessing import Pool

HERE = pathlib.Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / 'independent-2026-12-17-order-four'))
import order_four_vs_census as T  # noqa: E402


def main():
    out = sys.argv[1]
    procs = int(sys.argv[2]) if len(sys.argv) > 2 else 2
    with gzip.open(T.C.TABLE, 'rt') as fh:
        rows = list(csv.DictReader(fh))
    t0 = time.time()
    with Pool(procs) as pool:
        prof = pool.map(T.profile, rows, chunksize=16)
    for x, r in zip(prof, rows):
        x['sign'] = int(r['initial_sign'])
    with open(out, 'wb') as fh:
        pickle.dump(prof, fh)
    print('%d profiles written to %s in %d s' % (len(prof), out, round(time.time() - t0)))


if __name__ == '__main__':
    main()
