"""Check the slope ratio and length conventions against independently joined census profiles. FLOATING POINT.

PROF is a pickle of census profiles (list of dicts with K, n, L = left germ dict with g, p, R = right germ dict,
k = right slope in left units, l = length / (1 + k)), as written by the order-four review's joining script.
For a random sample, shoot from the left data and compare log kappa (out[16]) with log k and ell (out[17])
with l (1 + k); the old cx_shoot quantities out[5] and out[8] are shown for comparison.

Run:  python ms_prof_check.py PROF N [seed]      (needs MS_LIB)
"""
import math
import pathlib
import pickle
import sys

import numpy as np

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import ms_lib as M  # noqa: E402


def main():
    prof = [p for p in pickle.load(open(sys.argv[1], 'rb')) if p.get('ok')]
    N = int(sys.argv[2]); seed = int(sys.argv[3]) if len(sys.argv) > 3 else 1
    rng = np.random.default_rng(seed)
    print('# K n | It - n - 1 | log kappa: new - census, old out[5] - census | ell: new/census - 1, x_cut/census - 1')
    dk, dl = [], []
    for i in rng.choice(len(prof), N, replace=False):
        p = prof[i]
        o = M.shot(math.log(p['L']['g']), math.log(p['L']['p']), p['K'])
        lk, ell = math.log(p['k']), p['l']*(1 + p['k'])
        dk.append(abs(o[16] - lk)); dl.append(abs(o[17]/ell - 1))
        print('K=%-8g n=%d | %+.1e | %+.1e  %+.1e | %+.1e  %+.1e' % (p['K'], p['n'], o[3] - p['n'] - 1, o[16] - lk,
                                                                  o[5] - lk, o[17]/ell - 1, o[8]/ell - 1))
    print('max |log kappa difference| %.1e, max relative ell difference %.1e' % (max(dk), max(dl)))


if __name__ == '__main__':
    main()
