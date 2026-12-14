"""Higher-resolution repeat of ../independent-2026-12-14/order1_max.py.

Astra reported that with 81 points and 100 digits the even order-1 maximum is
    0.03849163513575257036640495644222638393124163...
which is inside the certified enclosure
    0.038491635135752570366404956442226383931239 < M_1 < ...931244
of ONE_GLOBAL.md. I found no saved record of that run, so this repeats it independently.

Method: same collocation solver, more points and digits. The maximum over the amplitude delta
is located by repeated three-point parabolic steps instead of a golden-section search.
As before this checks the value on the even branch only, not global maximality.

Run:  python3 order1_max_hires.py [N] [digits]     (defaults 64 and 90; needs numpy and mpmath)
"""
import functools
import pathlib
import sys

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent.parent / 'independent-2026-12-14'))

import mpmath as mp  # noqa: E402
import numpy as np  # noqa: E402

from branch_check import Solver, even_constraints  # noqa: E402

print = functools.partial(print, flush=True)

LOWER = '0.038491635135752570366404956442226383931239'
UPPER = '0.038491635135752570366404956442226383931244'
ASTRA = '0.03849163513575257036640495644222638393124163'


def newton(s, G, cons, maxit=40):
    stop = mp.mpf(10)**(-mp.mp.dps + 14)
    for _ in range(maxit):
        Fv, f, a = s.F(G)
        cv, cr = cons(G)
        res = np.concatenate([Fv, cv])
        A = np.vstack([s.J(G, f, a), cr])
        At = A.T
        dG = mp.lu_solve(mp.matrix(At.dot(A).tolist()), mp.matrix(At.dot(-res).tolist()))
        step = np.array([dG[i] for i in range(s.N+1)], dtype=object)
        G = G + step
        if max(abs(v) for v in step) < stop:
            break
    return G


def main():
    N = int(sys.argv[1]) if len(sys.argv) > 1 else 64
    mp.mp.dps = int(sys.argv[2]) if len(sys.argv) > 2 else 90
    s = Solver(N)
    x, mid = s.x, s.mid
    m1 = mp.mpf(7)/26
    print(f'N = {N} ({N+1} points), {mp.mp.dps} digits')

    def K_of(delta, G0):
        G = newton(s, G0, even_constraints(s, delta))
        return s.diagnostics(G)['K'][mid], G

    # continuation from the homogeneous seed to the neighbourhood of the maximum
    G = np.array([m1]*(N+1), dtype=object) + mp.mpf('0.3')*m1*x**4/24
    for dl in ['0.3', '0.7', '1.1', '1.37258302973628']:
        delta = mp.mpf(dl)
        Kv, G = K_of(delta, G)
        print('  delta = %-18s K = %s' % (dl, mp.nstr(Kv, 30)))

    # parabolic refinement of the stationary point
    for h in [mp.mpf('1e-6'), mp.mpf('1e-12'), mp.mpf('1e-18')]:
        f0, G = K_of(delta, G)
        fm, _ = K_of(delta-h, G)
        fp, _ = K_of(delta+h, G)
        step = h*(fp-fm)/(2*(fp-2*f0+fm))
        delta = delta - step
        print('  parabolic step with h = %s: delta moves by %s' % (mp.nstr(h, 2), mp.nstr(step, 5)))
    Kmax, G = K_of(delta, G)
    d = s.diagnostics(G)

    lo, hi = mp.mpf(LOWER), mp.mpf(UPPER)
    print('delta*  =', mp.nstr(delta, 30))
    print('K_max   =', mp.nstr(Kmax, 46))
    print('lower   =', LOWER)
    print('upper   =', UPPER)
    print('Astra   =', ASTRA)
    print('inside the certified interval:', bool(lo < Kmax < hi))
    print('K_max - Astra value          :', mp.nstr(Kmax - mp.mpf(ASTRA), 4))
    print('max |K - K(0)| over the grid :', mp.nstr(max(abs(k - d['K'][mid]) for k in d['K']), 4))
    print('max |E|                      :', mp.nstr(max(abs(e) for e in d['E']), 4))


if __name__ == '__main__':
    main()
