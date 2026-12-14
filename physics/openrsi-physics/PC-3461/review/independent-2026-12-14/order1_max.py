"""Independent estimate of M_1, the largest angular constant K on the order-1 branch.

The repository's ONE_GLOBAL.md / FINITE_PROGRESS.md enclose

    0.038491635135752570366404956442226383931239 < M_1 < ...931244

and state that the maximum is attained by a reflection-symmetric profile. This script
follows the even order-1 family with the collocation solver in branch_check.py and
maximises K along it. It checks the *value* at the even-branch maximum. It does not test
the separate claim that no other component of order 1 reaches a larger K.

Run:  python3 order1_max.py [N]      (N even, default 32; needs numpy and mpmath)
"""
import functools
import sys

import mpmath as mp
import numpy as np

from branch_check import Solver, even_constraints, report

print = functools.partial(print, flush=True)
mp.mp.dps = 60

CLAIM = '0.038491635135752570366404956442226383931239'


def main():
    N = int(sys.argv[1]) if len(sys.argv) > 1 else 32
    s = Solver(N)
    x, mid = s.x, s.mid
    m1 = mp.mpf(7)/26
    K1 = 8*m1**3*(1-m1)**2*(1-2*m1)
    print(f'N = {N}, {mp.mp.dps} digits')
    print('K_1 =', mp.nstr(K1, 25))

    def Kof(delta, G0):
        G, nrm = s.solve(G0, even_constraints(s, delta))
        return s.diagnostics(G)['K'][mid], G, nrm

    # coarse scan along the side on which K rises above K_1
    seed = np.array([m1]*(N+1), dtype=object)
    prev, tab = None, []
    for dl in ['0.05', '0.2', '0.5', '0.8', '1.2', '1.6', '2.0', '2.5', '3.0', '4.0']:
        d = mp.mpf(dl)
        G0 = seed + d*m1*x**4/24 if prev is None else prev
        Kv, prev, nrm = Kof(d, G0)
        tab.append((d, Kv, prev))
        print('  delta=%5s  K=%s  K/K_1-1=%s  Newton residual %s' % (
            dl, mp.nstr(Kv, 24), mp.nstr(Kv/K1-1, 8), mp.nstr(nrm, 3)))

    # golden-section search between the neighbours of the best scan point
    i = max(range(len(tab)), key=lambda j: tab[j][1])
    a, b = tab[max(i-1, 0)][0], tab[min(i+1, len(tab)-1)][0]
    Gstart = tab[i][2]

    def f(d):
        return Kof(d, Gstart)[0]
    gr = (mp.sqrt(5)-1)/2
    c_, d_ = b-gr*(b-a), a+gr*(b-a)
    fc, fd = f(c_), f(d_)
    for _ in range(40):
        if fc > fd:
            b, d_, fd = d_, c_, fc
            c_ = b-gr*(b-a)
            fc = f(c_)
        else:
            a, c_, fc = c_, d_, fd
            d_ = a+gr*(b-a)
            fd = f(d_)

    # one parabolic step through three nearby points
    h = (b-a)*50 + mp.mpf('1e-4')
    mid_d = (a+b)/2
    f0, fm, fp = f(mid_d), f(mid_d-h), f(mid_d+h)
    dstar = mid_d - h*(fp-fm)/(2*(fp-2*f0+fm))
    Kmax, Gm, nrm = Kof(dstar, Gstart)

    print('delta*        =', mp.nstr(dstar, 15))
    print('K_max         =', mp.nstr(Kmax, 32), '  Newton residual', mp.nstr(nrm, 3))
    print('repo lower bd =', CLAIM)
    print('difference    =', mp.nstr(Kmax - mp.mpf(CLAIM), 5))
    print('K_max/K_1 - 1 =', mp.nstr(Kmax/K1-1, 12),
          '   4^9 log(K_max/K_1) =', mp.nstr(4**9*mp.log(Kmax/K1), 10),
          '  (repo: between 80.81 and 80.82)')
    report(s, Gm, f'profile at the maximum (N={N})')


if __name__ == '__main__':
    main()
