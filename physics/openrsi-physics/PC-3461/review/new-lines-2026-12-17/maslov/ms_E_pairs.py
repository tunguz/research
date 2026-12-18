"""Solve for explicit pairs of distinct same-order profiles with equal (K, kappa, ell), kappa > 1. FLOATING POINT.

Given a verified crossing between main-half segments i and j (ms_E_verify.py), Newton's method in the two ray
angles (theta_A, theta_B) on F = (log kappa_A - log kappa_B, log ell_A - log ell_B), with each point solved
exactly on its ray (stable curve by bisection, then It = n + 1). Prints both profiles.

Run:  python ms_E_pairs.py DATA_DIR K:n:i:j [K:n:i:j ...]      (needs MS_LIB)
"""
import math
import pathlib
import sys

import numpy as np

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
from ms_acid import solve  # noqa: E402
import ms_lib as ML  # noqa: E402
from ms_E_verify import main_half_idx  # noqa: E402


def point(z, th, ja, jb):
    c, K, n = z['c'], float(z['K']), int(z['n'])
    tha, thb = float(z['th'][ja]), float(z['th'][jb])
    if thb < tha - math.pi:
        thb += 2*math.pi
    f = (th - tha)/(thb - tha)
    rho = lambda j: float(np.hypot(*(z['A'][j] - c))) + float(z['d'][j])
    rg = (1 - f)*rho(ja) + f*rho(jb)
    dg = math.exp((1 - f)*math.log(z['d'][ja]) + f*math.log(z['d'][jb]))
    r = solve(c, th, K, n, rg, dg)
    return r


def main():
    d = pathlib.Path(sys.argv[1])
    for spec in sys.argv[2:]:
        Ks, n, i, j = spec.split(':'); n, i, j = int(n), int(i), int(j)
        z = dict(np.load(d/('ms_K%s_n%d.npz' % (Ks, n))))
        o = main_half_idx(z)
        ja, ja1, jb, jb1 = o[i], o[i + 1], o[j], o[j + 1]
        x = lambda r: np.array([r['out'][16], math.log(r['out'][17])])
        # initial guess: polygon crossing
        A0, A1 = x(dict(out=z['out'][ja])), x(dict(out=z['out'][ja1]))
        B0, B1 = x(dict(out=z['out'][jb])), x(dict(out=z['out'][jb1]))
        dA, dB = A1 - A0, B1 - B0
        M = np.column_stack([dA, -dB]); st = np.linalg.solve(M, B0 - A0)
        tha = lambda s: float(z['th'][ja]) + s*(((float(z['th'][ja1]) - float(z['th'][ja]) + math.pi) % (2*math.pi)) - math.pi)
        thb = lambda s: float(z['th'][jb]) + s*(((float(z['th'][jb1]) - float(z['th'][jb]) + math.pi) % (2*math.pi)) - math.pi)
        ta, tb = tha(st[0]), thb(st[1])
        h = 1e-7
        for it in range(12):
            ra, rb = point(z, ta, ja, ja1), point(z, tb, jb, jb1)
            F = x(ra) - x(rb)
            if np.max(np.abs(F)) < 1e-11:
                break
            Ja = (x(point(z, ta + h, ja, ja1)) - x(ra))/h
            Jb = (x(point(z, tb + h, jb, jb1)) - x(rb))/h
            J = np.column_stack([Ja, -Jb])
            dlt = np.linalg.solve(J, -F)
            ta += dlt[0]; tb += dlt[1]
        cosang = abs(Ja @ Jb)/(np.linalg.norm(Ja)*np.linalg.norm(Jb))
        print('K=%s order %d: |F| = %.1e after %d Newton steps; angle between the two arcs %.3e rad' %
              (Ks, n, np.max(np.abs(F)), it, math.acos(min(1.0, cosang))))
        for name, r, th in (('A', ra, ta), ('B', rb, tb)):
            o3 = r['out']
            print('   %s: ray %.9f  log g %.12f  log p %.12f  It-n-1 %.1e  log kappa %.10f  ell %.10f  '
                  'U_L %.8f  U_R %.8f  depth %.3e' % (name, th, r['A'][0], r['A'][1], o3[3] - n - 1, o3[16], o3[17],
                                                      2*r['A'][0] + r['A'][1], 2*math.log(o3[6]) + math.log(o3[7]),
                                                      r['d']))
            # independent check: the same profile shot from its other axis (right-axis data as input)
            rv = ML.shot(math.log(o3[6]), math.log(o3[7]), float(Ks))
            print('      reversed shot: It-n-1 %.1e  log kappa %.10f (expect %.10f)  ell %.8f (expect %.8f)'
                  % (rv[3] - n - 1, rv[16], -o3[16], rv[17], o3[17]/math.exp(o3[16])))


if __name__ == '__main__':
    main()
