"""Horizon exponents of the stationary exterior problem against the near-horizon spectrum.

research/exterior/matching.md reduces stationary biaxial perturbations of the full extremal
equal-spin Kerr-AdS5 exterior (Maison variables) and finds, at a bifurcation seed
s = r_+^2 = (n+1)(n+6)/10 in the harmonic l = n+3, the indicial determinant  t A(t) B(t)/c0^4,
t = p(p+1), with

    A = c0^2 t^2 - (132 s^2 + 122 s + 26) t + 388 s^2 + 436 s + 120,
    B = c0^2 t^2 - ( 78 s^2 +  68 s + 14) t + 100 s^2 + 100 s +  24,      c0 = 1 + 3 s.

A stationary perturbation scaling like rho^p near the horizon has Durkee-Reall eigenvalue
lambda = p(p+1). So the five values {0, roots of A, roots of B} should be exactly the five
eigenvalues of Durkee and Reall's (B.58) block for kappa = n+3 at X = s, divided by 4 + 12 X.
The (B.58) block below is the one I typed from the paper for the earlier follow-up review; it
shares nothing with the exterior calculation.
"""
import numpy as np
import sympy as sp

import bf_check as B

t = sp.Symbol('t')
worst = 0
for n in range(0, 8):
    s = sp.Rational((n+1)*(n+6), 10)
    c0 = 1 + 3*s
    A = c0**2*t**2 - (132*s**2 + 122*s + 26)*t + 388*s**2 + 436*s + 120
    Bq = c0**2*t**2 - (78*s**2 + 68*s + 14)*t + 100*s**2 + 100*s + 24
    roots = sorted([0.0] + [float(r) for r in sp.Poly(A, t).nroots(n=20)] + [float(r) for r in sp.Poly(Bq, t).nroots(n=20)])
    dr = sorted(B.dr_block(n+3, float(s)))
    err = max(abs(a-b) for a, b in zip(roots, dr))
    worst = max(worst, err)
    print('n = %d  s = %-6s exterior indicial t:' % (n, s), np.array2string(np.array(roots), precision=9),
          '\n                 (B.58)/(4+12X)     :', np.array2string(np.array(dr), precision=9), '  max diff %.1e' % err)
    pos = [(-1 + np.sqrt(1 + 4*r))/2 for r in roots if r > 1e-9]
    print('                 positive exponents p:', np.array2string(np.array(pos), precision=6))
assert worst < 1e-9
print('PASS: the exterior calculation and the near-horizon spectrum give the same exponents (worst %.1e)' % worst)

# ---------------------------------------------------------------- context for the bound on Kerr itself
print()
print('Lowest (B.58) eigenvalue by harmonic on equal-spin extremal Kerr-AdS5 (X = r_+^2/l^2):')
for X in (0.2, 3/7, 0.5, 5/9, 0.6, 1.0, 1.3680445027, 1.4, 1.4066655960, 11/7, 1.7, 1.943, 2.5):
    print('  X = %.4f  ' % X + '  '.join('kappa=%d: %+.5f' % (k, B.dr_block(k, X)[0]) for k in (2, 3, 4, 5)))
grid = np.linspace(1.5, 2.0, 5001)
low = np.array([B.dr_block(3, X)[0] for X in grid])
print('kappa = 3: minimum %.6f at X = %.4f; below -1/4 for %.4f < X < %.4f'
      % (low.min(), grid[low.argmin()], grid[low < -0.25].min(), grid[low < -0.25].max()))
