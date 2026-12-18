"""Order tops, part 2: the reduced equation on the reflection-fixed line of an odd seed.  FLOATING POINT diagnostics
of exact rational Taylor coefficients.

The coefficients gamma_r of Gamma(0, y) = log(K/K_n)/b^2, y = sqrt(2l+1) Z, are produced by the exact recursion of
PHASE_CHART.md section 7 (function `coefficients` of PROJECT/odd_maximum.py, imported unchanged from the folder
given in ODDMAX_DIR).  For each odd n this script reports
  * gamma_1 against its closed form (B/b) * gaunt * (13 lam - 8)/((lam - 2)(3 lam - 8)) and the large-l limit;
  * gamma_2 (in Z units: (2l+1) gamma_2) against the large-l limit -160/pi^2 (HIGH_ORDERS.md);
  * M_n from the quadratic truncation (the reduced equation at second order) and from the degree-D truncation,
    against the certified enclosures of PROJECT/odd_maxima.csv;
  * a ratio-test estimate of the radius of convergence y_c (and Z_c = y_c/sqrt(2l+1)) with the exponent alpha of
    gamma_r ~ C r^-alpha y_c^-r, and the partial sums of -Gamma(0,y) = tau - tau_n up to the radius.
Run: ODDMAX_DIR=PROJECT python3 tops_series.py ODD_MAXIMA_CSV n:D [n:D ...] > tops_series.txt
"""
import math
import os
import sys

import mpmath as mp

sys.path.insert(0, os.environ.get('ODDMAX_DIR', '.'))
from odd_maximum import coefficients   # noqa: E402
from flint import fmpq                  # noqa: E402

mp.mp.dps = 50


def read_csv(path):
    out = {}
    for line in open(path):
        if line[0].isdigit():
            f = line.strip().split(',')
            out[int(f[0])] = (mp.mpf(f[2]), mp.mpf(f[3]))
    return out


def seed(n):
    l = n + 3
    lam = l*(l + 1)
    b = mp.mpf(10)/(3*lam - 8)
    m = (1 - b)/3
    K = 8*m**3*(1 - m)**2*(1 - 2*m)
    return l, lam, b, K


def poly_max(c, ymax):
    """max over 0 <= y <= ymax of sum_{r>=1} c[r-1] y^r (c real), by dense scan + Newton."""
    f = lambda y: sum(ci*y**(i + 1) for i, ci in enumerate(c))
    df = lambda y: sum((i + 1)*ci*y**i for i, ci in enumerate(c))
    best = max((f(ymax*k/2000), ymax*k/2000) for k in range(2001))
    y = best[1]
    try:
        y = mp.findroot(df, y)
    except Exception:
        pass
    return f(y), y


def main():
    csv = read_csv(sys.argv[1])
    print("# Reduced equation on the reflection-fixed line of odd seeds: Gamma(0,y) = sum gamma_r y^r, y = sqrt(2l+1) Z.")
    print("# Exact rational coefficients (PHASE_CHART.md section 7 recursion, odd_maximum.py); diagnostics FLOATING POINT.")
    for arg in sys.argv[2:]:
        n, D = (int(v) for v in arg.split(':'))
        l, lam, b, Kn = seed(n)
        gam = [fmpq(0)]
        for c in coefficients(n, D):
            gam.append(c)
        g = [mp.mpf(int(c.p))/int(c.q) for c in gam[1:]]          # g[r-1] = gamma_r
        sq = mp.sqrt(2*l + 1)
        # closed form of gamma_1
        Bb = mp.mpf(25*lam)/((lam - 1)*(lam + 4))/b
        gaunt = mp.mpf((2*l + 1)*math.comb(l, l//2)**3)/((3*l + 1)*math.comb(3*l, 3*l//2))
        g1cf = Bb*gaunt*mp.mpf(13*lam - 8)/((lam - 2)*(3*lam - 8))
        A1 = g[0]*sq                      # dGamma/dZ at 0
        G2 = g[1]*(2*l + 1)               # Z^2 coefficient
        lo, hi = csv.get(n, (None, None))
        Mtrue = (lo + hi)/2 if lo is not None else None
        # quadratic reduced equation
        lg2 = b**2*g[0]**2/(4*abs(g[1]))
        M2 = Kn*mp.exp(lg2)
        print(f"\nn={n} l={l} D={D}  K_n={mp.nstr(Kn, 20)}")
        print(f"  gamma_1={mp.nstr(g[0], 15)} closed form={mp.nstr(g1cf, 15)}  A_1=dGamma/dZ={mp.nstr(A1, 10)}"
              f"  l^2.5 A_1={mp.nstr(A1*l**2.5, 8)} (limit 130 sqrt2/(sqrt3 pi)={mp.nstr(130*mp.sqrt(2)/(mp.sqrt(3)*mp.pi), 8)})")
        print(f"  Z^2 coefficient (2l+1)gamma_2={mp.nstr(G2, 10)}  (limit -160/pi^2={mp.nstr(-160/mp.pi**2, 8)})")
        print(f"  quadratic: Z*={mp.nstr(A1/(2*abs(G2)), 8)}  l^9 log(M/K_n)={mp.nstr(lg2*l**9, 10)}  M_n^(2)={mp.nstr(M2, 20)}")
        if Mtrue is not None:
            wtrue = Mtrue - Kn
            print(f"  certified M_n={mp.nstr(Mtrue, 20)}  l^9 log(M_n/K_n)={mp.nstr(mp.log(Mtrue/Kn)*l**9, 10)}"
                  f"  rel. error of the window M-K_n at degree 2: {mp.nstr((M2 - Mtrue)/wtrue, 4)}")
        # ratio test
        rat = [abs(g[r - 1]/g[r]) for r in range(2, D)]          # |gamma_r/gamma_{r+1}|
        signs = ''.join('+' if v > 0 else '-' for v in g[:min(D, 40)])
        # fit log|gamma_r| = a - alpha log r - r log yc on the last third
        rs = list(range(max(3, 2*D//3), D + 1))
        import numpy as np
        X = np.array([[1.0, -math.log(r), -r] for r in rs])
        Y = np.array([float(mp.log(abs(g[r - 1]))) for r in rs])
        coef, *_ = np.linalg.lstsq(X, Y, rcond=None)
        yc = math.exp(coef[2])
        print(f"  signs of gamma_1..: {signs}")
        print(f"  ratio |g_r/g_r+1| at r=D/2, 3D/4, D-1: {mp.nstr(rat[D//2 - 2], 6)}, {mp.nstr(rat[3*D//4 - 2], 6)},"
              f" {mp.nstr(rat[-1], 6)};  fit: y_c={yc:.5f} (Z_c={yc/float(sq):.5f}), alpha={coef[1]:.3f}")
        # M_n from the degree-D truncation, maximized well inside the radius
        val, ystar = poly_max(g, min(yc*0.5, 5*float(A1/(2*abs(G2)))*float(sq) + 1e-12))
        MD = Kn*mp.exp(b**2*val)
        if Mtrue is not None:
            print(f"  degree-{D}: y*={mp.nstr(ystar, 10)} M_n^(D)={mp.nstr(MD, 25)}  (M^(D)-M)/(M-K_n)={mp.nstr((MD - Mtrue)/(Mtrue - Kn), 3)}")
        # partial sums of tau - tau_n = -Gamma along the line
        for frac in (0.1, 0.25, 0.5, 0.75, 0.9, 0.97):
            y = frac*yc
            ps = [-sum(g[i]*y**(i + 1) for i in range(k)) for k in (D//2, D)]
            print(f"    y={y:.4f} (Z={y/float(sq):.4f}, y/y_c={frac}): tau-tau_n partial sums deg {D//2}, {D}: "
                  f"{mp.nstr(ps[0], 8)}, {mp.nstr(ps[1], 8)}")
        sys.stdout.flush()


if __name__ == '__main__':
    main()
