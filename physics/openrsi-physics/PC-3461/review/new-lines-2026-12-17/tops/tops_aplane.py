"""Order tops, part 3: sizes in the scaled axis plane and in depth.  FLOATING POINT (double precision on exact seed data).

Inputs: the seed data of tops_seed.py (npy), the mean radii of tops_rbar.txt, rp_centre_f0.50.txt (for the dip
offset |H^-1 g| of the radial phase), and the certified M_n of PROJECT/odd_maxima.csv.

For each resonance n it prints
  * the Jacobian of the phase-chart coordinates (s, Z) of PHASE_CHART.md into the scaled offset Y from c(K):
    G - m = m b (sqrt3 s x + sqrt(2l+1) Z P_l(x)) at first order, i.e. u = m b sqrt3 s (tilt), eta = m b sqrt(2l+1) Z;
  * the largest scaled offset of the proved chart balls |(s,Z)| < R (R = 0.005: PHASE_CHART, n >= 197;
    R = 0.019: ODD_EXTEND, 13 <= n <= 196), divided by Rbar(K_n);
  * the scaled level range dtau = 16.21 R^2 reached by such a ball on the reflection-fixed line;
  * for odd n: the peak offset (from the sheet: Y_Z Z*, Z* = A_1/(2|Gamma_ZZ|)) and the radial phase's |H^-1 g|,
    both over Rbar, and the window dtau_w = log(M_n/K_n)/b^2;
  * for even n: the semi-axes of the order-n ellipse at dtau, sqrt(2 K_n b^2 dtau / mu_i), mu_i the eigenvalues of
    -D^2 kappa_n, over Rbar, at dtau = 1e-5, 5.8e-3, 1;
  * the depth eps_n(K) = exp(-(n+1) pi gamma/omega) at K = K_n exp(-b^2 dtau) for dtau = 0, 1e-5, 5.8e-3, 1, 4, 13.5.
Run: python3 tops_aplane.py SEED.npy RBAR.txt ODD_MAXIMA.csv > tops_aplane.txt
"""
import math
import sys

import numpy as np

seed = np.load(sys.argv[1], allow_pickle=True)
rbar = {}
for line in open(sys.argv[2]):
    if not line.startswith('#'):
        f = line.split()
        rbar[int(f[0])] = float(f[3])
Mn = {}
for line in open(sys.argv[3]):
    if line[0].isdigit():
        f = line.split(',')
        Mn[int(f[0])] = 0.5*(float(f[2]) + float(f[3]))


def Kof(m):
    return 8*m**3*(1 - m)**2*(1 - 2*m)


def upper_root(K):
    lo, hi = 1/3, 0.5
    for _ in range(200):
        mid = 0.5*(lo + hi)
        if Kof(mid) > K:
            lo = mid
        else:
            hi = mid
    return 0.5*(lo + hi)


def depth(n, K):
    m = upper_root(K)
    g = math.sqrt(3*m - 1)
    om = 0.5*math.sqrt(25 - 35*m)
    return math.exp(-(n + 1)*math.pi*g/om)


print("# Scaled axis plane (hand-over frame) and depth near the seeds. FLOATING POINT. Rbar from tops_rbar.txt.")
for d in seed:
    n = d['n']
    l = n + 3
    lam = l*(l + 1)
    b = 10/(3*lam - 8)
    m = (1 - b)/3
    Kn = d['Kn']
    Rb = rbar.get(n, float('nan'))
    # Jacobian (s, Z) -> Y
    Ys = d['Yt']*m*b*math.sqrt(3)
    if n % 2:
        # transverse tangent g1 = z + a P_l per unit eps: Y_eps; per unit Z: eps = m b sqrt(2l+1) Z / a
        import sympy as sp
        x = sp.Symbol('x')
        p3m1 = float(sp.legendre(l, x).diff(x, 3).subs(x, -1))
        a = m/p3m1
        YZ = d['Ye']*m*b*math.sqrt(2*l + 1)/a
    else:
        YZ = None
    if YZ is None:
        # even: Y_eta per unit eta (coefficient of P_l) is the second column of M; recover from H and D2k is not
        # possible, so recompute from the sheet formulas: delta G = -1, delta P = b lam - 2(1 - 2m) (l odd)
        mm = m
        P0 = 2*mm*(1 - mm)
        J = np.array([[0.0, d['gam']**1.5], [d['gam']**2, -2*d['gam']**1.5]])
        Yeta = np.linalg.solve(J, np.array([-1/mm, (b*lam - 2*(1 - 2*mm))/P0]))
        YZ = Yeta*m*b*math.sqrt(2*l + 1)
    JsZ = np.column_stack([Ys, YZ])
    smax = np.linalg.svd(JsZ, compute_uv=False)[0]
    line = (f"n={n:2d} gam={d['gam']:.4f} Rbar={Rb:.4f} |Y_s|={np.linalg.norm(Ys):.3f} |Y_Z|={np.linalg.norm(YZ):.3f} "
            f"| chart R=.005: {0.005*smax/Rb:.4f} Rbar, R=.019: {0.019*smax/Rb:.4f} Rbar (dtau {16.21*0.005**2:.1e}, "
            f"{16.21*0.019**2:.1e})")
    if n % 2:
        A1 = None
        # Z* from the sheet: Gamma = A_1 Z + Gamma_ZZ Z^2, A_1 from K_eps; Gamma_ZZ ~ -16.2 (tops_series)
        # dK/dZ = K_eps * d eps/dZ ; Gamma = log(K/K_n)/b^2
        dKdZ = d['Ke']*m*b*math.sqrt(2*l + 1)/a
        A1 = dKdZ/(Kn*b*b)
        Zs = A1/(2*16.3)
        off_sheet = np.linalg.norm(YZ)*Zs
        win = math.log(Mn[n]/Kn)/b**2 if n in Mn else float('nan')
        line += f"\n      odd: A_1={A1:.5f} Z*={Zs:.3e} peak offset {off_sheet/Rb:.2e} Rbar; window dtau_w={win:.3e}"
    else:
        mu = np.linalg.eigvalsh(-d['D2k'])
        axes = {dt: np.sqrt(2*Kn*b*b*dt/mu)/Rb for dt in (1e-5, 5.8e-3, 1.0)}
        line += ("\n      even: ellipse semi-axes / Rbar at dtau=1e-5: (%.2e, %.2e); 5.8e-3: (%.3f, %.3f); 1: (%.3f, %.3f) "
                 "[quadratic model]" % (*axes[1e-5], *axes[5.8e-3], *axes[1.0]))
    deps = ' '.join('%g:%.2e' % (dt, depth(n, Kn*math.exp(-b*b*dt))) for dt in (0, 1e-5, 5.8e-3, 1, 4, 13.5))
    line += f"\n      depth eps_n at dtau = {deps}"
    print(line, flush=True)
