"""Order tops, part 4: how far the second-order reduced equation describes an even order set in the axis plane.
FLOATING POINT.

At K = K_n exp(-b^2 dtau) (even n, below the birth) the order-n set is a closed curve around c(K).  Along NANG rays
from c(K) (uniform angles in the scaled plane of the hand-over study) the crossing of the level Theta = n + 1 of the
radial phase is located by bisection with the radial-phase shooter (librpshoot.so in RP_SCRATCH, wrapper rp_lib.py),
and compared with the ellipse of the reduced equation,
    r_pred(e) = sqrt( 2 (K_n - K) / e.(-D^2 kappa_n) e ),
where -D^2 kappa_n is the intrinsic Hessian of the sheet graph from tops_seed.py (exact sheet data).
Reported: median and max of |r/r_pred - 1| over the rays, the largest r/Rbar, and the depth of the level.
Run: RP_SCRATCH=... python3 tops_rays.py SEED.npy NANG n dtau1 dtau2 ... > tops_rays_n<n>.txt
"""
import math
import sys

import numpy as np

import rp_lib as L

seed = {d['n']: d for d in np.load(sys.argv[1], allow_pickle=True)}
nang = int(sys.argv[2])
n = int(sys.argv[3])
dts = [float(v) for v in sys.argv[4:]]
d = seed[n]
l = n + 3
b = 10/(3*l*(l + 1) - 8)
Kn = d['Kn']
Hk = -d['D2k']                      # intrinsic: -D^2 kappa_n in the scaled frame at K_n
print(f"# n={n} K_n={Kn:.12f}; -D^2 kappa eigenvalues {np.linalg.eigvalsh(Hk)}; rays {nang}")
print("# dtau K depth Rbar(K) | median |r/r_pred-1|  max |r/r_pred-1|  max r/Rbar  (rays failed)")
for dt in dts:
    K = Kn*math.exp(-b*b*dt)
    fr = L.Frame(K)
    base = (float(fr.Ac[0]), float(fr.Ac[1]))
    g, om = fr.gam, fr.om
    depth = math.exp(-(n + 1)*math.pi*g/om)
    errs, rs, Rs, fail = [], [], [], 0
    for k in range(nang):
        ang = 2*math.pi*(k + 0.5)/nang
        e = np.array([math.cos(ang), math.sin(ang)])
        dA = fr.dirA(e)
        rp = math.sqrt(2*(Kn - K)/(e @ Hk @ e))

        def th(r):
            o = L.shot(base, (r*dA[0], r*dA[1]), K, mode=1)
            return o[4] if (o[0] == -1 and o[1] == 1) else float('nan')

        side = lambda r: int(L.shot(base, (r*dA[0], r*dA[1]), K, mode=0)[0])
        # stable-curve radius along the ray
        step, r_in, r_out = 0.1, 0.0, None
        for j in range(1, 200):
            if side(j*step) != -1:
                r_out = j*step
                break
            r_in = j*step
        a_, b_ = r_in, r_out
        for _ in range(45):
            c_ = 0.5*(a_ + b_)
            if side(c_) == -1:
                a_ = c_
            else:
                b_ = c_
        R = a_
        Rs.append(R)
        # bracket the level n+1 (Theta increases along rays above Theta_c; FLOATING POINT fact of the radial study)
        lo, hi = 0.0, min(0.5*rp, 0.999*R)
        ok = False
        for _ in range(200):
            v = th(hi)
            if np.isfinite(v) and v > n + 1:
                ok = True
                break
            lo, hi = hi, min(hi*1.3, lo + 0.5*(R - lo))
            if R - hi < 1e-12:
                break
        if not ok:
            fail += 1
            continue
        for _ in range(60):
            mid = 0.5*(lo + hi)
            v = th(mid)
            if np.isfinite(v) and v > n + 1:
                hi = mid
            else:
                lo = mid
        r = 0.5*(lo + hi)
        rs.append(r)
        errs.append(abs(r/rp - 1))
    Rbar = float(np.mean(Rs))
    errs = np.array(errs)
    print(f"{dt:g} {K:.12f} {depth:.3e} {Rbar:.4f} | {np.median(errs):.2e} {errs.max():.2e} {max(rs)/Rbar:.4f} ({fail})",
          flush=True)
