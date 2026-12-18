"""Mean radius Rbar of the return region D(K) seen from c(K), in the scaled frame, at the resonances K_n.
Uses the radial-phase shooter (librpshoot.so in RP_SCRATCH, wrapper rp_lib.py) exactly as rp_rays.py:
R(alpha) = first change of the witness side along the ray, then 50 bisections.  FLOATING POINT.
Run: RP_SCRATCH=... python3 tops_rbar.py NANG n1 n2 ... > tops_rbar.txt"""
import math, sys
import numpy as np
import rp_lib as L
nang = int(sys.argv[1])
print("# n K_n gamma Rbar Rmin Rmax R(+mu) R(-mu) R(+nu) R(-nu)   (scaled units; angles uniform in the scaled plane)")
for n in [int(v) for v in sys.argv[2:]]:
    K = L.K_res(n) if n >= 0 else None
    fr = L.Frame(K)
    base = (float(fr.Ac[0]), float(fr.Ac[1]))
    Rs = []
    for k in range(nang):
        ang = 2*math.pi*k/nang
        dA = fr.dirA(np.array([math.cos(ang), math.sin(ang)]))
        side = lambda r: int(L.shot(base, (r*dA[0], r*dA[1]), K, mode=0)[0])
        step, r_in, r_out = 0.1, 0.0, None
        for j in range(1, 200):
            if side(j*step) != -1:
                r_out = j*step; break
            r_in = j*step
        a, b = r_in, r_out
        for _ in range(50):
            c = 0.5*(a + b)
            if side(c) == -1: a = c
            else: b = c
        Rs.append(a)
    Rs = np.array(Rs)
    q = nang//4
    print("%d %.12f %.5f %.4f %.4f %.4f %.4f %.4f %.4f %.4f" % (n, K, fr.gam, Rs.mean(), Rs.min(), Rs.max(),
          Rs[0], Rs[2*q], Rs[q], Rs[3*q]), flush=True)
