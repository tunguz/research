"""Radius of convergence of the reduced equation on the reflection-fixed line and the scaled level reached there.
Reads the coefficient file of tops_coefs.py.  Root test on even and odd indices separately, Pade [M/M] poles, and
tau - tau_n = -Gamma(0,Z) from partial sums (deg D/2 and D) and from the Pade approximant.  FLOATING POINT.
Run: python3 tops_radius.py COEFS.json [COEFS2.json ...]"""
import json, sys
import mpmath as mp
mp.mp.dps = 60
data = {}
for f in sys.argv[1:]:
    data.update({int(k): v for k, v in json.load(open(f)).items()})
print("# n l D | root test Z-radius (even r, odd r; last 1/3 of indices) | nearest Pade poles (Z) | "
      "tau-tau_n at Z = .25 .5 .75 1.0 1.25 1.5 (Pade; '*' = partial sums D/2 and D differ by > 1e-3 relative)")
for n in sorted(data):
    g = [mp.mpf(s) for s in data[n]]
    D = len(g); l = n + 3; sq = mp.sqrt(2*l + 1)
    ev = [abs(g[r-1])**(-mp.mpf(1)/r)/sq for r in range(2*D//3, D+1) if r % 2 == 0]
    od = [abs(g[r-1])**(-mp.mpf(1)/r)/sq for r in range(2*D//3, D+1) if r % 2 == 1]
    M = (D - 1)//2
    a = [mp.mpf(0)] + g
    p, q = mp.pade(a[:2*M+1], M, M)
    roots = sorted(mp.polyroots(q[::-1], maxsteps=400, extraprec=300), key=abs)
    poles = ' '.join(mp.nstr(z/sq, 4) for z in roots[:3])
    vals = []
    for Z in (0.25, 0.5, 0.75, 1.0, 1.25, 1.5):
        y = Z*sq
        pv = -mp.polyval(p[::-1], y)/mp.polyval(q[::-1], y)
        s1 = -sum(g[i]*y**(i+1) for i in range(D//2)); s2 = -sum(g[i]*y**(i+1) for i in range(D))
        flag = '*' if abs(s2 - s1) > 1e-3*abs(s2) else ''
        vals.append(mp.nstr(pv, 5) + flag)
    print(f"n={n:3d} l={l:3d} D={D:2d} | {mp.nstr(min(ev),4)}-{mp.nstr(max(ev),4)}, {mp.nstr(min(od),4)}-{mp.nstr(max(od),4)} | {poles} | {' '.join(vals)}", flush=True)
