"""Dump the exact Taylor coefficients gamma_r of Gamma(0,y) (odd seeds) as 40-digit decimals, then locate the
nearest singularity by the root test and by Pade approximants.  FLOATING POINT diagnostics.
Run: ODDMAX_DIR=PROJECT python3 tops_coefs.py OUT.json n:D [n:D ...]"""
import json, os, sys
import mpmath as mp
sys.path.insert(0, os.environ.get('ODDMAX_DIR', '.'))
from odd_maximum import coefficients
mp.mp.dps = 60
out = {}
for arg in sys.argv[2:]:
    n, D = (int(v) for v in arg.split(':'))
    g = [mp.mpf(int(c.p))/int(c.q) for c in coefficients(n, D)]
    out[n] = [mp.nstr(v, 40) for v in g]
    l = n + 3
    sq = mp.sqrt(2*l + 1)
    root = [abs(g[r-1])**(-mp.mpf(1)/r)/sq for r in range(D//2, D+1)]
    # Pade [M/M] of Gamma'(y)/gamma_1 ... use the series of Gamma itself (drop constant 0)
    M = (D - 1)//2
    a = [mp.mpf(0)] + g
    try:
        p, q = mp.pade(a[:2*M+1], M, M)
        roots = mp.polyroots(q[::-1], maxsteps=200, extraprec=200)
        roots = sorted(roots, key=lambda z: abs(z))
        rs = ', '.join(mp.nstr(z/sq, 5) for z in roots[:4])
    except Exception as e:
        rs = 'pade failed: %s' % e
    print(f"n={n} D={D}: root test Z-radius over r=D/2..D: min {mp.nstr(min(root),5)} max {mp.nstr(max(root),5)} last {mp.nstr(root[-1],5)};"
          f" Pade[{M}/{M}] poles (Z units): {rs}", flush=True)
json.dump(out, open(sys.argv[1], 'w'))
