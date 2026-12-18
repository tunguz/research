"""Large-n limits of the quadratic form of K on the tangent plane at even seeds (FLOATING POINT of exact rationals).
K - K_n = c2 u^2 + c1 u eta + c0 eta^2 on the tangent g1 = u x + eta P_l (BRANCH_TOPOLOGY even_quadratic).
Predicted limits (README section 3.3): c2/K_n -> -225/16, (2l+1) c0/K_n -> -1440/pi^2 = -9 (2l+1)/(...)*160/pi^2,
c1 -> 0.  Run: python3 tops_evenlim.py n1 n2 ... > tops_evenlim.txt"""
import math, sys
import tops_seed as S
print("# n  c2/K_n (limit %.6f)  (2l+1) c0/K_n (limit %.6f)  c1/K_n" % (-225/16, -1440/math.pi**2))
for n in [int(v) for v in sys.argv[1:]]:
    l, lam, b, m = S.seed_constants(n)
    Kn = float(8*m**3*(1 - m)**2*(1 - 2*m))
    s = S.even_sheet(n)
    print("%3d  %.6f  %.6f  %+.3e" % (n, float(s['c2'])/Kn, (2*l + 1)*float(s['c0'])/Kn, float(s['c1'])/Kn), flush=True)
