"""Mean radius of the limiting stable curve (NEAR_EXTREMAL_LIMIT (1)) seen from the limiting centre (mu,nu)=(-5,0)."""
import math
import numpy as np
from scipy.optimize import brentq
C0 = math.sqrt(30)/math.pi
def F(mu, nu):           # >0 inside the oval
    return -mu*math.sqrt(max(1 + 2*mu/15, 0.0)) - C0*nu*nu
Rs = []
for k in range(3600):
    a = 2*math.pi*(k + 0.5)/3600
    f = lambda r: F(-5 + r*math.cos(a), r*math.sin(a))
    hi = 1e-3
    while f(hi) > 0 and -5 + hi*math.cos(a) > -7.5 and -5 + hi*math.cos(a) < 0:
        hi *= 1.05
    # step back into a bracket
    lo = hi/1.05
    hi = min(hi, *( [(-7.5 + 5)/math.cos(a) - 1e-12] if math.cos(a) < 0 else []), *( [5/math.cos(a) - 1e-12] if math.cos(a) > 0 else []))
    try:
        r = brentq(f, lo, hi) if f(hi) < 0 else hi
    except ValueError:
        r = hi
    Rs.append(r)
Rs = np.array(Rs)
print("limit oval from (-5,0): mean R = %.4f, min R = %.4f, max R = %.4f; R along +mu %.3f, -mu %.3f, nu %.3f"
      % (Rs.mean(), Rs.min(), Rs.max(), Rs[0], Rs[1800], Rs[900]))
