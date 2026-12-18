"""Kerr (affine resonance) vertices of the bottom of each upper part at finite n.  FLOATING POINT.
E_n(t): Rayleigh-Ritz for H_t w = -(B^4 w')'/B^3 - (14/3) B'' w in L^2(B^3 dx), B = (1-x^2)(1-t x)
(BIFURCATION.md section 1), Legendre basis of degree <= N, Gauss-Legendre quadrature exact for the integrands.
Resonance curve: b(t) = 10/(3 E_n(t)), m = (1-b)/3, a = b t, K = K_hom(m)(1 - a^2/m^2)(1 - a^2/(1-m)^2).
dtau(t) = -log(K(t)/K_n)/b_n^2.  The bottom of the upper part (depth 1e-2) is tau_bot from the depth-experiments
README (Experiment 2 table); dtau_bot = tau_bot - tau_n.  Also prints the large-n formula of kerr_vertex.py.
Run: python3 kerr_exact.py > kerr_exact.txt"""
import math
import numpy as np
from numpy.polynomial import legendre as Lg
from scipy.linalg import eigh
from scipy.optimize import brentq
from scipy.integrate import quad

N = 60
xq, wq = Lg.leggauss(N + 20)
V = np.array([Lg.legval(xq, np.eye(N + 1)[k]) for k in range(N + 1)])           # P_k(x_q)
dV = np.array([Lg.legval(xq, Lg.legder(np.eye(N + 1)[k])) for k in range(N + 1)])


def E(n, t):
    B = (1 - xq**2)*(1 - t*xq)
    Bpp = -2 + 6*t*xq
    S = (dV*(B**4*wq)) @ dV.T - (14/3)*(V*(B**3*Bpp*wq)) @ V.T
    M = (V*(B**3*wq)) @ V.T
    return eigh(S, M, eigvals_only=True)[n]


def Khom(m):
    return 8*m**3*(1 - m)**2*(1 - 2*m)


def dtau(n, t):
    l = n + 3
    bn = 10/(3*l*(l + 1) - 8)
    Kn = Khom((1 - bn)/3)
    b = 10/(3*E(n, t))
    m = (1 - b)/3
    a = b*t
    if b >= 1/(1 + 3*abs(t)):
        return float('inf')
    K = Khom(m)*(1 - a*a/m/m)*(1 - a*a/(1 - m)**2)
    return -math.log(K/Kn)/bn**2


def L(t):
    return quad(lambda th: 1/math.sqrt(1 - t*math.sin(th)), -math.pi/2, math.pi/2)[0]


def dtau_inf(t):
    r = (L(t)/math.pi)**4
    return 15/4*(r - 1) + 45/4*t*t*r


assert abs(E(4, 0.0) - (4*11 + 28/3)) < 1e-9
tau_bot = {4: 60.7, 5: 52.5, 6: 47.0, 7: 42.9, 8: 39.9, 9: 37.4, 10: 35.4, 11: 33.8, 12: 32.4}
print("# n  tau_n  dtau_bot  t_vertex(exact E_n)  t_vertex(large-n formula)  E_n(0) check; admissible end t_n > 0.999 for all n here (E_n(0.999) > 10(1+3t)/3)")
for n, tb in tau_bot.items():
    l = n + 3
    bn = 10/(3*l*(l + 1) - 8)
    taun = math.log((32/729)/Khom((1 - bn)/3))/bn**2
    D = tb - taun
    # admissible end: E_n(t) = 10(1+3t)/3
    assert E(n, 0.999) > 10*(1 + 3*0.999)/3
    te = brentq(lambda t: dtau(n, t) - D, 1e-6, 0.999)
    ti = brentq(lambda t: dtau_inf(t) - D, 1e-6, 0.99999)
    print("%2d  %.4f  %.2f  %.4f  %.4f  %.1e" % (n, taun, D, te, ti, E(n, 0) - (n*(n + 7) + 28/3)), flush=True)
