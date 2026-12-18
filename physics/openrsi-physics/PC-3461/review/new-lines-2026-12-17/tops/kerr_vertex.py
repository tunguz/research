"""Large-n limit of the Kerr (affine resonance) vertices of the order-n fiber at scaled level dtau = tau - tau_n.
WKB: E_n(t) ~ (n pi / L(t))^2, L(t) = int_{-1}^1 dx / sqrt((1-x^2)(1-tx)); b_n(t)/b_n(0) -> (L/pi)^2;
dtau(t) = (15/4)((L/pi)^4 - 1) + 11.25 t^2 (L/pi)^4 (homogeneous part + the two spin factors).  FLOATING POINT."""
import mpmath as mp
mp.mp.dps = 30
L = lambda t: mp.quad(lambda th: 1/mp.sqrt(1 - t*mp.sin(th)), [-mp.pi/2, mp.pi/2])   # x = sin(th)
def dtau(t):
    r = (L(t)/mp.pi)**4
    return mp.mpf(15)/4*(r - 1) + mp.mpf(45)/4*t**2*r
for t in (0.1, 0.3, 0.5, 0.7, 0.8, 0.9, 0.95, 0.99):
    print("t=%.2f  L/pi=%.5f  dtau=%.4f" % (t, L(t)/mp.pi, dtau(t)))
for D in (1e-5, 5.8e-3, 1, 4, 13.5, 28.6, 57):
    t = mp.findroot(lambda t: dtau(t) - D, (mp.mpf("1e-9"), mp.mpf("0.999")), solver="anderson")
    print("dtau=%-8g Kerr vertex at t=%.4f" % (D, t))
print("quadratic coefficient d dtau/d t^2 at 0:", mp.diff(lambda s: dtau(mp.sqrt(s)), 1e-12))
