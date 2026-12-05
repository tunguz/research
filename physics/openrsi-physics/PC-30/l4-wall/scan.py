"""Sign pattern of G_N(y) = py(H^N(y, 0)) near the symmetric heteroclinic point, both sides."""
import sys
from pathlib import Path
HERE = Path(__file__).resolve().parent
SEARCH = HERE.parent / 'hh30-search'
sys.path.insert(0, str(HERE)); sys.path.insert(0, str(SEARCH / 'search'))
import sys
from lib import *
E = sys.argv[1]; Ns = [int(a) for a in sys.argv[2:]]
Ly = Layer(E)
z = Ly.U + mp.mpf('1e-9') * Ly.u; n = 0
while True:
    z2 = Ly.H(z, 2); n += 1
    if z[1] > 0 and z2[1] < 0 and abs(z2[0] - Ly.U[0]) > 0.02: break
    z = z2
n -= 1
ts = secant(lambda t: Ly.Wu(t, 1, n)[1], mp.mpf('0.3'), mp.mpf('0.6'))
ystar = Ly.Wu(ts, 1, n)[0]
print('E', E, 'y* =', mp.nstr(ystar, 20), 'mu', mp.nstr(Ly.mu, 8))
for N in Ns:
    for side in (-1, 1):
        row = []
        for k in range(-44, -3):
            eps = mp.exp(mp.mpf(k))
            try:
                g = Ly.H(vv(ystar + side * eps, 0), N)[1]
                row.append('+' if g > 0 else '-')
            except ValueError:
                row.append('x')
        print(f'N={N} side={side:+d} ln(eps) from -44 to -4: {"".join(row)}')
