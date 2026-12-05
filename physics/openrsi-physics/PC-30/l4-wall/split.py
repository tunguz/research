"""Direct measurement of the separatrix splitting on the R-symmetric arc U -> L."""
import sys
from pathlib import Path
HERE = Path(__file__).resolve().parent
SEARCH = HERE.parent / 'hh30-search'
sys.path.insert(0, str(HERE)); sys.path.insert(0, str(SEARCH / 'search'))
import sys
from lib import *

def measure(E):
    Ly = Layer(E)
    # number of returns n for the seed (tau = 0) to pass py = 0 on branch +1
    z = Ly.U + mp.mpf('1e-9') * Ly.u; n = 0
    while True:
        z2 = Ly.H(z, 2); n += 1
        if z[1] > 0 and z2[1] < 0 and abs(z2[0] - Ly.U[0]) > 0.02: break
        z = z2
    # choose n so that the crossing phase tau* lies in (0,1) with n-1 returns
    n -= 1
    f = lambda t: Ly.Wu(t, 1, n)[1]
    ts = secant(f, mp.mpf('0.3'), mp.mpf('0.6'))
    zs = Ly.Wu(ts, 1, n)
    print(f'E={E}: mu={mp.nstr(Ly.mu, 12)}  symmetric heteroclinic point at y={mp.nstr(zs[0], 15)}, py={mp.nstr(zs[1], 3)} (n={n}, tau*={mp.nstr(ts, 8)})')
    out = {}
    for d in ('0.125', '0.25', '0.375', '0.5', '-0.25'):
        d = mp.mpf(d)
        zp, dz = Ly.Wu(ts + d, 1, n, jac=True)
        zm = Ly.Wu(ts - d, 1, n)
        out[float(d)] = cross(dz, zm * Rv - zp)
    a1 = out[0.25]
    for d, w in out.items():
        print(f'   w({d:+.3f}) = {mp.nstr(w, 10)}   ratio to w(1/4) = {mp.nstr(w / a1, 8)}   (pure sine: {float(mp.sin(2 * mp.pi * d)):+.6f})')
    amp = abs(a1) / Ly.mu
    print(f'   splitting amplitude (kit units, a1/mu) = {mp.nstr(amp, 10)}   ln = {mp.nstr(mp.log(amp), 8)}   lobe area = {mp.nstr(abs(a1) / mp.pi, 8)}')
    return Ly, amp

if __name__ == '__main__':
    energies = sys.argv[1:] or ['0.0460527475', '0.04']
    for E in energies:
        _, a = measure(E)
        if E == '0.0460527475': print('   archived value at this energy: 6.7097936e-15 (ln = -32.635208)')
        if E == '0.04605276': print('   archived value at this energy: 6.7098940e-15 (trials/p5276-datum.pkl)')
        if E == '0.04': print(f'   model prediction at 0.04: ln amp = -41.34;  measured/predicted = {mp.nstr(a / mp.exp(mp.mpf("-41.34")), 5)}')
