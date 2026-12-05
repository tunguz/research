"""Box count needed by the heteroclinic 2-cycle design as a function of energy.

Calibrated at E0 = 0.0460527475 on the archived 113-bit data:
  mu0 (saddle exponent per return), C_j (flight constants), amp (splitting amplitude, action units),
  d ln(amp)/dE = 1197 measured across the archived energies.
Splitting law: amp = B * mu**beta * exp(-pi^2/mu)  (Lazutkin form; beta fitted to the measured derivative).
"""
import sys
from pathlib import Path
HERE = Path(__file__).resolve().parent
SEARCH = HERE.parent / 'hh30-search'
sys.path.insert(0, str(HERE)); sys.path.insert(0, str(SEARCH / 'search'))
import sys
import numpy as np
from hh import Map
E0 = 0.0460527475; mu0 = 0.2752548229; dmu = 9.452
lnCA0 = np.array([29.6929533528, 28.5919340776]); dlnC = np.array([50.75, 12.94]); dlnamp = 1197.0
n0 = np.array([101, 98])
beta = (dlnamp - np.pi**2 * dmu / mu0**2) * mu0 / dmu
const = n0 * mu0 - lnCA0
print(f'beta = {beta:.3f}; pi^2*mu\'/mu^2 = {np.pi**2*dmu/mu0**2:.1f} vs measured d ln amp/dE = {dlnamp}')

def fixed_points(E):
    P = Map(E); pts = []
    r = np.sqrt(2 * E)
    for y in np.linspace(-1, 1, 15) * r:
        for q in np.linspace(-1, 1, 15) * r:
            if 2 * E - y * y - q * q + 2 * y**3 / 3 < 1e-4 * E: continue
            try: z = P.fixed([y, q])
            except Exception: z = None
            if z is not None and all(np.linalg.norm(z - w) > 1e-6 for w in pts): pts.append(z)
    out = []
    for z in pts:
        _, J = P(z, True); tr = np.trace(J)
        if tr > 2: out.append(('saddle', z, float(np.log((tr + np.sqrt(tr * tr - 4)) / 2))))
        else: out.append(('center', z, float(np.arccos(np.clip(tr / 2, -1, 1)) / (2 * np.pi))))
    return out

print('\n   E      mu(saddle)  ln(amp)   n0     n1    boxes   max centre rot.no (=> shortest resonant period)')
table = {}
for E in [0.060, 0.056, 0.052, 0.050, 0.048, 0.047, E0, 0.0455, 0.045, 0.044, 0.042, 0.040, 1/28, 1/35, 0.025, 0.020]:
    fp = fixed_points(E)
    mus = sorted(m for k, z, m in fp if k == 'saddle'); rots = sorted(m for k, z, m in fp if k == 'center')
    mu = mus[-1] if mus else float('nan')
    lnamp = -32.635208 - np.pi**2 * (1 / mu - 1 / mu0) + beta * np.log(mu / mu0)
    lnCA = lnCA0 + dlnC * (E - E0) - (lnamp + 32.635208)
    n = (lnCA + const) / mu
    table[E] = n.sum()
    print(f'{E:.5f}  {mu:.5f} ({len(mus)})  {lnamp:8.2f}  {n[0]:6.1f} {n[1]:6.1f}  {n.sum() + 1:6.0f}   rot={max(rots) if rots else float("nan"):.4f} ({len(rots)} centres)  1/rot={1/max(rots) if rots else float("nan"):.1f}')
Es = np.array(sorted(table)); Ns = np.array([table[e] for e in Es])
print('\nlowest energy reachable for a given box cap (interpolated):')
for cap in [200, 250, 300, 326, 400, 500, 750, 1000]:
    print(f'  cap {cap:5d}: E ~ {np.interp(-(cap - 1), -Ns[::-1], Es[::-1]):.4f}' if Ns.min() <= cap - 1 <= Ns.max() else f'  cap {cap:5d}: outside table')
