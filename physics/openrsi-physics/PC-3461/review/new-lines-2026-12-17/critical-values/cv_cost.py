"""Box counts for a certified critical-value test, against the radial test S(K).  FLOATING POINT estimate.

Model (per level K, ray data of the radial-phase study, uniform rays only, polar boxes in (alpha, rho)):
  * value test  : the box passes if  Theta_box +- W (D_rho w_rho + D_alpha w_alpha)/2  contains no integer
                  (D = largest |first derivative| over the box samples; Theta_box at the sample nearest the
                  centre).  Needs an enclosure of Theta only (a C^1-validated shot over a box of initial data).
  * gradient test: the box passes if the enclosure of dTheta/drho, or of dTheta/dalpha, excludes 0:
                  min |d_rho Theta| > W (D_rr w_rho + D_ra w_alpha)/2 with constant sign, or the same for
                  d_alpha.  Needs an enclosure of the gradient (a C^2-validated shot).
  * critical-value certificate (CV): value test first, gradient test if it fails, else split in four.
  * S(K): the radial-derivative test on every box (as in the radial-phase study, section 6), else split.
The region is rho in [RHO0, 1 - DEEP] (bulk plus the near-curve band down to depth DEEP in rho); the centre
(rho < RHO0) and the deep end are analytic in both approaches.  Boxes smaller than MINW are counted as
'unresolved' (they mark the places where a local argument is needed).

Run: python cv_cost.py RAYS F [W] [DEEP]   (RAYS: folder with rays_K*_c_f<F>.npz)
"""
import glob
import math
import sys

import numpy as np

RAYS = sys.argv[1]
F = float(sys.argv[2])
W = float(sys.argv[3]) if len(sys.argv) > 3 else 4.0
DEEP = float(sys.argv[4]) if len(sys.argv) > 4 else 1e-3
RHO0 = 0.05
MINW = 1e-7


def load(fn):
    d = dict(np.load(fn))
    sel = d['tag'] == 0
    ang = np.mod(d['ang'][sel], 2*math.pi)
    o = np.argsort(ang)
    rows = d['rows'][sel][o]
    ang = ang[o]
    N = len(ang)
    rho = np.nanmax(rows[:, :, 0], axis=0)
    R = d['R'][sel][o]
    T = rows[:, :, 2]
    Dr = rows[:, :, 3]*R[:, None]          # dTheta/drho
    Drr = rows[:, :, 5]*R[:, None]**2      # d2Theta/drho2
    da = 2*math.pi/N
    Ta = (np.roll(T, -1, 0) - np.roll(T, 1, 0))/(2*da)                     # dTheta/dalpha at fixed rho
    Taa = (np.roll(T, -1, 0) + np.roll(T, 1, 0) - 2*T)/da**2
    Tra = (np.roll(Dr, -1, 0) - np.roll(Dr, 1, 0))/(2*da)
    return dict(K=float(d['K']), ang=ang, rho=rho, T=T, Dr=Dr, Drr=Drr, Ta=Ta, Taa=Taa, Tra=Tra, N=N,
                Tc=float(d['Tc']), gam=float(d['gam']))


def count(L, mode):
    N, rho = L['N'], L['rho']
    ok = np.isfinite(rho)
    rho_max = 1 - DEEP
    stats = dict(value=0, grad=0, unres=0, area_grad=0.0)
    # initial boxes: N/8 angular sectors x rho cells between consecutive "decades"
    edges = [RHO0, 0.25, 0.5, 0.75, 0.9]
    x = 0.9
    while 1 - x > DEEP*1.0001:
        x = 1 - (1 - x)/math.sqrt(10)
        edges.append(min(x, rho_max))
    edges = sorted(set(edges))
    stack = []
    nsec = max(8, N//8)
    for j in range(nsec):
        a0, a1 = 2*math.pi*j/nsec, 2*math.pi*(j + 1)/nsec
        for k in range(len(edges) - 1):
            stack.append((a0, a1, edges[k], edges[k + 1]))
    da = 2*math.pi/N
    while stack:
        a0, a1, r0, r1 = stack.pop()
        wa, wr = a1 - a0, r1 - r0
        # samples in or nearest to the box
        i0 = int(math.floor(a0/da)) - 0
        i1 = int(math.ceil(a1/da))
        ii = np.arange(i0, i1 + 1) % N
        kk = np.where((rho >= r0) & (rho <= r1))[0]
        if len(kk) == 0:
            kc = int(np.nanargmin(np.abs(rho - 0.5*(r0 + r1))))
            kk = np.array([kc])
        else:
            kk = np.concatenate([[max(kk[0] - 1, 0)], kk, [min(kk[-1] + 1, len(rho) - 1)]])
        sub = np.ix_(ii, kk)
        T = L['T'][sub]
        if not np.all(np.isfinite(T)):
            stats['unres'] += 1
            continue
        Dr = np.nanmax(np.abs(L['Dr'][sub]))
        Da = np.nanmax(np.abs(L['Ta'][sub]))
        ic = int(round(0.5*(a0 + a1)/da)) % N
        kc = int(np.nanargmin(np.abs(rho - 0.5*(r0 + r1))))
        Tcen = L['T'][ic, kc]
        if not np.isfinite(Tcen):
            Tcen = float(np.median(T))
        hv = W*(Dr*wr + Da*wa)/2
        if not np.isfinite(hv):
            stats['unres'] += 1
            continue
        if mode == 'cv':
            lo, hi = Tcen - hv, Tcen + hv
            if math.floor(hi) < lo or (math.floor(hi) < 1):      # no integer >= 1 in [lo, hi]
                stats['value'] += 1
                continue
        # gradient test (radial component, else angular)
        dr = L['Dr'][sub]
        Drr = np.nanmax(np.abs(L['Drr'][sub]))
        Dra = np.nanmax(np.abs(L['Tra'][sub]))
        rad_ok = (np.all(dr > 0) or np.all(dr < 0)) and np.abs(dr).min() > W*(Drr*wr + Dra*wa)/2
        if mode == 's':
            # S(K) needs d_rho Theta > 0 where Theta > Theta_c: boxes entirely below Theta_c are exempt
            if np.nanmax(T) + hv < L['Tc']:
                stats['value'] += 1
                continue
            if rad_ok and np.all(dr > 0):
                stats['grad'] += 1
                stats['area_grad'] += wa*wr
                continue
        else:
            ta = L['Ta'][sub]
            Daa = np.nanmax(np.abs(L['Taa'][sub]))
            ang_ok = (np.all(ta > 0) or np.all(ta < 0)) and np.abs(ta).min() > W*(Dra*wr + Daa*wa)/2
            if rad_ok or ang_ok:
                stats['grad'] += 1
                stats['area_grad'] += wa*wr
                continue
        # no information below the sample grid: a box narrower than the ray spacing and than the local
        # radial sample spacing is counted as unresolved (grid-limited)
        kk2 = np.where((rho >= r0) & (rho <= r1))[0]
        if wa < da and len(kk2) <= 1:
            stats['unres'] += 1
            continue
        am, rm = 0.5*(a0 + a1), 0.5*(r0 + r1)
        stack += [(a0, am, r0, rm), (am, a1, r0, rm), (a0, am, rm, r1), (am, a1, rm, r1)]
    return stats


def main():
    files = sorted(glob.glob('%s/rays_K*_c_f%.2f.npz' % (RAYS, F)), key=lambda s: float(s.split('_K')[1].split('_')[0]))
    print('# W=%g, region rho in [%.2f, 1-%g]; FLOATING POINT estimate; f=%.2f' % (W, RHO0, DEEP, F))
    print('# columns: K, gamma | CV: value boxes, gradient boxes, unresolved | S(K): exempt (below Theta_c), '
          'gradient boxes, unresolved | share of CV boxes needing the gradient')
    tot = np.zeros(6)
    for fn in files:
        L = load(fn)
        cv = count(L, 'cv')
        s = count(L, 's')
        sh = cv['grad']/max(1, cv['grad'] + cv['value'])
        sys.stdout.flush()
        print('K=%-12.10g gam=%.3f | CV value %6d grad %6d unres %4d | S value %6d grad %6d unres %4d | grad share %.2f'
              % (L['K'], L['gam'], cv['value'], cv['grad'], cv['unres'], s['value'], s['grad'], s['unres'], sh))
        tot += [cv['value'], cv['grad'], cv['unres'], s['value'], s['grad'], s['unres']]
    print('total | CV value %d grad %d unres %d | S value %d grad %d unres %d' % tuple(tot))


if __name__ == '__main__':
    main()
