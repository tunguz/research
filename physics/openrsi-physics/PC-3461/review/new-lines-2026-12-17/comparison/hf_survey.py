"""Survey of the matched variation of the Liouville potential along rays from c(K). FLOATING POINT.

For one level K: rays (60 uniform + 4 clustered on the A_dbl direction, angles and stable-curve distances R taken
from the radial-phase ray file of that level), 49 samples per ray (4 inside the dip zone rho/R < 0.1, 34 linear in
0.12-0.95, 11 log-spaced in depth 10^-1.5 ... 10^-6.5). At each sample: Theta (radial-phase phase, f = 1/2),
the matched variation calV for every time variable of hf_core.TIMES, split into the zones r > 3 (left end),
|r| <= 3 (core), r < -3 (right end), the boundary coefficient, the two Robin eigenvalues next to 0 with their
Hellmann-Feynman integrals (times sL and dil) and, on every 4th sample, the finite-difference derivative.

Run:  HF_LIB=SCRATCH/libhfshoot.so python3 hf_survey.py RAYFILE K OUTFILE [procs]
"""
import math
import os
import pickle
import sys
import time
from multiprocessing import Pool

import numpy as np

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import hf_lib as H        # noqa: E402
import hf_core as HC      # noqa: E402
import rp_lib as L        # noqa: E402

RHO = np.concatenate([[0.01, 0.03, 0.06, 0.09], np.linspace(0.12, 0.95, 34), 1 - 10**(-np.arange(1.5, 7.0, 0.5))])
PROFILE_RAYS = (0, 15, 30, 45)


def zone_stats(cv, r, s):
    out = {}
    for z, mask in (('L', r > 3), ('C', np.abs(r) <= 3), ('R', r < -3)):
        if not mask.any():
            out[z] = (0.0, np.nan, np.nan, np.nan, np.nan, np.nan)
            continue
        c = cv[mask]
        mx = np.max(np.abs(c))
        neg = c < -1e-6*mx
        pos_int = np.sum(np.maximum(c, 0))
        neg_int = -np.sum(np.minimum(c, 0))
        j = np.argmin(c)
        out[z] = (float(neg.mean()), float(c.min()), float(c.max()), float(neg_int/pos_int) if pos_int > 0 else np.inf,
                  float(s[mask][j]), float(r[mask][j]))
    return out


def ray_job(args):
    K, ang, R, iray, Nc = args
    L._lib = H.lib()
    fr = L.Frame(K)
    e = np.array([math.cos(ang), math.sin(ang)])
    dA = fr.dirA(e)
    base = (float(fr.Ac[0]), float(fr.Ac[1]))
    pts = []
    profiles = []
    for k, rr in enumerate(RHO):
        rho = rr*R
        h = 1e-4*min(rho, R - rho, 0.05*R)
        o = H.shot(base, (rho*dA[0], rho*dA[1]), K)
        if not (o[0] == -1 and o[1] == 1):
            pts.append(dict(k=k, rr=rr, ok=False))
            continue
        Th, I0 = float(o[4]), float(o[2])
        n0 = int(math.floor(I0))
        ns = [n for n in (n0 - 1, n0) if n >= max(Nc, 0)]
        try:
            res = HC.variation(K, base, dA, rho, h, ns=ns, want_fd=(k % 4 == 0), times_hf=('sL', 'dil'))
        except Exception as ex:          # noqa: BLE001
            pts.append(dict(k=k, rr=rr, ok=False, err=repr(ex)))
            continue
        if res is None:
            pts.append(dict(k=k, rr=rr, ok=False))
            continue
        s, r = res['s'], res['r']
        p = dict(k=k, rr=rr, ok=True, Theta=Th, I0=I0, S=res['S'], dS=res['dS'], dbeta=res['dbeta'],
                 beta=res['beta'], Vpos_frac=float(np.mean(res['V'] > 0)), mindist=float(np.min(res['dist'])),
                 rmono=bool(np.all(res['rprime'] < 0)), z={}, bd={}, eig={})
        for name, per in res['times'].items():
            if per is None:
                p['z'][name] = None
                continue
            cv = per[0]['calV']
            p['z'][name] = zone_stats(cv, r, s)
            p['bd'][name] = per[0]['bd']
        for n, ed in res['eigs'].items():
            Y2 = ed['Y']**2
            nY = H.simpson(Y2, 0.01)
            q = dict(lam=ed['lam'], fd=ed.get('fd', np.nan), YS2=ed['YS2'],
                     hf={nm: (v['dlam'], v['Ineg'], v['Ipos'], v['bd']) for nm, v in ed['hf'].items()}, mass={})
            for name, per in res['times'].items():
                if per is None:
                    continue
                cv = per[0]['calV']
                mneg = H.simpson(np.where(cv < 0, Y2, 0.0), 0.01)/nY
                wneg = -H.simpson(np.minimum(cv, 0)*Y2, 0.01)
                wpos = H.simpson(np.maximum(cv, 0)*Y2, 0.01)
                core = np.abs(r) <= 3
                mcore = H.simpson(np.where(core, Y2, 0.0), 0.01)/nY
                q['mass'][name] = (mneg, wneg/wpos if wpos > 0 else np.inf, mcore)
            p['eig'][n] = q
        # the shot's own (lambda = 0, left-regular) mode as weight: J = int dV|_s Y^2 + Y(S)^2 [(V(S) + mu^2) dS + dbeta]
        # is, up to a positive factor, the radial derivative of the cut phase at every level (README section 2.4)
        try:
            D0 = H.Dense(base, (rho*dA[0], rho*dA[1]), K)
            Yo, YoS, YoSp, _ = H.eigfun(D0, 0.0)
            j0 = res['s'][0]
            jj = int(round((j0 - D0.s[0])/0.01))
            Yo = Yo[jj:jj + len(s)]
            nYo = H.simpson(Yo**2, 0.01)
            mu = YoSp/YoS
            cvL = res['times']['sL'][0]['calV']
            bulk = H.simpson(cvL*Yo**2, 0.01)/nYo
            bdo = YoS**2*((HC.VS_of(D0) + mu**2)*res['dS'] + res['dbeta'])/nYo
            p['own'] = (bulk, bdo, mu, float(H.simpson(np.where(cvL < 0, Yo**2, 0.0), 0.01)/nYo))
        except Exception as ex:          # noqa: BLE001
            p['own'] = None
        if iray in PROFILE_RAYS and k % 6 == 0:
            prof = dict(k=k, rr=rr, s=s.astype(np.float32), r=r.astype(np.float32), V=res['V'].astype(np.float32),
                        cv={nm: per[0]['calV'].astype(np.float32) for nm, per in res['times'].items() if per},
                        Y={n: ed['Y'].astype(np.float32) for n, ed in res['eigs'].items()})
            profiles.append(prof)
        pts.append(p)
    return dict(iray=iray, ang=ang, R=R, pts=pts, profiles=profiles)


def main():
    rayfile, K, outfile = sys.argv[1], float(sys.argv[2]), sys.argv[3]
    procs = int(sys.argv[4]) if len(sys.argv) > 4 else 2
    d = dict(np.load(rayfile))
    tag, ang, R, okr = d['tag'], d['ang'], d['R'], d['okr']
    uni = np.where((tag == 0) & okr)[0]
    sel = list(uni[::max(1, len(uni)//60)][:60])
    ext = np.where((tag == 1) & okr)[0]
    if len(ext):
        off = np.abs(((ang[ext] - float(d['adbl']) + math.pi) % (2*math.pi)) - math.pi)
        order = np.argsort(off)
        for target in (1e-2, 3e-2, 0.1, 0.25):
            j = ext[order[np.argmin(np.abs(np.log(off[order]/target)))]]
            if j not in sel:
                sel.append(j)
    Tc = float(d['Tc'])
    Nc = int(math.floor(Tc))
    jobs = [(K, float(ang[i]), float(R[i]), ii, Nc) for ii, i in enumerate(sel)]
    t0 = time.time()
    with Pool(procs) as pool:
        out = pool.map(ray_job, jobs, chunksize=1)
    meta = dict(K=K, Tc=Tc, Nc=Nc, adbl=float(d['adbl']), rays=[int(i) for i in sel], tags=[int(tag[i]) for i in sel],
                time=time.time() - t0, RHO=RHO)
    with open(outfile, 'wb') as f:
        pickle.dump(dict(meta=meta, rays=out), f)
    print('K=%g: %d rays, %.0f s' % (K, len(out), time.time() - t0), flush=True)


if __name__ == '__main__':
    main()
