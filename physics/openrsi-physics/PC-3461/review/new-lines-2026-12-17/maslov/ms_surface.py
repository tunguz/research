"""Order-n crossings on the census rays of one level K, refined, with optional local Jacobians.
FLOATING POINT (double precision shooter ms_shoot.cpp).

For every census ray with exactly one crossing of It = n + 1, refine the crossing in w = log(depth) to
|It - n - 1| < 1e-11 (secant/Illinois), keep the full shot output (24 numbers) at the crossing, and, with
jac=1, take central differences of the shot output in three directions of (log g, log p, log K):
along the ray (e), across it (e_perp), and in log K at fixed axis data. Steps are adapted so that It moves
by about 3e-5 per step (linear regime).

Run:  python ms_surface.py CENSUS_DIR OUT_DIR K n1,n2,... jac procs
CENSUS_DIR is the ray census of the counterexample search (K<K>.npz); OUT_DIR receives ms_K<K>_n<n>.npz.
Needs MS_LIB. MS_MINFRAC (default 0.95): least fraction of rays with exactly one crossing.
"""
import math
import os
import pathlib
import sys
from multiprocessing import Pool

import numpy as np

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import ms_lib as M  # noqa: E402

TARGET = 3e-5


def shotA(A, K):
    return M.shot(A[0], A[1], K)


def refine(K, c, th, rho_s, n, d_lo, d_hi, tol=1e-11, maxit=80):
    e = np.array([math.cos(th), math.sin(th)])
    def f(w):
        A = c + (rho_s - math.exp(w))*e
        o = shotA(A, K)
        return (o[3] - (n + 1) if o[1] == 2 else None), o, A
    wa, wb = math.log(d_lo), math.log(d_hi)
    fa, oa, Aa = f(wa); fb, ob, Ab = f(wb)
    if fa is None or fb is None or fa*fb > 0:
        return None
    best = (abs(fa), wa, oa, Aa) if abs(fa) < abs(fb) else (abs(fb), wb, ob, Ab)
    ga, gb = fa, fb
    for it in range(maxit):
        w = wb - gb*(wb - wa)/(gb - ga)
        if not (min(wa, wb) < w < max(wa, wb)):
            w = 0.5*(wa + wb)
        fw, ow, Aw = f(w)
        if fw is None:
            w = 0.5*(wa + wb); fw, ow, Aw = f(w)
            if fw is None:
                return None
        if abs(fw) < best[0]:
            best = (abs(fw), w, ow, Aw)
        if fw*gb < 0:
            wa, ga = wb, gb
            wb, gb = w, fw
        else:
            wb, gb = w, fw
            ga *= 0.5
        if abs(fw) < tol or abs(wa - wb) < 1e-14*max(1.0, abs(wa)):
            break
    slope_w = (gb - ga)/(wb - wa) if wb != wa else float('nan')
    return dict(w=best[1], d=math.exp(best[1]), res=best[0], out=best[2], A=best[3], slope_w=slope_w)


def cdiff(A, K, n, vec, h0):
    """central difference along vec = (dlg, dlp, dlogK) with adaptive step; returns (h, out+, out-)"""
    def at(h):
        Ah = A + h*vec[:2]
        Kh = K*math.exp(h*vec[2])
        return M.shot(Ah[0], Ah[1], Kh)
    h = h0
    o0 = None
    for _ in range(4):
        op = at(h)
        if op[1] != 2:
            h *= 0.1
            continue
        dI = abs(op[3] - (n + 1))
        if 3e-6 < dI < 3e-4:
            break
        h = h*TARGET/max(dI, 1e-13)
    op = at(h); om = at(-h)
    return h, op, om


def ray_job(args):
    K, c, items, jac = args
    res = []
    for (i, th, rho_s, n, d_lo, d_hi) in items:
        r = refine(K, c, th, rho_s, n, d_lo, d_hi)
        if r is None:
            res.append(dict(i=i, n=n, ok=False)); continue
        rec = dict(i=i, n=n, ok=True, th=th, d=r['d'], res=r['res'], A=r['A'], out=r['out'], slope_w=r['slope_w'])
        if jac:
            e = np.array([math.cos(th), math.sin(th), 0.0])
            ep = np.array([-math.sin(th), math.cos(th), 0.0])
            et = np.array([0.0, 0.0, 1.0])
            dIdrho = abs(r['slope_w'])/r['d']
            h0 = TARGET/max(dIdrho, 1e-6)
            J = []
            for v in (e, ep, et):
                h, op, om = cdiff(r['A'], K, n, v, h0)
                J.append((h, op, om))
            rec['jac'] = J
        res.append(rec)
    return res


def main():
    cdir, odir, Ks, orders = pathlib.Path(sys.argv[1]), pathlib.Path(sys.argv[2]), sys.argv[3], sys.argv[4]
    jac = int(sys.argv[5]) if len(sys.argv) > 5 else 1
    procs = int(sys.argv[6]) if len(sys.argv) > 6 else 2
    odir.mkdir(parents=True, exist_ok=True)
    z = dict(np.load(cdir/('K%s.npz' % Ks)))
    K, c = float(z['K']), z['c']
    out, dist = z['out'], z['dist']
    It = np.where(out[:, :, 1] == 2, out[:, :, 3], np.nan)
    for n in [int(x) for x in orders.split(',')]:
        fn = odir/('ms_K%s_n%d.npz' % (Ks, n))
        if fn.exists():
            continue
        items = []
        for i in range(len(z['theta'])):
            if not z['ok'][i]:
                continue
            v = It[i] - (n + 1); g = ~np.isnan(v); vv = v[g]; s = np.sign(vv)
            ch = np.where(s[1:]*s[:-1] < 0)[0]
            if len(ch) != 1:
                continue
            idx = np.where(g)[0]; k0, k1 = idx[ch[0]], idx[ch[0] + 1]
            items.append((i, float(z['theta'][i]), float(z['rho_s'][i]), n, float(dist[i, k1]), float(dist[i, k0])))
        if len(items) < float(os.environ.get('MS_MINFRAC', '0.95'))*len(z['theta']) or not items:
            print('K=%s n=%d: only %d rays with one crossing; skipped' % (Ks, n, len(items)), flush=True)
            continue
        chunks = [(K, c, items[j::procs*4], jac) for j in range(procs*4)]
        with Pool(procs) as pool:
            parts = pool.map(ray_job, chunks)
        recs = sorted([r for p in parts for r in p if r['ok']], key=lambda r: r['i'])
        nbad = sum(1 for p in parts for r in p if not r['ok'])
        arr = dict(K=K, c=c, n=n, i=np.array([r['i'] for r in recs]), th=np.array([r['th'] for r in recs]),
                   d=np.array([r['d'] for r in recs]), res=np.array([r['res'] for r in recs]),
                   A=np.array([r['A'] for r in recs]), out=np.array([r['out'] for r in recs]),
                   slope_w=np.array([r['slope_w'] for r in recs]), nbad=nbad, nrays=len(z['theta']))
        if jac:
            arr['h'] = np.array([[J[0] for J in r['jac']] for r in recs])
            arr['op'] = np.array([[J[1] for J in r['jac']] for r in recs])
            arr['om'] = np.array([[J[2] for J in r['jac']] for r in recs])
        np.savez_compressed(fn, **arr)
        print('K=%s n=%d: %d crossings, %d failed, max residual %.1e' % (Ks, n, len(recs), nbad, arr['res'].max()),
              flush=True)


if __name__ == '__main__':
    main()
