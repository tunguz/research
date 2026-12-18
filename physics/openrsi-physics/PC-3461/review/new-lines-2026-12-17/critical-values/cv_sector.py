"""Discrete critical points of It on the dense A_dbl sectors of the counterexample census, then Newton.
FLOATING POINT.  Run: python cv_sector.py CENSUS DATA [procs]   (CX_LIB, RP_SCRATCH as in cv_phase.py)
Sector grids are not closed disks: vertices on the two side rays and the last two rows are skipped."""
import glob, math, pathlib, sys, time
from multiprocessing import Pool
import numpy as np
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import cv_morse as MO, cv_newton as NW, cv_phase as P   # noqa: E402

CENSUS = pathlib.Path(sys.argv[1]); DATA = pathlib.Path(sys.argv[2])
PROCS = int(sys.argv[3]) if len(sys.argv) > 3 else 2


def job(a):
    K, X0, seed = a
    r = NW.newton('it', K, X0)
    r['seed'] = seed
    return r


def main():
    jobs = []
    for fn in sorted(glob.glob(str(CENSUS/'sector'/'K*.npz'))):
        d = dict(np.load(fn)); K = float(d['K'])
        out, base, dist, rho_s, th = d['out'], d['base'], d['dist'], d['rho_s'], d['theta']
        N = out.shape[0]; M0 = int(base.sum(1).max())
        F = np.full((N, M0), np.nan); DD = np.full((N, M0), np.nan)
        for i in range(N):
            sel = np.where(base[i])[0]; o = out[i, sel]
            F[i, :len(sel)] = np.where(o[:, 1] == 2, o[:, 3], np.nan)
            DD[i, :len(sel)] = dist[i, sel]/rho_s[i]
        Fp, hole = MO.prepare(F)
        crit, chi = MO.classify(Fp, -1.0)
        crit = MO.flag(crit, hole, Fp)
        crit = [c for c in crit if 1 <= c['i'] <= N - 2 and c['k'] >= 0 and not c['edge'] and not c['big']]
        lev = P.Level(K)
        ns = {t: sum(1 for c in crit if c['type'] == t) for t in ('min', 'saddle', 'max')}
        print('K=%g sector %dx%d: interior PL critical points %s' % (K, N, M0, ns), flush=True)
        for c in crit:
            e = np.array([math.cos(th[c['i']]), math.sin(th[c['i']])])
            A = lev.Ac + (1 - DD[c['i'], c['k']])*rho_s[c['i']]*e
            seed = dict(type=c['type'], val=c['val'], ang=float(th[c['i']]), u=-math.log10(DD[c['i'], c['k']]))
            jobs.append((K, lev.X(A), seed))
    t0 = time.time()
    with Pool(PROCS) as pool:
        res = pool.map(job, jobs, chunksize=1)
    np.save(DATA/'refined_sector.npy', np.array(res, dtype=object), allow_pickle=True)
    print('done %.0f s' % (time.time() - t0))
    for r in res:
        s = r['seed']
        line = 'K=%-8g seed %-6s v=%-8.4f th=%.4f u=%.2f -> %-9s' % (r['K'], s['type'], s['val'], s['ang'], s['u'], r['status'])
        if r['status'] == 'converged':
            line += ' %s T=%.6f gn=%.1e ev_n=(%.2e,%.2e) depth/R=%.2e' % (r['type'], r['T'], r['gn'], r['ev_n'][0], r['ev_n'][1], r['rel_depth'])
        elif 'T' in r:
            line += ' last T=%.4f gn=%.2e depth/R=%.2e' % (r['T'], r['gn'], r['rel_depth'])
        print(line)


if __name__ == '__main__':
    main()
