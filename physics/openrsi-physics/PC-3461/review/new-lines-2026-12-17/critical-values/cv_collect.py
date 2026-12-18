"""Collect the seeds whose Newton refinement did not converge (all sources) for cv_gnmin.py.  FLOATING POINT.
Run: python cv_collect.py DATA CENSUS OUT.npy"""
import glob, math, pathlib, sys
import numpy as np
sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import cv_phase as P   # noqa: E402
DATA = pathlib.Path(sys.argv[1]); CENSUS = pathlib.Path(sys.argv[2])
jobs = []
# 1. polar grids (full and A_dbl windows): crit and refined are aligned
for fn in sorted(glob.glob(str(DATA/'polar'/'*.npz')) + glob.glob(str(DATA/'dbl'/'*.npz'))):
    d = dict(np.load(fn, allow_pickle=True))
    K = float(d['K']); ph = str(d['phase']); lev = P.Level(K)
    for c, r in zip(d['crit'], d['refined']):
        if r['status'] == 'converged' or c['i'] < 0:
            continue
        e = np.array([math.cos(d['angs'][c['i']]), math.sin(d['angs'][c['i']])])
        X0 = lev.Xc + d['rhos'][c['k']]*d['R'][c['i']]*e
        jobs.append(dict(phase=ph, K=K, X0=X0, tag='%s:%s:%.4f' % (fn.split('/')[-2], c['type'], c['val'])))
# 2. census and 1440 grids
for sub, gf in (('census', 'grid_it_census.npy'), ('census1440', 'grid_it_census1440.npy')):
    recs = list(np.load(DATA/gf, allow_pickle=True))
    ref = list(np.load(DATA/('refined_%s.npy' % ('it' if sub == 'census' else 'it1440')), allow_pickle=True))
    for r in ref:
        if r['status'] == 'converged':
            continue
        s = r['seed']
        rec = [x for x in recs if x['K'] == r['K']][0]
        c = [c for c in rec['crit'] if c['i'] == s['i'] and c['k'] == s['k']][0]
        lev = P.Level(r['K'])
        e = np.array([math.cos(c['ang']), math.sin(c['ang'])])
        X0 = lev.X(lev.Ac + c['rho']*c['R']*e)
        jobs.append(dict(phase='it', K=r['K'], X0=X0, tag='%s:%s:%.4f' % (sub, s['type'], s['val'])))
# 3. sectors
ref = list(np.load(DATA/'refined_sector.npy', allow_pickle=True))
sect = {}
for r in ref:
    if r['status'] == 'converged':
        continue
    K = r['K']
    if K not in sect:
        d = dict(np.load(CENSUS/'sector'/('K%.8g.npz' % K)))
        sect[K] = d
    d = sect[K]; s = r['seed']
    i = int(np.argmin(np.abs(d['theta'] - s['ang'])))
    lev = P.Level(K)
    e = np.array([math.cos(d['theta'][i]), math.sin(d['theta'][i])])
    X0 = lev.X(lev.Ac + (1 - 10**(-s['u']))*d['rho_s'][i]*e)
    jobs.append(dict(phase='it', K=K, X0=X0, tag='sector:%s:%.4f' % (s['type'], s['val'])))
# 4. hole seeds of th60 on the radial grids
for ph, f in (('th60', 'grid_theta_f0.60.npy'), ('th50', 'grid_theta_f0.50.npy')):
    recs = list(np.load(DATA/f, allow_pickle=True))
    ref = list(np.load(DATA/('refined_%s.npy' % ph), allow_pickle=True))
    for r in ref:
        if r['status'] == 'converged' or r['K'] > 0.0438:
            continue
        s = r['seed']; lev = P.Level(r['K'])
        rec = [x for x in recs if x['K'] == r['K']][0]
        c = [c for c in rec['crit'] if c['i'] == s['i'] and c['k'] == s['k']][0]
        e = np.array([math.cos(c['ang']), math.sin(c['ang'])])
        jobs.append(dict(phase=ph, K=r['K'], X0=lev.Xc + c['rho']*c['R']*e, tag='rays:%s:%.4f' % (s['type'], s['val'])))
np.save(sys.argv[3], np.array(jobs, dtype=object), allow_pickle=True)
from collections import Counter
print(len(jobs), Counter(j['tag'].split(':')[0] + '/' + j['phase'] for j in jobs))
