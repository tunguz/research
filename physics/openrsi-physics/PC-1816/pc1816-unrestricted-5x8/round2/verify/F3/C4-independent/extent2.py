#!/usr/bin/env python3
"""Broader multistart search of the eigenvalue extent and purity of W (numerical, monotone fixed-point
iterations, random starts with seed 2026 + worker).  Usage: extent2.py WORKER NWORKERS NSTART
-> data/extent2_<orbit>.json"""
import json, os, sys, time
for _v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS'):
    os.environ[_v] = '1'
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path.insert(0, HERE)
import c4lib as L

def gstat(G):
    ev = np.sort(np.linalg.eigvalsh(G))[::-1]; s = np.sqrt(np.maximum(ev, 0))
    return {'eig': [float(x) for x in ev], 'purity': float(np.trace(G @ G).real), 's3_over_s1': float(s[2] / s[0]),
            'G': [[[float(z.real), float(z.imag)] for z in row] for row in G]}

def main():
    wk, nwk, nst = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
    tw = json.load(open(L.FAM + '/data/wclass.json'))
    names = sorted([nm for nm, r in tw.items() if r['W_type'] == 'larger than {I/3}'], key=lambda nm: -tw[nm]['m'])
    specs = L.load_specs()
    rng = np.random.default_rng(2026 + wk)
    for i, nm in enumerate(names):
        if i % nwk != wk:
            continue
        f = os.path.join(HERE, 'data', 'extent2_%s.json' % nm.replace(':', '_').replace('|', '-'))
        if os.path.exists(f):
            continue
        t0 = time.time()
        C = L.Conf(nm, *specs[nm]); P = L.Primal(C)
        best = {'max': (-1, None), 'min': (2, None), 'pur': (-1, None), 's31': (2, None)}
        for st in range(nst):
            for mode in ('max', 'min'):
                z = rng.normal(size=3) + 1j * rng.normal(size=3); v = z / np.linalg.norm(z); prev = None
                for it in range(10):
                    M = np.outer(v, v.conj()) - np.eye(3) / 3
                    if mode == 'min':
                        M = -M
                    if P.solve(L.vec_from_herm(M) * L.WT) not in ('optimal', 'optimal_inaccurate'):
                        break
                    G, res, miny, _, _ = P.check()
                    if res > 1e-7 or miny < -1e-7:
                        break
                    ev, V = np.linalg.eigh((G + G.conj().T) / 2)
                    val, v = (ev[-1], V[:, -1]) if mode == 'max' else (ev[0], V[:, 0])
                    gs = gstat(G)
                    if (mode == 'max' and val > best['max'][0]) or (mode == 'min' and val < best['min'][0]):
                        best[mode] = (float(val), gs)
                    if gs['s3_over_s1'] < best['s31'][0]:
                        best['s31'] = (gs['s3_over_s1'], gs)
                    if prev is not None and abs(val - prev) < 1e-7:
                        break
                    prev = val
            # purity ascent from a random direction
            X = rng.normal(size=(3, 3)) + 1j * rng.normal(size=(3, 3)); X = (X + X.conj().T) / 2; X -= np.trace(X) / 3 * np.eye(3)
            G = np.eye(3) / 3 + 0.1 * X / np.linalg.norm(X); prevp = None
            for it in range(10):
                M = G - np.eye(3) / 3
                if P.solve(L.vec_from_herm((M + M.conj().T) / 2) * L.WT) not in ('optimal', 'optimal_inaccurate'):
                    break
                G, res, miny, _, _ = P.check()
                if res > 1e-7 or miny < -1e-7:
                    break
                gs = gstat(G)
                if gs['purity'] > best['pur'][0]:
                    best['pur'] = (gs['purity'], gs)
                if gs['s3_over_s1'] < best['s31'][0]:
                    best['s31'] = (gs['s3_over_s1'], gs)
                if prevp is not None and abs(gs['purity'] - prevp) < 1e-9:
                    break
                prevp = gs['purity']
        out = {'name': nm, 'nstart': nst, 'lambda_max': best['max'][0], 'lambda_min': best['min'][0], 'purity': best['pur'][0],
               'min_s3_over_s1': best['s31'][0], 'points': {k: v[1] for k, v in best.items()}, 'time': round(time.time() - t0, 1)}
        json.dump(out, open(f, 'w'), indent=1)
        print(nm, 'lmax %.5f lmin %.5f purity %.5f min s3/s1 %.4f' % (out['lambda_max'], out['lambda_min'], out['purity'], out['min_s3_over_s1']), '%.1fs' % out['time'], flush=True)

if __name__ == '__main__':
    main()
