#!/usr/bin/env python3
"""Multi-start primal ascents over W (random starting directions) for
lambda_min, lambda_max and purity, with numpy-verified decompositions of the
best points and a strict-interior check at s = 0.98.  Label: numerical.
usage: multistart.py NSTARTS NAME...
"""
import os
for _v in ('OMP_NUM_THREADS', 'OPENBLAS_NUM_THREADS', 'VECLIB_MAXIMUM_THREADS', 'MKL_NUM_THREADS'):
    os.environ[_v] = '1'
import json
import sys
import time

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import indep_w as IW  # noqa: E402
import primal_ext as PE  # noqa: E402

I3 = np.eye(3, dtype=complex) / 3


def solve(prob, cpar, g, C):
    import cvxpy as cp
    cpar.value = IW.inner(C)
    prob.solve(solver=cp.CLARABEL)
    if prob.status not in ('optimal', 'optimal_inaccurate'):
        return None
    G = IW.h2H(np.asarray(g.value))
    return (G + G.conj().T) / 2


def main():
    ns = int(sys.argv[1])
    rng = np.random.default_rng(7)
    for nm in sys.argv[2:]:
        t0 = time.time()
        F = IW.Fam(nm)
        prob, cpar, g, y = PE.build_primal(F)
        best = {'max': (-1, None, None), 'min': (9, None, None), 'pur': (-1, None, None)}
        for _ in range(ns):
            A = rng.normal(size=(3, 3)) + 1j * rng.normal(size=(3, 3))
            D = (A + A.conj().T) / 2
            D -= np.trace(D) / 3 * np.eye(3)
            G = solve(prob, cpar, g, D)
            if G is None:
                continue
            for which in ('max', 'min', 'pur'):
                Gc = G.copy()
                last = None
                for _ in range(10):
                    ev, V = np.linalg.eigh(Gc)
                    if which == 'max':
                        C = np.outer(V[:, -1], V[:, -1].conj())
                    elif which == 'min':
                        C = -np.outer(V[:, 0], V[:, 0].conj())
                    else:
                        C = Gc - I3
                    Gn = solve(prob, cpar, g, C)
                    if Gn is None:
                        break
                    ev = np.linalg.eigvalsh(Gn)
                    val = {'max': ev[-1], 'min': ev[0], 'pur': float(np.trace(Gn @ Gn).real)}[which]
                    better = val > best[which][0] if which != 'min' else val < best[which][0]
                    if better:
                        best[which] = (float(val), Gn.copy(), np.asarray(y.value).copy())
                    if last is not None and abs(val - last) < 1e-8:
                        break
                    last = val
                    Gc = Gn
        rec = {'name': nm, 'm': F.m, 'nstarts': ns}
        for which, (val, G, yv) in best.items():
            if G is None:
                continue
            res, blk = PE.verify(F, G, yv)
            Gs = I3 + 0.98 * (G - I3)
            mem = F.member(Gs)
            ev = np.linalg.eigvalsh(G)
            rec[which] = {'value': val, 'eig': [float(e) for e in ev], 'purity': float(np.trace(G @ G).real),
                          'max_residual': res, 'min_block_eig': blk,
                          'G': [[[float(z.real), float(z.imag)] for z in row] for row in G],
                          's098': {'eig': [float(e) for e in np.linalg.eigvalsh(Gs)],
                                   'purity': float(np.trace(Gs @ Gs).real), **mem}}
        rec['time'] = round(time.time() - t0, 1)
        json.dump(rec, open(os.path.join(HERE, 'data', 'ms_' + nm.replace(':', '_').replace('|', '-') + '.json'), 'w'), indent=1)
        print(nm, ' '.join('%s %.5f [s.98 %s eig %s pur %.4f blk %.1e]' % (
            k, rec[k]['value'], rec[k]['s098']['status'], np.round(rec[k]['s098']['eig'], 4).tolist(),
            rec[k]['s098']['purity'], rec[k]['s098'].get('min_block_eig', np.nan)) for k in ('max', 'min', 'pur') if k in rec),
              '%.1fs' % rec['time'], flush=True)


if __name__ == '__main__':
    main()
